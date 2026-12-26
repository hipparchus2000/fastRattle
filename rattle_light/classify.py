"""Extract requires/ensures clauses from LenaOS-Rattle components and
classify by discharge cost. Tiers:
 A  no specs.* refs: linear int/bool/enum/length arithmetic fragment
 B  only unfoldable specs.* (fin* float bounds, is_ok/is_err tags,
    z_le/z_in/z_pos_in/z_between, sub32, len, max constants)
 C  structural specs.* (heap validity, lookup/scan relations, ...)
"""
import re, glob, os, hashlib, json
from collections import Counter

# Unfoldable helpers (semantics in specs/Lib.antt, encoded in
# encode.py/deep.py): fin* float bounds, result/option tags,
# z_* signed bounds and constants, sub32, len, max constants,
# andb (bool and), clusterOk (2<=c<=268435446), charCount
# (0<=charCount<=length, induction), nth (get_or, nat domain).
EASY_RE = re.compile(
    r'^(fin_(le|lt|eq|ge|gt)'
    r'|fin(_neg)?(_?[0-9]+(pow[0-9]+|e[0-9]+)?|_inf|_max)'
    r'|fin[0-9]+(e[0-9]+)?|is_(ok|err|some|none)'
    r'|z_(le|in|pos_in|between|[0-9]+|neg[0-9]+)'
    r'|sub32|len|max_[A-Za-z0-9_]+|pml4_[A-Za-z0-9_]+'
    r'|andb|clusterOk|charCount|nth)$')

def extract(root):
    out = []
    for f in sorted(glob.glob(os.path.join(root, 'components/*/src/*.rt'))):
        comp = f.split('/components/')[1].split('/')[0]
        with open(f, encoding='utf-8', errors='replace') as fh:
            text = fh.read()
        for m in re.finditer(r'\b(requires|ensures)\s*\{', text):
            i, depth, j = m.end(), 1, m.end()
            while j < len(text) and depth:
                depth += (text[j] == '{') - (text[j] == '}')
                j += 1
            body = ' '.join(text[i:j-1].split())
            out.append({'component': comp, 'kind': m.group(1), 'body': body})
    return out

def tier(body):
    refs = set(re.findall(r'specs\.([A-Za-z_][A-Za-z0-9_]*)', body))
    if not refs:
        return 'A'
    return 'B' if all(EASY_RE.match(r) for r in refs) else 'C'

def report(root):
    clauses = extract(root)
    for c in clauses:
        c['tier'] = tier(c['body'])
        c['binder'] = bool(re.search(r'\([A-Za-z_][\w]*\s*:', c['body']))
    by = {}
    for c in clauses:
        by.setdefault(c['component'], []).append(c['tier'])
    return {
        'clauses': len(clauses),
        'tiers': dict(Counter(c['tier'] for c in clauses)),
        'binder_clauses': sum(c['binder'] for c in clauses),
        'components_with_clauses': len(by),
        'components_fully_AB': sum(all(t in 'AB' for t in v) for v in by.values()),
        'tier_C_components': sorted(k for k, v in by.items() if 'C' in v),
    }

def component_hash(root, comp):
    """Content hash over component sources+specs, for incremental cache.
    GUID from docs/GUID-INDEX.json is the stable identity; hash is the
    change detector. Unchanged hash + stored certificate = skip."""
    h = hashlib.sha256()
    base = os.path.join(root, 'components', comp)
    for dirpath, _, files in os.walk(base):
        for fn in sorted(files):
            if fn.endswith(('.rt', '.antt')):
                p = os.path.join(dirpath, fn)
                h.update(os.path.relpath(p, base).encode())
                with open(p, 'rb') as fh:
                    h.update(fh.read())
    return h.hexdigest()

class Cache:
    """Incremental certificate cache: {component: {hash, guid, result}}"""
    def __init__(self, path):
        self.path = path
        if os.path.exists(path):
            with open(path) as fh:
                self.data = json.load(fh)
        else:
            self.data = {}
    def lookup(self, comp, h):
        e = self.data.get(comp)
        return e if e and e['hash'] == h else None
    def store(self, comp, h, guid, result):
        self.data[comp] = {'hash': h, 'guid': guid, 'result': result}
    def save(self):
        with open(self.path, 'w') as fh:
            json.dump(self.data, fh, indent=1, sort_keys=True)
