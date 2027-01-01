"""Loop-invariant census: proofs/Invariants.antt across components.

Invariants are given, not synthesised: each component records
loop-<name> = lambda <state>. <body>; and loop-<name>-measure.
We parse every invariant body with the clause parser and
deep-analyse encodability. Initiation/consecution verification
needs body (MIR) semantics, which fastRattleCheck does not have:
that remains full Rattle's gate, reported honestly here.
What we CAN check cheaply: invariant conjunctions that are fully
linear are satisfiable (not self-contradictory) via FM + Farkas
certificate against the false goal.
"""
import os, re, glob, time
from .parser import parse_clause, ParseError
from .deep import deep_cases
from .kernel import lin, prove
from .trusted import verify_cert

INV_RE = re.compile(r'^\s*(loop-[A-Za-z0-9_-]+?)(-measure)?\s*=\s*λ\s*[A-Za-z_]\w*\.\s*(.*?);\s*$',
                    re.M | re.S)


def extract_invariants(root):
    out = []
    for f in sorted(glob.glob(os.path.join(
            root, 'components/*/proofs/Invariants.antt'))):
        comp = f.split('/components/')[1].split('/')[0]
        with open(f, encoding='utf-8', errors='replace') as fh:
            text = fh.read()
        # strip comments
        text = re.sub(r'--[^\n]*', '', text)
        for m in INV_RE.finditer(text):
            body = ' '.join(m.group(3).split())
            out.append({'component': comp, 'name': m.group(1),
                        'measure': bool(m.group(2)), 'body': body})
    return out


def invariant_report(root):
    t0 = time.time()
    invs = extract_invariants(root)
    bodies = [i for i in invs if not i['measure']]
    measures = [i for i in invs if i['measure']]
    parsed = linear = lin_opaque = opaque = unparsed = 0
    sat_checked = sat_ok = inconsistent = 0
    fails = []
    for inv in bodies:
        try:
            ast = parse_clause(inv['body'])
            parsed += 1
        except ParseError as e:
            unparsed += 1
            if len(fails) < 10:
                fails.append({'component': inv['component'],
                              'name': inv['name'],
                              'body': inv['body'][:140],
                              'error': str(e)[:100]})
            continue
        domains = {}
        counter = [0]

        def fresh(p):
            counter[0] += 1
            return f'{p}{counter[0]}'

        try:
            # Inconsistency checking only, so labelled relaxations
            # are sound here: a certified contradiction in the
            # relaxed encoding is a real contradiction.
            cases, op = deep_cases(ast, domains, fresh, relax=True,
                                   registry={}, relaxed=set())
        except Exception:
            cases, op = [[]], ['deep-opaque']
        nforms = sum(len(c) for c in cases)
        if not op:
            linear += 1
            # Inconsistency check only: a certified contradiction
            # in the exact linear encoding. No certificate means
            # no contradiction found, not a satisfiability proof
            # for integer/opaque residue.
            if len(cases) == 1 and cases[0]:
                hyps = cases[0] + list(domains.values())
                cert = prove(hyps, lin({}, 0, strict=True))  # 0<0
                sat_checked += 1
                if cert is not None and verify_cert(hyps, lin({}, 0, strict=True), cert):
                    inconsistent += 1
                else:
                    sat_ok += 1
        elif nforms:
            lin_opaque += 1
        else:
            opaque += 1
    recognised = {(i['component'], i['name'], i['measure'])
                  for i in invs}
    unrecognised = 0
    for f in sorted(glob.glob(os.path.join(
            root, 'components/*/proofs/Invariants.antt'))):
        comp = f.split('/components/')[1].split('/')[0]
        with open(f, encoding='utf-8', errors='replace') as fh:
            text = re.sub(r'--[^\n]*', '', fh.read())
        for m in re.finditer(
                r'^\s*(loop-[A-Za-z0-9_-]+?)(-measure)?\s*=',
                text, re.M):
            if (comp, m.group(1), bool(m.group(2))) not in recognised:
                unrecognised += 1
    return {
        'unrecognised_loop_definitions': unrecognised,
        'invariant_files': len(glob.glob(os.path.join(
            root, 'components/*/proofs/Invariants.antt'))),
        'invariants': len(bodies), 'measures': len(measures),
        'components_with_invariants': len({i['component'] for i in bodies}),
        'parsed': parsed, 'unparsed': unparsed,
        'linear': linear, 'linear_plus_opaque': lin_opaque,
        'opaque': opaque,
        'sat_checked_single_case_linear': sat_checked,
        'sat_ok_no_contradiction_found': sat_ok,
        'inconsistent_certified': inconsistent,
        'seconds': round(time.time() - t0, 3),
        'parse_fail_samples': fails,
    }
