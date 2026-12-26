"""Encoder faithfulness: differential/property tests.

Independent spec evaluator below shares NO code with encode.py /
vcgen.py / kernel.py: it evaluates clause ASTs directly with
Python semantics (helper meanings from Rattle specs/Lib.antt
definitions). Property: for every generated environment,
  spec(clause, env) == all encoded Lin forms satisfied by env'
where env' maps bool/enum/result/len to their coded variables.
Environments follow Jeff's testing pattern: boundary limit-1,
limit, limit+1, ~3 seeded random in range, 2 above, 2 below.
"""
import sys, os, random, unittest
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from fractions import Fraction
from rattle_light.encode import encode, UnsupportedClause
from rattle_light.vcgen import cmp_lin

V = lambda n: ('var', n)
C = lambda n: ('const', n)
LEN = lambda n: ('len', n)

# ---- independent spec (no shared helpers) --------------------------
def spec_expr(e, env):
    t = e[0]
    if t == 'const': return e[1]
    if t == 'var': return env[e[1]]
    if t == 'len': return env['len'][e[1]]
    if t == 'add': return spec_expr(e[1], env) + spec_expr(e[2], env)
    if t == 'sub': return spec_expr(e[1], env) - spec_expr(e[2], env)
    if t == 'mul': return e[1] * spec_expr(e[2], env)
    raise AssertionError(e)

def spec(clause, env):
    t = clause[0]
    if t == 'cmp':
        a, b = spec_expr(clause[2], env), spec_expr(clause[3], env)
        return {'<=': a <= b, '<': a < b, '>=': a >= b,
                '>': a > b, '==': a == b}[clause[1]]
    if t == 'and':
        return all(spec(c, env) for c in clause[1])
    if t == 'bool':
        return env['bool'][clause[1]] == clause[2]
    if t == 'enum_eq':
        return env['enum'][clause[1]] == clause[2]
    if t == 'result_is':
        return env['result'][clause[1]] == clause[2]
    if t == 'helper':
        name, args = clause[1], [spec_expr(a, env) for a in clause[2]]
        if name == 'z_le': return args[0] <= args[1]
        if name == 'z_in': return 0 <= args[0] <= args[1]
        if name == 'z_pos_in': return 1 <= args[0] <= args[1]
        if name == 'z_between': return args[1] <= args[0] <= args[2] and args[0] >= 0
    raise AssertionError(clause)

def coded_env(env, tags=('Off', 'Listen', 'WakeWord')):
    """Map spec env to encoded variable values (test-side coding)."""
    out = {k: Fraction(v) for k, v in env.items()
           if k not in ('len', 'bool', 'enum', 'result')}
    for k, v in env.get('len', {}).items(): out['len:' + k] = Fraction(v)
    for k, v in env.get('bool', {}).items(): out['bool:' + k] = Fraction(1 if v else 0)
    for k, v in env.get('enum', {}).items(): out['enum:' + k] = Fraction(tags.index(v))
    for k, v in env.get('result', {}).items():
        out['result:' + k] = Fraction(0 if v == 'ok' else 1)
    return out

def encoded_ok(forms, cenv):
    for f in forms:
        total = f.const + sum(c * cenv[v] for v, c in f.coeffs)
        if f.strict:
            if not total < 0: return False
        elif not total <= 0:
            return False
    return True

def boundary_values(limit, rng, lo=None, hi=None):
    """limit-1, limit, limit+1, 3 random in [lo,hi], 2 below, 2 above."""
    lo = limit - 50 if lo is None else lo
    hi = limit + 50 if hi is None else hi
    vals = [limit - 1, limit, limit + 1]
    vals += [rng.randint(lo, hi) for _ in range(3)]
    vals += [lo - rng.randint(1, 20), lo - rng.randint(21, 60)]
    vals += [hi + rng.randint(1, 20), hi + rng.randint(21, 60)]
    return vals

class EncoderFaithfulness(unittest.TestCase):
    def check(self, clause, envs):
        forms = encode(clause)
        n = 0
        for env in envs:
            self.assertEqual(spec(clause, env),
                             encoded_ok(forms, coded_env(env)),
                             f'{clause} env={env} forms={forms}')
            n += 1
        return n

    def test_cmp_all_ops_boundaries(self):
        rng = random.Random(20261226)
        total = 0
        for op in ('<=', '<', '>=', '>', '=='):
            for limit in (0, 1, 10, 64, 352, -5, 2**32 - 1):
                clause = ('cmp', op, V('x'), C(limit))
                total += self.check(clause,
                    [{'x': v} for v in boundary_values(limit, rng)])
                # mirrored: limit op x (sign-flip path)
                clause2 = ('cmp', op, C(limit), V('x'))
                total += self.check(clause2,
                    [{'x': v} for v in boundary_values(limit, rng)])
        self.assertGreater(total, 500)

    def test_expr_arithmetic(self):
        rng = random.Random(7)
        clauses = [
            ('cmp', '<=', ('add', V('a'), V('b')), C(100)),
            ('cmp', '<', ('sub', V('a'), V('b')), C(0)),
            ('cmp', '>=', ('mul', 4, V('n')), ('add', V('m'), C(3))),
            ('cmp', '==', ('mul', -2, V('n')), C(-10)),
            ('cmp', '<=', ('mul', 0, V('n')), C(0)),      # zero coeff
            ('cmp', '<', ('add', V('x'), ('sub', C(5), V('x'))), C(6)),
        ]
        for clause in clauses:
            envs = []
            for _ in range(120):
                envs.append({'a': rng.randint(-120, 120),
                             'b': rng.randint(-120, 120),
                             'n': rng.randint(-30, 30),
                             'm': rng.randint(-120, 120),
                             'x': rng.randint(-50, 50)})
            # boundary-flavoured: a+b near 100, n near 5, etc.
            for d in (-2, -1, 0, 1, 2):
                envs.append({'a': 60 + d, 'b': 40, 'n': 5 + d,
                             'm': 17, 'x': d})
            self.check(clause, envs)

    def test_length(self):
        rng = random.Random(11)
        clauses = [
            ('cmp', '<', LEN('buf'), C(64)),               # sha256 shape
            ('cmp', '==', LEN('out'), ('mul', 2, LEN('inp'))),
            ('cmp', '<=', ('add', LEN('a'), C(3)), LEN('b')),
            ('cmp', '==', LEN('id'), C(0)),
        ]
        for clause in clauses:
            envs = [{'len': {'buf': v, 'out': 2 * w, 'inp': w,
                             'a': v, 'b': v + 3, 'id': max(v, 0)}}
                    for v in [x for x in boundary_values(64, rng, 0, 128) if x >= 0]
                    for w in (0, 1, 31, 32, 33)]
            envs += [{'len': {'buf': rng.randint(0, 200),
                              'out': rng.randint(0, 200),
                              'inp': rng.randint(0, 100),
                              'a': rng.randint(0, 100),
                              'b': rng.randint(0, 100),
                              'id': rng.randint(0, 3)}}
                     for _ in range(150)]
            self.check(clause, envs)
        # negative length: domain form must reject (spec env can't
        # hold one, so check encoding directly)
        forms = encode(('cmp', '<', LEN('buf'), C(64)))
        self.assertFalse(encoded_ok(forms, {'len:buf': Fraction(-1)}))
        self.assertTrue(encoded_ok(forms, {'len:buf': Fraction(0)}))

    def test_bool_enum_result(self):
        tags = ('Off', 'Listen', 'WakeWord')
        clauses = [
            ('bool', 'mic_muted', True),
            ('bool', 'wake_armed', False),
            ('enum_eq', 'mode', 'WakeWord', tags),
            ('enum_eq', 'mode', 'Off', tags),
            ('result_is', 'result', 'ok'),
            ('result_is', 'result', 'err'),
            ('and', [('result_is', 'result', 'ok'),
                     ('cmp', '<=', V('phrase_len'), C(24)),
                     ('cmp', '>=', V('phrase_len'), C(3))]),
            ('and', [('bool', 'explicit', False),
                     ('enum_eq', 'mode', 'Off', tags)]),
        ]
        envs = []
        for muted in (True, False):
            for armed in (True, False):
                for mode in tags:
                    for res in ('ok', 'err'):
                        for pl in (2, 3, 4, 23, 24, 25):
                            envs.append({
                                'phrase_len': pl,
                                'bool': {'mic_muted': muted,
                                         'wake_armed': armed,
                                         'explicit': armed},
                                'enum': {'mode': mode},
                                'result': {'result': res}})
        for clause in clauses:
            self.check(clause, envs)
        # out-of-domain codes rejected by domain forms
        forms = encode(('bool', 'b', True))
        self.assertFalse(encoded_ok(forms, {'bool:b': Fraction(2)}))
        self.assertFalse(encoded_ok(forms, {'bool:b': Fraction(-1)}))
        forms = encode(('enum_eq', 'mode', 'Off', tags))
        self.assertFalse(encoded_ok(forms, {'enum:mode': Fraction(3)}))

    def test_helpers_unfolding(self):
        rng = random.Random(99)
        cases = [
            (('helper', 'z_le', [V('lo'), V('res_val')]), 'res_val', 10),
            (('helper', 'z_in', [V('x'), C(352)]), 'x', 352),
            (('helper', 'z_in', [V('x'), C(0)]), 'x', 0),
            (('helper', 'z_pos_in', [V('x'), C(64)]), 'x', 64),
            (('helper', 'z_between', [V('x'), C(8), C(352)]), 'x', 352),
            (('helper', 'z_between', [V('x'), C(0), C(0)]), 'x', 0),
        ]
        for clause, var, limit in cases:
            envs = []
            for v in boundary_values(limit, rng, -10, limit + 10):
                env = {'x': v, 'res_val': v, 'lo': 10}
                envs.append(env)
            for v in (-2, -1, 0, 1, 2, 7, 8, 9):   # lower boundaries
                envs.append({'x': v, 'res_val': v, 'lo': 10})
            self.check(clause, envs)

    def test_and_conjunction(self):
        rng = random.Random(5)
        clause = ('and', [('cmp', '>=', V('i'), C(0)),
                          ('cmp', '<', V('i'), V('n')),
                          ('helper', 'z_in', [V('n'), C(4096)])])
        envs = [{'i': rng.randint(-5, 4100), 'n': rng.randint(-5, 4100)}
                for _ in range(300)]
        envs += [{'i': i, 'n': n} for i in (-1, 0, 1, 4095, 4096)
                 for n in (-1, 0, 1, 4096, 4097)]
        self.check(clause, envs)

    def test_unsupported_honest(self):
        for clause in [('cmp', '!=', V('x'), C(0)),
                       ('or', [('bool', 'b', True)]),
                       ('implies', [('bool', 'b', True)]),
                       ('helper', 'z_unknown', [V('x')]),
                       ('enum_eq', 'mode', 'Nope', ('Off',))]:
            with self.assertRaises(UnsupportedClause):
                encode(clause)

    def test_vcgen_cmp_lin_differential(self):
        # the pre-existing encoder path used by vcgen today
        rng = random.Random(4242)
        for op in ('<=', '<', '>=', '>'):
            for limit in (0, 10, -3, 2**32 - 1):
                form = cmp_lin(op, V('x'), C(limit))
                for v in boundary_values(limit, rng):
                    want = {'<=': v <= limit, '<': v < limit,
                            '>=': v >= limit, '>': v > limit}[op]
                    self.assertEqual(want, encoded_ok([form],
                                     {'x': Fraction(v)}),
                                     f'{op} {limit} x={v}')

if __name__ == '__main__':
    unittest.main()
