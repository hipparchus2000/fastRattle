"""Parser + deep-mode tests. Differential vs spec semantics copied
from components/*/specs/Lib.antt definitions; boundary pattern
limit-1/limit/limit+1, seeded random in range, above/below."""
import sys, os, random, unittest
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from fractions import Fraction
from rattle_light.parser import parse_clause, print_clause, ParseError
from rattle_light.deep import analyse_clause, deep_cases
from rattle_light.encode import encode


def sat(forms, env):
    return all(sum(c * env.get(v, Fraction(0)) for v, c in f.coeffs)
               + f.const < 0 if f.strict else
               sum(c * env.get(v, Fraction(0)) for v, c in f.coeffs)
               + f.const <= 0 for f in forms)


def deep_sat(body, env):
    domains = {}
    n = [0]

    def fresh(p):
        n[0] += 1
        return f'{p}{n[0]}'

    cases, opaque = deep_cases(parse_clause(body), domains, fresh)
    assert not opaque, (body, opaque)
    dom = list(domains.values())
    # existential fresh vars (modq): try small range
    fresh_vars = {v for c in cases for f in c for v in f.vars()
                  if v.startswith('modq')}
    for c in cases:
        if not fresh_vars:
            if sat(c + dom, env):
                return True
        else:
            for q in range(-2, 40):
                e = dict(env)
                for v in fresh_vars:
                    e[v] = Fraction(q)
                if sat(c + dom, e):
                    return True
    return False


class Parser(unittest.TestCase):
    SAMPLES = [
        'v ≡ 1 → result ≡ types.ListenMode.PushToTalk',
        'specs.is_ok result → 3 ≤ self.new.phrase_len × self.new.phrase_len ≤ 24',
        '(fs : types.Fat32Fs) → result ≡ Ok fs → fs.bytes_per_sector ≡ block_size',
        '(e : ℕ) (b : ℕ) → result ≡ Some (e, b) → (1 ≤ e) × (e ≤ 256)',
        'result ≡ [ 70, 51, 50 ]',
        'h ≡ 0x3C00 → result ≡ specs.fin1',
        'length result.0.limbs ≤ length self.now.limbs',
        'result ≡ (n >= 10 && n <= 40)',
        '((n : _) → result ≡ Some n → specs.HandleIsNode self.now handle n.now) × (result ≡ None → ¬ specs.HandleIsNode self.now handle n)',
        'specs.fin_le (specs.sub32 x specs.fin1) result',
        'ty ≡ 0 ⊎ ty ≡ 2 ⊎ ty ≡ 12',
        '2 <= result, result <= 320',
        'now.i ≤ length now.phrase.now × now.pos ≤ now.i',
    ]

    def test_roundtrip(self):
        for s in self.SAMPLES:
            ast = parse_clause(s)
            self.assertEqual(parse_clause(print_clause(ast)), ast, s)

    def test_honest_failure(self):
        for s in ['...', 'x ≡', '(x : ℕ → x ≤ 1', 'x $ y']:
            with self.assertRaises(ParseError, msg=s):
                parse_clause(s)

    def test_precedence(self):
        # and binds tighter than arrow; cmp tighter than and
        ast = parse_clause('a ≡ 1 × b ≤ 2 → c ≡ 3')
        self.assertEqual(ast[0], 'arrow')
        self.assertEqual(ast[1][0], 'and')


class DeepUnfolding(unittest.TestCase):
    def test_cluster_ok_boundaries(self):
        rng = random.Random(7)
        vals = [0, 1, 2, 3, 268435445, 268435446, 268435447,
                268435448] + [rng.randrange(0, 268435450) for _ in range(3)]
        for c in vals:
            spec = 2 <= c <= 268435446
            self.assertEqual(
                deep_sat('specs.clusterOk c', {'c': Fraction(c)}), spec, c)
            forms = encode(('helper', 'clusterOk', [('var', 'c')]))
            self.assertEqual(sat(forms, {'c': Fraction(c)}), spec, c)

    def test_andb_cases(self):
        for a in (0, 1):
            for b in (0, 1):
                for r in (0, 1):
                    spec = (r == (b if a else 0))
                    env = {'result.load_llm': Fraction(r),
                           'llm_present': Fraction(a),
                           'llm_table_present': Fraction(b)}
                    self.assertEqual(deep_sat(
                        'result.load_llm ≡ specs.andb llm_present '
                        'llm_table_present', env), spec, (a, b, r))

    def test_is_power_of_two_cases(self):
        for n in [0, 1, 2, 3, 4, 7, 8, 16, 32, 64, 127, 128, 129, 256]:
            spec = n in (1, 2, 4, 8, 16, 32, 64, 128)
            self.assertEqual(deep_sat('specs.IsPowerOfTwo n',
                                      {'n': Fraction(n)}), spec, n)

    def test_mod_equation(self):
        # Rational quotient does not model integer remainder
        # exactly: exact mode reports mod opaque; --deep census
        # counts it linear only as a labelled div/mod relaxation
        # (inconsistency-sound, never goal-proving).
        from rattle_light.deep import analyse_clause
        r = analyse_clause('specs.nth key.new 0 % 8 ≡ 0',
                           relax=False)
        self.assertEqual(r['status'], 'opaque')
        self.assertTrue(any(o.startswith('mod:')
                            for o in r['opaque']))
        r = analyse_clause('specs.nth key.new 0 % 8 ≡ 0')
        self.assertEqual(r['status'], 'linear')
        self.assertIn('divmod', r['relaxations'])

    def test_charcount_bounds_are_lemma_not_equality(self):
        # encoding must accept every spec-possible value and reject
        # out-of-bound values; it must NOT claim exact count
        r = analyse_clause('specs.charCount bytes.now ≤ 12')
        self.assertEqual(r['status'], 'linear')
        for v in range(-1, 20):
            env = {'charCount:bytes.now': Fraction(v),
                   'len:bytes.now': Fraction(10)}
            self.assertEqual(deep_sat('specs.charCount bytes.now ≤ 12', env),
                             0 <= v <= 10 and v <= 12, v)

    def test_structural_stays_opaque(self):
        r = analyse_clause('specs.ValidHeap self.now')
        self.assertEqual(r['status'], 'opaque')
        r = analyse_clause(
            'specs.ValidHeap self.old × specs.AllocArgsInRange size align')
        self.assertEqual(r['status'], 'opaque')
        r = analyse_clause('length result ≡ 0 × specs.NoChildren arena.now handle')
        self.assertEqual(r['status'], 'linear+opaque')

    def test_z_constants(self):
        for v in (-8193, -8192, -8191, 0, 8191, 8192, 8193):
            spec = -8192 <= v <= 8192
            self.assertEqual(deep_sat(
                'specs.z_le specs.z_neg8192 result × '
                'specs.z_le result specs.z_8192',
                {'result': Fraction(v)}), spec, v)


if __name__ == '__main__':
    unittest.main()
