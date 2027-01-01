"""Body-level VC + checker-bug regression tests.

Synthetic functions use the same dict shape as extract_functions.
Boundary pattern: limit-1/limit/limit+1 plus seeded random via
counterexample_search. Mutation sensitivity: flipping a bound or
strictness in the contract must turn a proved VC into an
unproved VC and/or a concrete counterexample.
"""
import sys, os, random, unittest
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from fractions import Fraction
from rattle_light.kernel import Lin, lin, prove, verify_cert, scale
from rattle_light.bodycheck import check_function, unsat
from rattle_light.deep import analyse_clause, deep_cases
from rattle_light.parser import parse_clause, print_clause, ParseError
from rattle_light.encode import encode, UnsupportedClause
from rattle_light.vcgen import check_function as vc_check
from rattle_light.classify import tier


def fn(body, contracts, params='n: u32', ret='u32', siblings=None):
    f = {'component': 'synthetic', 'name': 'f', 'line': 1,
         'params_txt': params, 'ret': ret, 'contracts': contracts,
         'body': body, 'consts': {}}
    if siblings:
        f['_siblings'] = siblings
    return f


def run(f):
    return check_function(f, random.Random(20261226))


class KernelRegressions(unittest.TestCase):
    def test_strict_unsat(self):
        # x < 0 and x >= 0: Farkas sum is 0 < 0 with zero slack;
        # false goal must be 0<0, not 1<=0.
        self.assertTrue(unsat([lin({'x': 1}, 0, strict=True),
                               lin({'x': -1}, 0)]))
        self.assertFalse(unsat([lin({'x': 1}, -1),
                                lin({'x': -1}, 0)]))

    def test_contradictory_hyps_cert_always_verifies(self):
        hyps = [lin({'n': 1}, -16), lin({'n': -1}, 17)]
        for goal in (lin({}, 0, strict=True), lin({'result': 1}, -6),
                     lin({'n': 1}, -100)):
            cert = prove(hyps, goal)
            if cert is not None:
                self.assertTrue(verify_cert(hyps, goal, cert))

    def test_trusted_duplicate_coeffs_summed(self):
        # goal -4x <= 0 written with duplicate x coefficients;
        # hyp x <= 0 does not prove it (x=-1 is a counterexample)
        goal = Lin((('x', Fraction(-5)), ('x', Fraction(1))),
                   Fraction(0), False)
        self.assertFalse(verify_cert([lin({'x': 1}, 0)], goal,
                                     [Fraction(1)]))

    def test_scale_rejects_nonpositive(self):
        with self.assertRaises(ValueError):
            scale(lin({'x': 1}, -1, strict=True), 0)
        with self.assertRaises(ValueError):
            scale(lin({'x': 1}, -1), -1)


class DeepRegressions(unittest.TestCase):
    def test_arrow_polarity_not_conjunction(self):
        # x<=0 -> x>=1 is satisfiable (x=2); encoding it as the
        # conjunction would make it look inconsistent.
        r = analyse_clause('x ≤ 0 → x ≥ 1')
        self.assertEqual(r['status'], 'linear')
        domains, n = {}, [0]
        def fresh(p):
            n[0] += 1
            return f'{p}{n[0]}'
        cases, opaque = deep_cases(parse_clause('x ≤ 0 → x ≥ 1'),
                                   domains, fresh)
        self.assertFalse(opaque)
        self.assertFalse(all(unsat(c) for c in cases))

    def test_case_truncation_is_opaque(self):
        body = ' ⊎ '.join(f'x ≡ {i}' for i in range(1, 41))
        r = analyse_clause(body)
        self.assertNotEqual(r['status'], 'linear')
        self.assertTrue(any(o.startswith('case-truncation')
                            for o in r['opaque']))

    def test_helper_arity_and_opaque_args(self):
        for body in ('specs.z_le x', 'specs.z_between x lo',
                     'specs.z_le x y z',
                     'result ≡ specs.andb (specs.andb a b) c',
                     'specs.z_neg ≡ 1', 'specs.z_neg1_0 ≡ 1'):
            # Exact fragment must reject all of these; --deep
            # census may relax nested apps only as labelled
            # uninterpreted abstraction.
            r = analyse_clause(body, relax=False)
            self.assertNotEqual(r['status'], 'linear', body)

    def test_z_between_negative_rejected(self):
        domains, n = {}, [0]
        def fresh(p):
            n[0] += 1
            return f'{p}{n[0]}'
        cases, opaque = deep_cases(
            parse_clause('specs.z_between a lo hi'), domains, fresh)
        self.assertFalse(opaque)
        # a=lo=hi=-3 must not satisfy the encoding
        env = {'a': Fraction(-3), 'lo': Fraction(-3),
               'hi': Fraction(-3)}
        def sat(forms):
            return all(sum(c * env.get(v, Fraction(0))
                           for v, c in f.coeffs) + f.const <= 0
                       for f in forms)
        self.assertFalse(any(sat(c) for c in cases))

    def test_tags_distinct(self):
        domains, n = {}, [0]
        def fresh(p):
            n[0] += 1
            return f'{p}{n[0]}'
        cases, opaque = deep_cases(
            parse_clause('specs.is_ok r × specs.is_err r'),
            domains, fresh)
        self.assertFalse(opaque)
        self.assertTrue(all(unsat(c + list(domains.values()))
                            for c in cases))

    def test_mod_opaque(self):
        # Exact fragment: mod stays opaque (goal proving).
        r = analyse_clause('x % 8 ≡ 0', relax=False)
        self.assertEqual(r['status'], 'opaque')
        # --deep census: labelled div/mod relaxation.
        r = analyse_clause('x % 8 ≡ 0')
        self.assertEqual(r['status'], 'linear')
        self.assertIn('divmod', r['relaxations'])


class ParserRegressions(unittest.TestCase):
    def test_field_hyphen_and_octal(self):
        self.assertEqual(parse_clause('result ≡ self.field-0')[3],
                         ('atom', 'self.field-0'))
        self.assertEqual(parse_clause('x - 0 ≤ y')[1], '<=')
        self.assertEqual(parse_clause('result ≤ 0o777')[3],
                         ('num', 0o777))

    def test_lambda_multi_binder(self):
        ast = parse_clause('λ x y. x ≤ y')
        self.assertEqual(ast[0], 'lambda')
        self.assertEqual(ast[2][0], 'lambda')

    def test_bad_numeral_and_app_head(self):
        for s in ('x ≤ 0X10', 'x ≤ 123abc', '2 x ≤ 3'):
            with self.assertRaises(ParseError, msg=s):
                parse_clause(s)

    def test_print_app_head_parenthesised(self):
        ast = ('app', ('app', ('atom', 'f'), [('atom', 'a')]),
               [('atom', 'b')])
        self.assertEqual(parse_clause(print_clause(ast)), ast)


class EncodeVcgenClassify(unittest.TestCase):
    def test_encode_rejects_truthiness_and_reserved(self):
        with self.assertRaises(UnsupportedClause):
            encode(('bool', 'b', 'false'))
        with self.assertRaises(UnsupportedClause):
            encode(('cmp', '<=', ('var', 'len:xs'), ('const', 3)))
        with self.assertRaises(UnsupportedClause):
            encode(('cmp', '<=', ('bogus', 'x'), ('const', 3)))

    def test_result_some_none_distinct(self):
        forms = encode(('and', [('result_is', 'r', 'some'),
                                ('result_is', 'r', 'none')]))
        self.assertTrue(unsat(forms))

    def test_vcgen_equality(self):
        V = lambda n: ('var', n); C = lambda n: ('const', n)
        r = vc_check([('==', V('x'), C(3))], [],
                     [('==', V('x'), C(3)), ('!=', V('x'), C(4))])
        self.assertTrue(all(x['proved'] for x in r), r)
        r = vc_check([], [('if', ('==', V('x'), C(3)),
                           [('assign', 'y', C(1))],
                           [('assign', 'y', C(2))])],
                     [('>=', V('y'), C(1)), ('<=', V('y'), C(2))])
        self.assertTrue(all(x['proved'] for x in r), r)

    def test_classify_allowlist(self):
        self.assertEqual(tier('specs.z_unknown x'), 'C')
        self.assertEqual(tier('specs.fin_neg_2pow100'), 'B')
        self.assertEqual(tier('specs.fin_le result specs.fin1'), 'B')


class BodyVC(unittest.TestCase):
    def test_bool_equivalence(self):
        r = run(fn('n >= 10 && n <= 40',
                   [('ensures', 'result ≡ (n >= 10 && n <= 40)')],
                   ret='bool'))
        self.assertEqual(r['status'], 'checked')
        self.assertEqual(r['vcs']['unproved'], 0, r)
        self.assertFalse(r['findings'])

    def test_clamp_and_mutation(self):
        body = 'n.clamp(0, 16)'
        good = run(fn(body, [('ensures', 'result ≤ 16')]))
        self.assertEqual(good['vcs']['unproved'], 0, good)
        bad = run(fn(body, [('ensures', 'result ≤ 15')]))
        self.assertTrue(bad['findings'], bad)
        self.assertEqual(bad['findings'][0]['env']['n'], 16)

    def test_checked_add_window_fits(self):
        body = ('iova.checked_add(len).map_or(false, '
                '|end| end <= limit)')
        r = run(fn(body,
                   [('requires', 'len > 0'),
                    ('ensures',
                     'result ≡ (iova + len <= limit)')],
                   params='iova: u64, len: u64, limit: u64',
                   ret='bool'))
        self.assertEqual(r['status'], 'checked', r)
        self.assertEqual(r['vcs']['unproved'], 0, r)
        self.assertFalse(r['findings'])

    def test_match_from_u32_shape(self):
        body = 'match n { 0 => 10, 1 => 20, _ => 30 }'
        r = run(fn(body, [('ensures', 'result ≤ 30')]))
        self.assertEqual(r['vcs']['unproved'], 0, r)

    def test_self_setter_frame(self):
        r = run(fn('self.mic_muted = on;',
                   [('ensures', 'self.new.mic_muted ≡ on')],
                   params='&mut self, on: bool', ret=None))
        self.assertEqual(r['status'], 'checked', r)
        self.assertEqual(r['vcs']['unproved'], 0, r)

    def test_struct_length(self):
        r = run(fn('vec![1, 2, 3]',
                   [('ensures', 'length result ≡ 3')],
                   params='', ret='Vec<u8>'))
        self.assertEqual(r['vcs']['unproved'], 0, r)

    def test_index_div_overflow_obligations(self):
        r = run(fn('let a = [10, 20, 30]; a[n as usize]',
                   [('requires', 'n < 3'),
                    ('ensures', 'result ≥ 0')]))
        self.assertEqual(r['status'], 'checked', r)
        self.assertFalse(r['findings'])
        r = run(fn('100 / n', [('ensures', 'result ≤ 100')]))
        self.assertTrue(any(f['kind'] ==
                            'body-obligation-violation'
                            for f in r['findings']), r)
        r = run(fn('n + 1', [('ensures', 'result ≥ 1')]))
        self.assertTrue(r['vcs']['unproved'] > 0, r)

    def test_vacuous_and_impossible(self):
        r = run(fn('n', [('requires', 'n ≤ 16 × n ≥ 17'),
                         ('ensures', 'result ≤ 16')]))
        self.assertTrue(any(f['kind'] == 'vacuous-requires'
                            for f in r['findings']), r)
        r = run(fn('n', [('requires', 'n ≥ 20'),
                         ('ensures', 'n ≤ 16')]))
        self.assertTrue(any(f['kind'] == 'impossible-contract'
                            for f in r['findings']), r)

    def test_relaxed_fin_binder_inconsistency(self):
        r = run(fn('n', [('requires',
                          'specs.fin_le n 16 × n ≥ 17'),
                         ('ensures', 'result ≤ 16')]))
        self.assertTrue(any(f['kind'] == 'vacuous-requires'
                            for f in r['findings']), r)

    def test_inline_sibling_and_loop(self):
        helper = {'component': 'synthetic', 'name': 'helper',
                  'line': 1, 'params_txt': 'n: u32', 'ret': 'u32',
                  'contracts': [], 'body': 'n * 2', 'consts': {}}
        r = run(fn('helper(n) + 1',
                   [('requires', 'n ≤ 9'),
                    ('ensures', 'result ≤ 19')],
                   siblings={'helper': [helper]}))
        self.assertEqual(r['vcs']['unproved'], 0, r)
        r = run(fn('let mut x = 0; for i in 0..16 { x += i; } x',
                   [('ensures', 'result ≡ 120')],
                   params='', ret='u32'))
        self.assertEqual(r['status'], 'checked', r)
        self.assertFalse(r['findings'], r)

    def test_cex_runs_for_symbolically_unsupported(self):
        # bitwise xor: symbolic fragment rejects, concrete
        # search still evaluates and finds n=0 -> 4 > 3
        r = run(fn('(n ^ 3) + 1', [('ensures', 'result ≤ 3')]))
        self.assertEqual(r['status'], 'body-unsupported', r)
        self.assertTrue(r['findings'], r)


if __name__ == '__main__':
    unittest.main()
