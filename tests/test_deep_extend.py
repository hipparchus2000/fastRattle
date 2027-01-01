"""--deep extension tests (1 Jan 2027): float bounds, constructor
coding, negated tags, div/mod and uninterpreted abstraction.

Soundness contract: relaxations are inconsistency-sound only.
Exact mode (relax=False, goal proving) must keep fin/mod/apps
opaque; a relaxed encoding must never prove a goal.
"""
import sys, os, unittest
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from fractions import Fraction
from rattle_light.deep import analyse_clause, deep_cases, fin_constant
from rattle_light.parser import parse_clause
from rattle_light.bodycheck import unsat, prove_prop
from rattle_light.kernel import lin


def cases_of(body, relax=True):
    domains, n = {}, [0]

    def fresh(p):
        n[0] += 1
        return f'{p}{n[0]}'

    cases, opaque = deep_cases(parse_clause(body), domains, fresh,
                               relax=relax, registry={},
                               relaxed=set())
    return cases, opaque, domains


class FinConstants(unittest.TestCase):
    def test_values(self):
        self.assertEqual(fin_constant('specs.fin0'), Fraction(0))
        self.assertEqual(fin_constant('specs.fin80'), Fraction(80))
        self.assertEqual(fin_constant('specs.fin_neg80'), Fraction(-80))
        self.assertEqual(fin_constant('specs.fin_2pow31'),
                         Fraction(2 ** 31))
        self.assertEqual(fin_constant('specs.fin_neg_2pow31'),
                         Fraction(-2 ** 31))
        self.assertEqual(fin_constant('specs.fin16777216'),
                         Fraction(16777216))
        self.assertEqual(fin_constant('specs.fin1e36'),
                         Fraction(10 ** 36))
        self.assertEqual(fin_constant('specs.fin_max'),
                         Fraction(16777215) * 2 ** 104)
        self.assertEqual(fin_constant('specs.fin_inf'), 'inf')
        self.assertIsNone(fin_constant('specs.fin_le'))
        self.assertIsNone(fin_constant('specs.foo'))


class FloatBounds(unittest.TestCase):
    def test_relax_linear_exact_opaque(self):
        r = analyse_clause('specs.fin_le lo hi')
        self.assertEqual(r['status'], 'linear')
        self.assertIn('float-bound', r['relaxations'])
        r = analyse_clause('specs.fin_le lo hi', relax=False)
        self.assertEqual(r['status'], 'opaque')

    def test_fin_bound_contradiction_is_real(self):
        # fin_le x fin1 and x >= 2 cannot both hold (NaN makes
        # fin_le false, so no NaN escape).
        cases, opaque, domains = cases_of(
            'specs.fin_le x specs.fin1 × x ≥ 2')
        self.assertFalse(opaque)
        self.assertTrue(all(unsat(c + list(domains.values()))
                            for c in cases))

    def test_negated_fin_stays_opaque(self):
        # not fin_le is x > y OR NaN; x > y alone is stronger
        # than the truth and must never be encoded.
        r = analyse_clause('¬ specs.fin_le x y')
        self.assertNotEqual(r['status'], 'linear')

    def test_relaxed_fin_never_proves_goal(self):
        # hyps x <= 1 must not prove fin_le x fin1 (x could be
        # NaN in the real semantics; exact mode keeps it opaque).
        domains, n = {}, [0]

        def fresh(p):
            n[0] += 1
            return f'{p}{n[0]}'

        hyps = [lin({'x': 1}, -1)]
        with self.assertRaises(Exception):
            prove_prop(hyps, parse_clause('specs.fin_le x specs.fin1'),
                       domains, fresh)


class ConstructorCoding(unittest.TestCase):
    def test_distinct_constructors_contradict(self):
        cases, opaque, domains = cases_of(
            'result ≡ Ok fs × result ≡ Err e', relax=False)
        self.assertFalse(opaque)
        self.assertTrue(all(unsat(c + list(domains.values()))
                            for c in cases))

    def test_same_constructor_payloads_do_not_contradict(self):
        cases, opaque, domains = cases_of(
            'result ≡ Ok fs × result ≡ Ok gs', relax=False)
        self.assertFalse(opaque)
        self.assertFalse(all(unsat(c + list(domains.values()))
                             for c in cases))

    def test_enum_and_list_coding(self):
        for body in (
                'self.now.mode ≡ types.ListenMode.WakeWord × '
                'self.now.mode ≡ types.ListenMode.Sleep',
                'result.now ≡ [ 122, 101 ] × result.now ≡ [ 111 ]'):
            cases, opaque, domains = cases_of(body, relax=False)
            self.assertFalse(opaque, body)
            self.assertTrue(all(unsat(c + list(domains.values()))
                                for c in cases), body)

    def test_negated_tag(self):
        r = analyse_clause('specs.is_ok result → x ≤ 1 × '
                           '¬ specs.is_ok result → x ≥ 2',
                           relax=False)
        self.assertEqual(r['status'], 'linear')


class Relaxations(unittest.TestCase):
    def test_divmod_impossible_remainder(self):
        cases, opaque, domains = cases_of('x % 8 ≡ 9')
        self.assertFalse(opaque)
        self.assertTrue(all(unsat(c + list(domains.values()))
                            for c in cases))

    def test_divmod_relaxation_is_weaker_not_stronger(self):
        # x % 8 == 0 and x == 3 is really impossible, but the
        # rational-quotient relaxation admits q = 3/8, so it
        # must NOT report a contradiction.
        cases, opaque, domains = cases_of('x % 8 ≡ 0 × x ≡ 3')
        self.assertFalse(opaque)
        self.assertFalse(all(unsat(c + list(domains.values()))
                             for c in cases))

    def test_uninterpreted_app(self):
        r = analyse_clause('result ≡ specs.usedBytes self.now × '
                           'result ≤ 100')
        self.assertEqual(r['status'], 'linear')
        self.assertIn('uninterpreted-app', r['relaxations'])
        r = analyse_clause('result ≡ specs.usedBytes self.now',
                           relax=False)
        self.assertEqual(r['status'], 'opaque')

    def test_binder_and_structural_stay_opaque(self):
        r = analyse_clause(
            '(i : ℕ) → i < length xs → specs.nth xs i ≡ 0')
        self.assertNotEqual(r['status'], 'linear')
        r = analyse_clause('specs.ValidHeap self.now')
        self.assertEqual(r['status'], 'opaque')


if __name__ == '__main__':
    unittest.main()
