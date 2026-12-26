import sys, os, unittest, random
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
sys.path.insert(0, os.path.dirname(__file__))
from fractions import Fraction
from rattle_light.kernel import lin, prove
from rattle_light.trusted import verify_cert
from spec import holds, spec_accepts

def rand_form(rng, vs):
    return lin({v: rng.randint(-3, 3) for v in vs if rng.random() < 0.8},
               rng.randint(-5, 5), strict=rng.random() < 0.25)

class ProofInterim(unittest.TestCase):
    def test_trusted_matches_spec_random(self):
        rng = random.Random(20261226)
        for _ in range(3000):
            vs = ['x', 'y', 'z'][:rng.randint(1, 3)]
            hyps = [rand_form(rng, vs) for _ in range(rng.randint(0, 4))]
            goal = rand_form(rng, vs)
            mults = [Fraction(rng.randint(-2, 4), rng.randint(1, 3)) for _ in hyps]
            self.assertEqual(verify_cert(hyps, goal, mults),
                             spec_accepts(hyps, goal, mults))
    def test_soundness_sampling(self):
        # Whenever verifier accepts, every sampled env satisfying hyps
        # must satisfy goal. (Sampling = testing, not proof.)
        rng = random.Random(7); accepted = 0
        for _ in range(2000):
            vs = ['x', 'y']
            hyps = [rand_form(rng, vs) for _ in range(3)]
            goal = rand_form(rng, vs)
            cert = prove(hyps, goal)
            if cert is None: continue
            self.assertTrue(verify_cert(hyps, goal, cert)); accepted += 1
            for _ in range(50):
                env = {v: Fraction(rng.randint(-20, 20), rng.randint(1, 4)) for v in vs}
                if all(holds(h, env) for h in hyps):
                    self.assertTrue(holds(goal, env), (hyps, goal, cert, env))
        self.assertGreater(accepted, 50)
    def test_forged_mutations(self):
        hyps = [lin({'x': 1}, -10), lin({'y': 1}, -3)]
        goal = lin({'x': 1, 'y': 1}, -13)
        cert = prove(hyps, goal); self.assertTrue(verify_cert(hyps, goal, cert))
        for bad in ([Fraction(1), Fraction(0)], [Fraction(2), Fraction(1)],
                    [Fraction(-1), Fraction(1)], [Fraction(1)],
                    [Fraction(1), Fraction(1), Fraction(0)],
                    [Fraction(1, 2), Fraction(1, 2)]):
            self.assertFalse(verify_cert(hyps, goal, bad), bad)
    def test_strict_edges(self):
        # x<10 |- x<10 (strict hyp, slack 0); x<=10 does NOT |- x<10
        self.assertTrue(verify_cert([lin({'x':1},-10,True)], lin({'x':1},-10,True), [Fraction(1)]))
        self.assertFalse(verify_cert([lin({'x':1},-10)], lin({'x':1},-10,True), [Fraction(1)]))
        # x<=9 |- x<10 (slack 1)
        self.assertTrue(verify_cert([lin({'x':1},-9)], lin({'x':1},-10,True), [Fraction(1)]))
        # zero multiplier on strict hyp must not count
        self.assertFalse(verify_cert([lin({'x':1},-10,True), lin({'x':1},-10)],
                                     lin({'x':1},-10,True), [Fraction(0), Fraction(1)]))
    def test_empty_hyps(self):
        self.assertTrue(verify_cert([], lin({}, -1), []))       # 0<=1... const -1 <=0
        self.assertFalse(verify_cert([], lin({}, 1), []))
        self.assertFalse(verify_cert([], lin({'x':1}, -1), []))

if __name__ == '__main__':
    unittest.main()
