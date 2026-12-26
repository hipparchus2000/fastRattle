import sys, os, unittest, tempfile
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from fractions import Fraction
from rattle_light.kernel import lin, prove, verify_cert
from rattle_light.vcgen import check_function
from rattle_light.classify import tier, Cache

V = lambda n: ('var', n); C = lambda n: ('const', n)

class Kernel(unittest.TestCase):
    def test_bounds_chain(self):
        hyps = [lin({'x': 1}, -10), lin({'x': -1}, 0)]      # x<=10, x>=0
        goal = lin({'x': 1}, -11)                            # x<=11
        cert = prove(hyps, goal)
        self.assertIsNotNone(cert); self.assertTrue(verify_cert(hyps, goal, cert))
    def test_false_goal_rejected(self):
        hyps = [lin({'x': 1}, -10)]
        self.assertIsNone(prove(hyps, lin({'x': -1}, 0)))    # x>=0 unprovable
    def test_forged_cert_rejected(self):
        hyps = [lin({'x': 1}, -10)]; goal = lin({'x': 1}, -5)
        self.assertFalse(verify_cert(hyps, goal, [Fraction(1)]))
        self.assertFalse(verify_cert(hyps, goal, [Fraction(-1)]))
    def test_strict(self):
        hyps = [lin({'x': 1}, -10, strict=True)]             # x<10
        goal = lin({'x': 1}, -10)                            # x<=10
        cert = prove(hyps, goal)
        self.assertTrue(verify_cert(hyps, goal, cert))

class VC(unittest.TestCase):
    def test_clamp(self):
        # if x>10 then y=10 else y=x ; ensures y<=10 (bounds-clamp shape)
        r = check_function([], [
            ('if', ('>', V('x'), C(10)),
             [('assign', 'y', C(10))], [('assign', 'y', V('x'))])],
            [('<=', V('y'), C(10))])
        self.assertTrue(all(x['proved'] for x in r), r)
    def test_index_bounds(self):
        r = check_function([('<', V('i'), V('n')), ('>=', V('i'), C(0))],
                           [('index', V('i'), V('n'))], [])
        self.assertTrue(all(x['proved'] for x in r), r)
    def test_index_unproved_reported(self):
        r = check_function([], [('index', V('i'), V('n'))], [])
        self.assertFalse(all(x['proved'] for x in r))  # honest failure
    def test_overflow(self):
        r = check_function([('<=', V('a'), C(100)), ('<=', V('b'), C(100)),
                            ('>=', V('a'), C(0)), ('>=', V('b'), C(0))],
                           [('add_checked', 's', V('a'), V('b'))],
                           [('<=', V('s'), C(200))])
        self.assertTrue(all(x['proved'] for x in r), r)
    def test_total_len_shape(self):
        # sha256-style: total' = total + len, buffer' < 64
        r = check_function([('<', V('buf'), C(64))],
                           [('assign', 'total2', ('add', V('total'), V('len')))],
                           [('<=', V('total2'), ('add', V('total'), V('len'))),
                            ('>=', V('total2'), V('total'))])
        # second ensures needs len>=0: must be reported unproved
        self.assertEqual([x['proved'] for x in r], [True, False])

class ClassifyCache(unittest.TestCase):
    def test_tiers(self):
        self.assertEqual(tier('result ≤ 10'), 'A')
        self.assertEqual(tier('specs.fin_le result specs.fin1'), 'B')
        self.assertEqual(tier('specs.is_ok result → result ≤ 3'), 'B')
        self.assertEqual(tier('specs.ValidHeap self.now'), 'C')
    def test_cache(self):
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, 'c.json'); c = Cache(p)
            c.store('sha256', 'abc', 'guid-1', {'proved': 3}); c.save()
            c2 = Cache(p)
            self.assertIsNotNone(c2.lookup('sha256', 'abc'))
            self.assertIsNone(c2.lookup('sha256', 'changed'))

if __name__ == '__main__':
    unittest.main()
