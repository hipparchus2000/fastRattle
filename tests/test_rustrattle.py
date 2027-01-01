"""Rust-comment contract extraction/checking tests."""
import sys, os, json, tempfile, unittest
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from rattle_light.rustrattle import extract, check

GUID = '592705f0-dde3-557a-822e-adca05938ee3'
SRC = f'''// LENAOS-LINK: {GUID} component=aes area=aes
//! demo

// @contract guid={GUID} component=aes
// @requires {{ 0 <= n }}
// @requires {{ n <= 32 }}
// @ensures {{ result <= n }}
pub fn clamp32(n: usize) -> usize {{ n }}

// @contract guid={GUID} component=aes
// @requires {{ n <= 16,
//              m <= 16 }}
// @ensures {{ result <= 32 }}
fn add16(n: usize, m: usize) -> usize {{ n + m }}
'''


class RustContracts(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.mkdtemp()
        with open(os.path.join(self.dir, 'lib.rs'), 'w') as fh:
            fh.write(SRC)
        self.index = os.path.join(self.dir, 'GUID-INDEX.json')
        with open(self.index, 'w') as fh:
            json.dump([{'guid': GUID, 'component': 'aes'}], fh)

    def test_extract(self):
        clauses, findings = extract(self.dir)
        self.assertEqual(findings, [])
        self.assertEqual(len(clauses), 5)
        self.assertEqual({c['function'] for c in clauses},
                         {'clamp32', 'add16'})

    def test_check_clean(self):
        r = check(self.dir, deep=True, guid_index=self.index)
        self.assertEqual(r['findings'], [], r['findings'])
        self.assertEqual(r['parsed'], 5)
        self.assertEqual(r['contracted_functions'], 2)

    def test_coverage_figures(self):
        r = check(self.dir, guid_index=self.index)
        cov = r['coverage']
        self.assertEqual(cov['functions_total'], 2)
        self.assertEqual(cov['functions_contracted'], 2)
        self.assertEqual(cov['functions_contracted_percent'], 100.0)
        self.assertEqual(cov['clauses_checked'], 5)
        self.assertIn('basis', cov)

    def test_guid_mismatch_is_finding(self):
        with open(os.path.join(self.dir, 'bad.rs'), 'w') as fh:
            fh.write(SRC.replace(GUID, GUID[:-1] + '0', 2))
        r = check(self.dir, guid_index=self.index)
        kinds = {f['kind'] for f in r['findings']}
        self.assertTrue(kinds & {'guid-mismatch-link',
                                 'guid-not-in-index'}, kinds)

    def test_vacuous_requires(self):
        with open(os.path.join(self.dir, 'vac.rs'), 'w') as fh:
            fh.write(f'''// @contract guid={GUID} component=aes
// @requires {{ n <= 3 }}
// @requires {{ 5 <= n }}
// @ensures {{ result <= n }}
fn f(n: usize) -> usize {{ n }}
''')
        r = check(self.dir, deep=True, guid_index=self.index)
        self.assertIn('vacuous-requires',
                      {f['kind'] for f in r['findings']})

    def test_orphan_and_malformed(self):
        with open(os.path.join(self.dir, 'orphan.rs'), 'w') as fh:
            fh.write(f'''// @contract guid={GUID} component=aes
// @requires {{ n <= 3 }}
const X: usize = 1;
// @requires n <= 3
fn g() {{}}
''')
        r = check(self.dir)
        kinds = {f['kind'] for f in r['findings']}
        self.assertIn('orphan-contract', kinds)
        self.assertIn('malformed-clause', kinds)

    def test_unparsed_clause_not_dropped(self):
        with open(os.path.join(self.dir, 'unparsed.rs'), 'w') as fh:
            fh.write(f'''// @contract guid={GUID} component=aes
// @requires {{ ... }}
fn h() {{}}
''')
        r = check(self.dir)
        self.assertIn('unparsed-clause',
                      {f['kind'] for f in r['findings']})


if __name__ == '__main__':
    unittest.main()
