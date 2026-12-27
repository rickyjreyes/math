import unittest

from check_proof_markers import find_markers


class ProofMarkerTests(unittest.TestCase):
    def assert_markers(self, text, expected):
        self.assertEqual([m for _, m in find_markers(text)], expected)

    def test_markers_in_code_are_found(self):
        self.assert_markers("theorem a : True := by\n  sorry\n", ["sorry"])
        self.assert_markers("theorem a : True := by sorry\n", ["sorry"])
        self.assert_markers("theorem a : True := (sorry)\n", ["sorry"])
        self.assert_markers("  admit\n", ["admit"])
        self.assert_markers("axiom bad : False\n", ["axiom"])
        self.assert_markers("private axiom bad : False\n", ["axiom"])
        self.assert_markers("@[simp] axiom bad : False\n", ["axiom"])

    def test_prose_is_ignored(self):
        self.assert_markers("/-- No normalization\naxiom is imposed. -/\ntheorem a : True := trivial\n", [])
        self.assert_markers("/- outer /- sorry -/ sorry -/\n", [])
        self.assert_markers("-- sorry\n", [])
        self.assert_markers('def s := "say \\" sorry"\n', [])

    def test_code_after_comment_or_string_is_checked(self):
        self.assert_markers("/- text -/ axiom bad : False\n", ["axiom"])
        self.assert_markers('def s := "a" -- x\naxiom bad : False\n', ["axiom"])
        self.assert_markers("def c := '\"'\naxiom bad : False\n", ["axiom"])
        self.assert_markers("def h' := 1\naxiom bad : False\n", ["axiom"])

    def test_other_identifiers_are_ignored(self):
        self.assert_markers("#print axioms foo\n#check sorryAx'\n#check foo.axiom\n", [])

    def test_line_numbers_are_kept(self):
        self.assertEqual(find_markers('/- a\nb -/\n"x\ny"\nsorry\n'), [(5, "sorry")])


if __name__ == "__main__":
    unittest.main()
