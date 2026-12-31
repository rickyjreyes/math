import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import manuscripts as m


class Names(unittest.TestCase):
    def test_public_names_drop_identifiers(self):
        for source, name in {
            "papers/e16-linear-x/main.tex": "linear-x",
            "papers/bounded-curvature-e69/main.tex": "bounded-curvature",
            "papers/m6b-closure/main.tex": "closure",
            "papers/wct-e18-flow/main.tex": "wct-flow",
            "papers/sm-v18-obstruction/main.tex": "sm-obstruction",
            "papers/flow/E14_full_proof.tex": "flow-full-proof",
            "papers/regularized-l2-bound/main.tex": "regularized-l2-bound",
            "overview.tex": "overview",
        }.items():
            self.assertEqual(m.public_name(source), name)

    def test_identifiers_in_titles(self):
        for bad in ("E59: Projection", "M2 + E17: Positivity", "The S004 Scalar", "the v18 Model", "M6B: X"):
            self.assertRegex(bad, m.IDENT_TITLE)
        for good in ("A Lean 4 Formalization", "An L2 Bound", "Hamiltonian on ℝ²", "in H^2"):
            self.assertNotRegex(good, m.IDENT_TITLE)

    def test_title_parsing(self):
        tex = r'\hypersetup{pdftitle={L\unichar{"221E} Bound},x=1}' + "\n" + r"\title[Short]{A \textbf{B} C}"
        self.assertEqual(m.pdf_title(tex), "L∞ Bound")
        self.assertEqual(m.visible_title(tex), r"A \textbf{B} C")


class Publication(unittest.TestCase):
    def test_new_manuscript_gets_a_pdf_beside_its_source(self):
        with tempfile.TemporaryDirectory() as tmp:
            paper = Path(tmp) / "papers/e99-new-result"
            paper.mkdir(parents=True)
            (paper / "main.tex").write_text("\\documentclass{article}")
            (paper / "section.tex").write_text("an included fragment")
            docs = m.discover(Path(tmp))
        self.assertEqual([d["name"] for d in docs], ["new-result"])
        self.assertEqual(m.canonical_pdf(docs[0]), "papers/e99-new-result/new-result.pdf")

    def test_every_document_has_its_own_pdf_beside_its_source(self):
        docs = m.discover()
        pdfs = [m.canonical_pdf(d) for d in docs]
        self.assertEqual(len(set(pdfs)), len(docs))
        for d, pdf in zip(docs, pdfs):
            self.assertEqual(Path(pdf).parent, Path(d["source"]).parent)
            self.assertNotRegex(Path(pdf).stem, m.IDENT_SLUG)

    def test_a_pdf_in_git_does_not_imply_publication(self):
        meta, pubs = m.entries(), m.publications()
        unpublished = [d for d in m.discover() if meta[d["source"]]["id"] not in pubs]
        self.assertTrue(unpublished)
        for d in unpublished:
            self.assertNotIn("existing publication", m.action(d, None, "x"))

    def test_incomplete_publication_record_is_rejected(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(m, "BATCH", Path(tmp)):
            record = {"status": "published", "aixiv_id": "2612.00001", "version": 1,
                      "abs_url": "https://aixiv.online/abs/2612.00001", "evidence": "receipt"}
            path = Path(tmp) / "known-publications.json"
            path.write_text(json.dumps({"x": record}))
            self.assertIn("x", m.publications())
            for key in record:
                path.write_text(json.dumps({"x": {k: v for k, v in record.items() if k != key}}))
                with self.assertRaises(m.Problem, msg=key):
                    m.publications()


if __name__ == "__main__":
    unittest.main()
