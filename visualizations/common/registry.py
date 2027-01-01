"""Bibliographic and provenance registry for the 17 aiXiv manuscripts.

Every figure script looks up its manuscript here. The aiXiv version and the
SHA-256 hashes identify the exact published files that were read on
2027-01-01 when the figures were designed. ``local_source`` is the LaTeX
source in a Git repository; ``source_match`` records how it compares with the
published file.
"""

MATH_REPO = "rickyjreyes/math"
MATH_REV = "35a12ab8290c88ead5e1b5903bee79e8f671ba4a"
PVNP_REPO = "rickyjreyes/PVNP"
PVNP_REV = "cbbd6144d3beb7c4e1c1802079825529c54deb80"

_M = dict(repo=MATH_REPO, rev=MATH_REV)
_P = dict(repo=PVNP_REPO, rev=PVNP_REV)

PAPERS = {
    "2612.13233": dict(
        version=1, slug="orbital-stability",
        title="Orbital Stability of the Complete Minimizing Set for a Fourth-Order "
              "Cubic–Quintic Schrödinger Equation",
        local_source="papers/orbital-stability-fourth-order-cubic-quintic/main.tex", **_M,
        pdf_sha256="b4b0a7d9860d3da99044254223d44a9a5b298bd45986be3eb99d95794b5cb321",
        src_sha256="e5abf2bccac704554992638a195b2130d431c0a7651c85677a489dc66e17f0ce",
        source_match="identical apart from two added PDF-metadata lines (\\hypersetup)"),
    "2612.13256": dict(
        version=4, slug="complex-swift-hohenberg-torus",
        title="The Complex Swift–Hohenberg Equation on a Flat Torus: A Variational "
              "Exposition and Lean 4 Verification",
        local_source="papers/band-pass-amplitude-negative-gradient-flow/main.tex", **_M,
        pdf_sha256="738cd03ca22904a0063692fe23af24b3f09ca795f5322ae0f76ddaf5a07af011",
        src_sha256=None,
        source_match="published PDF text identical to the local canonical PDF"),
    "2612.13257": dict(
        version=2, slug="band-selective-resolvent",
        title="Formalizing Band-Selective Fourth-Order Resolvents and Green Functions in Lean 4",
        local_source="papers/band-selective-green-kernel-bound/main.tex", **_M,
        pdf_sha256="3cecc93707c832340dba6f3c740c8ac8fca0fbc27528e4d2031b6abc88ada6c2",
        src_sha256="1d3ac4c4ca97bfde5a8eddbc57e27fc708325692da522967653f421a95e95038",
        source_match="identical (after CRLF normalisation)"),
    "2612.13258": dict(
        version=2, slug="linear-spectral-concentration",
        title="Linear Spectral Concentration and Convergence of the Dominant Fourier Wavenumber",
        local_source="papers/e16-linear-spectral-concentration/main.tex", **_M,
        pdf_sha256="9acbe7c0779dc7a57f9765bf987590a8c3da08993490b748929e1f5fe3d13d52",
        src_sha256="d07c02aa00ed5825541dee9d7e39cd2700bd15e4cfb756fdc46ca67c0ce05a9a",
        source_match="identical"),
    "2612.13259": dict(
        version=2, slug="pattern-formation-threshold",
        title="Exact Pattern-Formation Threshold in the Continuum",
        local_source="papers/e61-pattern-formation-threshold/main.tex", **_M,
        pdf_sha256="fe5efb018c2e9c4030cf2c8521e12c0dadea3134f7034d8a15ba60765b81348d",
        src_sha256="7637e41644b49801380c6a44888f402284896db39a1f3bb22913941ae8de28ee",
        source_match="identical"),
    "2612.13260": dict(
        version=2, slug="band-pass-lyapunov-functional",
        title="The Band-Pass Lyapunov Functional Generates the Band-Pass Amplitude Equation: "
              "A Complete Variational and Energy-Dissipation Proof",
        local_source="papers/band-pass-amplitude-negative-gradient-flow/E14_full_proof.tex", **_M,
        pdf_sha256="5d7834fc76284003ab1dcd09ffb4bfd0663e5f771166e0eb915867ca60c93c62",
        src_sha256=None,
        source_match="published PDF text identical to the local PDF except the title line "
                     "(aiXiv v2 title still carries the E14/E13 labels)"),
    "2612.13263": dict(
        version=4, slug="sharp-fourier-projections",
        title="A Lean 4 Formalization of Sharp Fourier Projections on the Flat Torus",
        local_source="papers/e59-dominant-annulus-projection/main.tex", **_M,
        pdf_sha256="2f3a8d54041b6aa1759cce5f385ab53ea495d9e3046e250a7b79378f9013918a",
        src_sha256="aaa4a85ed43fb5948b631f9485c1c4310ac400545dfd8680003aecd6c7bf6c6d",
        source_match="identical"),
    "2612.13264": dict(
        version=1, slug="fourier-subspace-noninvariance",
        title="Non-invariance of finite Fourier coordinate subspaces under cubic–quintic "
              "Schrödinger evolution",
        local_source="papers/finite-fourier-coordinate-subspace-noninvariance/main.tex", **_M,
        pdf_sha256="8b88e07ec5f2d83128c394cd80d990433e943835f265f5ae07144e05924d83e0",
        src_sha256="f75556bba5d1b90cc4ac8cea6b275380306d3bbb77501e468c3e51c8ade1d4d8",
        source_match="identical apart from two added PDF-metadata lines (\\hypersetup)"),
    "2612.13265": dict(
        version=3, slug="regularized-curvature-linf",
        title="High-Regularity L∞ Bound for the Corrected Regularized Curvature Operator",
        local_source="papers/high-regularity-bounded-curvature-e69/main.tex", **_M,
        pdf_sha256="769dcd1022bf9bc7175a06471b3b670d3b289d5d053053249962e39add3edb16",
        src_sha256=None,
        source_match="published PDF text identical to the local canonical PDF"),
    "2612.13857": dict(
        version=1, slug="isolated-fourier-shell",
        title="An Isolated Fourier Shell Cannot Support a Nonzero L² Bound State",
        local_source="papers/isolated-fourier-shell-no-l2-bound-state/main.tex", **_M,
        pdf_sha256="80a20b5dce09a16ff7b4ff3d0c7d4277faf659b1bda79a282eb026a24fa20d32",
        src_sha256="41893545b21b834a7abf7922fee714a86b63ea168bb23939b39736c707dc3fe3",
        source_match="identical"),
    "2612.13862": dict(
        version=1, slug="positive-wavenumber-minimum",
        title="An Exact Positive-Wavenumber Minimum in a Higher-Derivative Dispersion Relation",
        local_source="papers/exact-positive-wavenumber-minimum/main.tex", **_M,
        pdf_sha256="399d82593568dfcb3106367d2f77b2b7d3e063cddb6da5374e5c379251fb6076",
        src_sha256="91b3bb02f3b2bcd77fb9349ec1fb1c0942ca64ec4fb3e98caa8cac4eb4fcf9b9",
        source_match="identical"),
    "2612.13864": dict(
        version=2, slug="closed-plane-wave-jet-locus",
        title="Polynomial Characterization of the Closed Complex Plane-Wave Jet Locus",
        local_source="papers/closed-plane-wave-jet-locus/main.tex", **_M,
        pdf_sha256="85703ac216792342b7ea65bea51feff8dbd3e880ea13dba7d65bcfa64a78afb6",
        src_sha256="c66c6f49aff9fd817b269c4d749f3dfba74080b77d84d1ed75e245017308db41",
        source_match="identical"),
    "2701.00003": dict(
        version=1, slug="positive-curvature-nonattainment",
        title="Whole-Space Nonattainment and Strict Spreading for a Positive Curvature Functional",
        local_source="papers/positive-curvature-whole-space-nonattainment/main.tex", **_M,
        pdf_sha256="7948656e771b9bb22302742ad7b8dd9edc7503dd84106bb7fdade6da5f102d87",
        src_sha256="448211dd8bd95a0bba9304fee8b766481a705e0dddd024263236b78eaf79115a",
        source_match="identical"),
    "2701.00009": dict(
        version=1, slug="curvature-closure-nonuniqueness",
        title="Nonuniqueness of the Regularized Nonlinear Curvature Closure: Two Exact "
              "Counterexamples and Their Scope",
        local_source="papers/m6b-nonlinear-curvature-nonuniqueness/main.tex", **_M,
        pdf_sha256="f899d1b24bb3b8dd33371cca4f4e82e23dba71bb20dfa0cbce4879bc3820c8e5",
        src_sha256="8025226a4e445ce9f0c76cde4247f337070c0c376a832b606259e860564810eb",
        source_match="identical"),
    "2701.00012": dict(
        version=2, slug="readout-degree-coherent-sat",
        title="Exact Readout Degree for Coherent Clause-Superposition Devices on Tseitin "
              "Chain Formulas",
        local_source="pvnp/papers/readout-degree-coherent-sat-devices/main.tex", **_P,
        pdf_sha256="79ccdff2a3c70a6bc2a2ca870fa4161f43803170348b4bde549e03869c199ba6",
        src_sha256=None,
        source_match="published PDF text identical to the local main.pdf"),
    "2701.00016": dict(
        version=2, slug="single-tape-sat-quadratic",
        title="A Quadratic First-Answer Time Lower Bound for Dense CNF Satisfiability on "
              "Single-Tape Turing Machines",
        local_source="pvnp/papers/single-tape-sat-quadratic-lower-bound/main.tex", **_P,
        pdf_sha256="bae9e03be2ccf84fecfb73996c0936df62057e9d5a2baf57066de71912e3cc87",
        src_sha256=None,
        source_match="published PDF text identical to the local main.pdf"),
    "2701.00090": dict(
        version=1, slug="representation-invariance",
        title="Representation Invariance, Resource Transfer and Confinement: Equivalence "
              "Theorems and Unconditional Obstructions for Physical Lower-Bound Programmes",
        local_source="pvnp/papers/representation-invariant-obstructions/main.tex", **_P,
        pdf_sha256="57df7a7ac0e1f66dc4db24d072a02d86feaa0bcb8e8a2b3bbae2a457252a6edc",
        src_sha256="0ccf0c81b4797c7600551d0bfc87dc4e3664836c27ebda4b3e72fb64af694c77",
        source_match="identical (after CRLF normalisation)"),
}


def paper_dir_name(aixiv_id):
    return f"{aixiv_id}-{PAPERS[aixiv_id]['slug']}"
