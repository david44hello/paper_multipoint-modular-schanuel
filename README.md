# The Multi-Point Modular Schanuel Conjecture and Bertrand's (1997) Conjectures Are True

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/SLZII.MXMYQ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25560388  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25146514  
**Hexagon:** https://hexagonmath.org/2612.01609  

## Overview

We prove the full multi-point complex Modular Schanuel Conjecture, with and without derivatives, and both of Daniel Bertrand's (1997) algebraic-nome conjectures featured in Michel Waldschmidt's *Open Diophantine Problems* (*Moscow Mathematical Journal* 4 (2004), Conjectures 3.24 and 3.25). Building on three December 2026 preprints on period monodromy, Mumford–Tate groups, and exponential Schanuel, we establish the general joint multi-point modular–exponential Schanuel inequality across arbitrary collections of complex-multiplication (CM) fields, non-CM modular orbits, and complex exponentials, together with its extension to Weierstrass elliptic points and zeta values on multiple varying elliptic curves.

Key consequences include:

1. **Multi-Point Modular Schanuel Conjecture (MSC & MSCD):** full transcendence-degree bounds across arbitrary finite collections of elliptic curves (Theorem 1.2).
2. **Bertrand's (1997) Conjectures & Multi-Point Modular Lindemann–Weierstrass:** full settlement of Waldschmidt's Conjectures 3.24 and 3.25, including exact primitive modular polynomial level classification (Theorem 1.3).
3. **Simultaneous Five-Constant Independence:** algebraic independence of `π`, `e^π`, `e^(π√3)`, `Γ(1/4)`, and `Γ(1/3)` over the algebraic numbers (Corollary 1.4).
4. **Zeros of Ramanujan's Eisenstein Series E₂:** full simultaneous algebraic independence across arbitrary finite collections of zeros pairwise distinct modulo integers (Theorem 1.5, Corollary 1.6).

## Repository Contents

- `paper/multipoint_modular_schanuel_v3.pdf` — Compiled manuscript, version `v3` (37 pages, 3 figures, 1 table).
- `src/multipoint_modular_schanuel_v3.tex` — Clean standalone LaTeX source (builds identically with 2-pass `pdflatex`).
- `lean/`, `comparator/` — Lean 4 formalization and `lake comparator` challenge harness (pinned at tag [`v2`](https://github.com/david44hello/paper_multipoint-modular-schanuel/tree/v2/lean), Apache License 2.0).
- Earlier releases: tags [`v2`](https://github.com/david44hello/paper_multipoint-modular-schanuel/tree/v2).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_multipoint-modular-schanuel/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 9 of 22 checked statements are proved unconditionally (the algebraic field-equivalence core of Lemma 2.1 assuming the homothety identities, Minkowski mod-4 torsion-freeness of Lemma 2.3, the Levi-splitting and translation-constraint core of Lemma 3.2 assuming a lifted dilation and scalar-closed kernel, spurious-branch cancellation of Lemma 3.6, the numerical tangent-rank tally and binomial inequality of Lemma 4.3 parts 2–3, the contact-vs-Hilbert contradiction of Theorem 4.6, and the abstract dimension-peeling recurrences of Theorems 5.7 and 1.7), and 13 (Lemma 6.1, Lemma 6.2 part 3, Theorems 1.1–1.3 and 1.5, Corollaries 1.4 and 1.6, and Remark 6.4) are proved from a classical modular-forms interface encoding Ramanujan's differential equations, modular polynomials, CM values of j, and Chowla–Selberg formulas, OpenAI's exponential Schanuel theorem (OpenAI, 2026, Schanuel) for Theorem 1.3 parts b–c, two unformalized own steps of this paper—Lemma 6.2 part 2 together with the q-expansion step of Theorem 1.5, and the full-rank transcendence-degree lower bound of Theorem 5.7—and compatible Legendre scaling data for Remark 6.4 part 1, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The unconditional statements of Theorems 1.1–1.3, 1.5, and 1.7, Corollaries 1.4 and 1.6, Lemmas 6.1 and 6.2, and Remark 6.4, together with the Hodge-theoretic, Mumford–Tate, 1-motive, and monodromy arguments of Sections 2–5 and 7 are not formalized as stated.

## Rights

The paper (`paper/`, `src/`) is copyright Dave Goel, all rights reserved. The Lean formalization (`lean/`, `comparator/`) is licensed under the Apache License 2.0; see `LICENSE`.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 09:56:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981302** (`2026-12-23 10:39:51 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
