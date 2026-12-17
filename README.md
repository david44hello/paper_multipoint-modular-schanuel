# The Multi-Point Modular Schanuel Conjecture and Bertrand's (1997) Conjectures Are True

**Author:** Dave Goel (`0009-0008-7568-1943`)  
**Version:** v2 (December 17, 2026; first version December 12, 2026)  
**Pages:** 37 pages, 3 figures, 1 table  
**MSC 2020:** Primary 11J85; Secondary 11J91, 11F03, 14K05, 03C64  
**Zenodo DOI (latest version):** [10.5281/zenodo.25146514](https://doi.org/10.5281/zenodo.25146514)  
**Hexagon Math:** [hexagonmath.org/2612.01609](https://hexagonmath.org/2612.01609)

## Overview

We prove the full multi-point complex Modular Schanuel Conjecture, with and without derivatives, and both of Daniel Bertrand's (1997) algebraic-nome conjectures featured in Michel Waldschmidt's *Open Diophantine Problems* (*Moscow Mathematical Journal* 4 (2004), Conjectures 3.24 and 3.25). Building on three December 2026 preprints on period monodromy, Mumford–Tate groups, and exponential Schanuel, we establish the general joint multi-point modular–exponential Schanuel inequality across arbitrary collections of complex-multiplication (CM) fields, non-CM modular orbits, and complex exponentials, together with its extension to Weierstrass elliptic points and zeta values on multiple varying elliptic curves.

Key consequences include:

1. **Multi-Point Modular Schanuel Conjecture (MSC & MSCD):** full transcendence-degree bounds across arbitrary finite collections of elliptic curves (Theorem 1.2).
2. **Bertrand's (1997) Conjectures & Multi-Point Modular Lindemann–Weierstrass:** full settlement of Waldschmidt's Conjectures 3.24 and 3.25, including exact primitive modular polynomial level classification (Theorem 1.3).
3. **Simultaneous Five-Constant Independence:** algebraic independence of `π`, `e^π`, `e^(π√3)`, `Γ(1/4)`, and `Γ(1/3)` over the algebraic numbers (Corollary 1.4).
4. **Zeros of Ramanujan's Eisenstein Series E₂:** full simultaneous algebraic independence across arbitrary finite collections of zeros pairwise distinct modulo integers (Theorem 1.5, Corollary 1.6).

Elementary steps of the proofs are verified in Lean.

## Lean 4 formalization

The folder [`lean/`](lean/) contains a Lean 4 formalization of elementary steps of the paper's proofs (zero custom axioms; checked with `lake comparator` using `nanoda 0.4.32`). It proves 22 statements: nine without external inputs, mostly in the form of their algebraic or numerical core, and thirteen, including Theorems 1.1–1.3 and 1.5, deduced in Lean from explicitly stated hypotheses. The Hodge-theoretic, Mumford–Tate, 1-motive, and monodromy arguments of Sections 2–5 and 7 remain outside the formalization. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact scope and how to verify.

## Repository Contents

- `paper/paper_109-A_A_v2_c2f50ff1.pdf` — Compiled manuscript, version v2 (37 pages).
- `src/paper_109-A_A_v2_c2f50ff1.tex` — Clean standalone LaTeX source (builds identically with 2-pass `pdflatex`).
- `lean/` — Lean 4 formalization (Apache License 2.0).
- `comparator/` — Statement file and configuration for `lake comparator`.
- Earlier version: tag [`v1.02`](https://github.com/david44hello/paper_multipoint-modular-schanuel/tree/v1.02).

## Rights

The paper (`paper/`, `src/`) is copyright Dave Goel, all rights reserved. The Lean formalization (`lean/`, `comparator/`) is licensed under the Apache License 2.0; see `LICENSE`.
