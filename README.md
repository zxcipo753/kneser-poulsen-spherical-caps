# The Kneser–Poulsen inequalities for d+4 spherical caps

Peiwei Wu and Qian Peng.

**Cite this paper**

Wu, P., & Peng, Q. (2026). *The Kneser–Poulsen inequalities for d+4 spherical caps* (Version 2.0.0) [Preprint]. Zenodo. [https://doi.org/10.5281/zenodo.24789091](https://doi.org/10.5281/zenodo.24789091)

[First archived version](https://doi.org/10.5281/zenodo.24765497)

[Manuscript](paper.pdf) · [TeX source](paper.tex) · [Lean endpoint theorem](formal/SphericalKP.lean)

**Claim.** Every pairwise expansion of 1≤N≤d+4 labeled centers on the unit d-sphere, d≥1, weakly increases the surface measure of the closed union and weakly decreases the surface measure of the closed common intersection. The individually fixed nonnegative radii may differ.

The archive includes the English manuscript and TeX source, the complete local Lean source, the necessary sources from the authors' Euclidean proof, their license, the replay script and the checked transcript. The proof entry point is `formal/SphericalKP.lean`, theorem `CurvedKP.Endpoint.spherical_kneser_poulsen`. The two conclusions refer to the canonical surface measure in the original dimension.

**Replay.** Install Lean 4.19.0. Use a mathlib checkout at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`, with its dependencies and compiled cache available. From the extracted `formal` directory run:

```sh
MATHLIB_DIR=/absolute/path/to/mathlib4 LAKE_BIN=/absolute/path/to/lake python3 -B replay.py --fresh
```

The last line reports 47 public local theorems and 48 local and sourced dependency modules. Each public local theorem is checked against the allowed transitive axioms propext, Classical.choice and Quot.sound. The Euclidean dependency files come from revision `da74e60431bcda8bcd0c65020b6df4cb909fd25f` of the authors' [publication repository](https://github.com/PEIWEIWU-AYS/kneser-poulsen-d-plus-four-balls). Mathlib and Lean retain their own licenses. The numerical tests were not used as proof steps.
