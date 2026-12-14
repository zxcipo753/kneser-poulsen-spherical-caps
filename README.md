# The Kneser–Poulsen inequalities for $d+5$ spherical caps

**Authors:** Peiwei Wu and Qian Peng (`qianpeng@student.unimelb.edu.au`)

**Cite this preprint:**
Wu, P., & Peng, Q. (2026). *The Kneser–Poulsen inequalities for d+5 spherical caps* (Version 3.1.0) [Preprint]. Zenodo. [https://doi.org/10.5281/zenodo.25175086](https://doi.org/10.5281/zenodo.25175086) (Concept DOI: [https://doi.org/10.5281/zenodo.24765496](https://doi.org/10.5281/zenodo.24765496)).

[Manuscript (`main.pdf`)](main.pdf) · [TeX source (`main.tex`)](main.tex) · [Exact rational verification script (`verify.py`)](verify.py)

## Summary

For every dimension $d \ge 1$ and every finite pairwise expansion $p_i, q_i \in \mathbb{S}^d$ ($1 \le i \le N$, Gram matrices $A_{ij} \ge B_{ij}$ for all $i, j$) satisfying **either** $N \le d + 5$ **or** $\operatorname{rank}(A + B) \le d + 4$, the surface measure of the closed intersection of spherical caps weakly decreases and the surface measure of the closed union weakly increases for arbitrary individually fixed nonnegative radii $r_i \ge 0$, and more generally for arbitrary real inner-product cut thresholds $c_i \in \mathbb{R}$ on both sides of a hemisphere, including all coincident, antipodal, singular, and non-strict degeneracies without perturbation.

### Principal Results

1. **Spherical cap comparison (Theorem 1.1):** Both Kneser–Poulsen inequalities hold on $\mathbb{S}^d$ ($d \ge 1$) for arbitrary real cut thresholds whenever $N \le d + 5$ or $\operatorname{rank}(A + B) \le d + 4$. In particular, there is no cardinality restriction on $\mathbb{S}^1$ or $\mathbb{S}^2$. An explicit generator-admissibility obstruction explains why the spherical characteristic generator on $\mathbb{S}^d$ is not admissible in ambient dimension $N > d + 1$, separating this singular spherical problem from full-dimensional elliptical orthant-ordering theorems.
2. **Flat-limit recovery of Euclidean $d+5$ (Corollary 1.2):** Shrinking configurations into a neighborhood of a pole recovers the Euclidean Kneser–Poulsen inequalities for $N \le d + 5$ balls in $\mathbb{R}^d$ with arbitrary radii.
3. **Rank-split proof architecture (Sections 2–5):**
   - Simultaneous reduction of the linear Gram pencil $G(t) = (1-t)A + tB$ on $\operatorname{im}(A+B) \cong \mathbb{R}^r$ and shell variation in $d + 5$ dimensions (Lemmas 2.1–2.2).
   - Generalized multi-denominator moving-endpoint square-root convexity closing arbitrary finite $N$ with $\operatorname{rank}(A+B) \le d + 4$ (Lemma 3.1, Proposition 3.2), together with its direct translated-weight deduction from the planar lemma.
   - Planar fourth-root convexity with monotone-convergence slice treatment closing full rank $r = N = d + 5$ for $d \ge 3$ (Lemma 4.1, Proposition 5.1).
4. **Independent $\mathbb{S}^2$ divided-difference proof (Section 6, Proposition 6.1):** Self-contained exposition of the polynomial divided-difference identity for independent uniform points on $\mathbb{S}^2$, giving an independent proof of both inequalities for all finite families on $\mathbb{S}^2$.
5. **Exact sharpness at $N = d + 6$ (Section 7, Proposition 7.1):** For every $d \ge 3$ and $N \ge d + 6$, an explicit rational expansion of rank $d + 5$ exhibits a strictly nonconvex individual pair integral (and for $d \ge 4$, expansions attain rank $N = d + 6$), showing that the guarantees $N \le d + 5$ and $\operatorname{rank}(A+B) \le d + 4$ are sharp for individual-pair convexity.

Earlier archived editions remain accessible at Zenodo ([v3.0.0](https://doi.org/10.5281/zenodo.25174444), [v2.0.0](https://doi.org/10.5281/zenodo.24789091), [v1.0.0](https://doi.org/10.5281/zenodo.24765497)) and in the repository history.

## Reproduction

Compile the manuscript with Tectonic:

```sh
tectonic main.tex
```

Run the standalone exact rational verification script (Python 3 standard library only, exact integer and `Fraction` arithmetic, end-to-end exact simplex vertex certification across all `99` vertices in dimensions $3 \le d \le 11$, `197` exact equality checks, `257` positive predicate runs, and `155` semantic negative controls, active under `-O`):

```sh
python3 -W error -I -B verify.py
python3 -O -W error -I -B verify.py
```

## License

The manuscript (`main.tex`, `main.pdf`) is licensed under CC BY 4.0 and `verify.py` is licensed under the MIT License. See `LICENSE`.
