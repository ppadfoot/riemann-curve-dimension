# Hausdorff dimensions of the complex Riemann curve and its graphs

Contact email: <yuzhakovtimofei@gmail.com>

**Timofei Iuzhakov** · Preprint v1.1.0 · 12 December 2026

[Zenodo preprint (DOI 10.5281/zenodo.25130248)](https://doi.org/10.5281/zenodo.25130248) · [Read the paper](iuzhakov-riemann-curve-dimension.pdf) · [Download PDF](https://zenodo.org/records/25130248/files/iuzhakov-riemann-curve-dimension.pdf?download=1) · [LaTeX source](iuzhakov-riemann-curve-dimension.tex) · [BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff)

## The complex Riemann curve

The planar curve and its graph in three dimensions both have **Hausdorff dimension 4/3** on every interval of positive length. The graph of any nonzero real linear projection has **dimension 5/4**.

The curve is defined by the uniformly convergent series

<p align="center">
  <i>R</i>(<i>t</i>) = ∑<sub><i>n</i> ≥ 1</sub> exp(2π<i>i</i> <i>n</i>²<i>t</i>) / <i>n</i>².
</p>

Its imaginary part gives Riemann’s classical sine series after a change of time.

## Main results

### Theorem A · Time sets of positive length

Let *E* be a bounded Borel set of positive Lebesgue measure. Write *f* = *R* + *g*, where *g* is any complex-valued Lipschitz function. Let *v* be any nonzero real linear functional on the plane.

| Set traced as *t* ranges over *E* | Hausdorff dimension |
| --- | :---: |
| Planar image · *f*(*t*) | **4/3** |
| Space graph · (*t*, *f*(*t*)) | **4/3** |
| Scalar graph · (*t*, *v*(*f*(*t*))) | **5/4** |

The packing, lower box and upper box dimensions agree with the values in the table. Each map sends normalized Lebesgue measure on *E* to an exact-dimensional measure of the indicated dimension. In every case the Hausdorff measure at that dimension is zero.

### Theorem B · A compact exceptional set

For one compact time set *E* of Hausdorff dimension **1/3**, both the space graph of *R* and the graph of its imaginary part have dimension **1/3**. The planar image has dimension **at most 1/3**.

For this same set, all three formulas in [Conjecture 6.2(i) of Lai, Lau and Zhang](https://arxiv.org/html/2603.05986v2#S6) predict **4/9** when *a* = *b* = 2. Thus the formulas fail in the stated generality for arbitrary Borel sets.

## How the proof works

1. **Rescale using continued fractions.** A cylinder with denominator *q* has length comparable to *q*<sup>−2</sup>. Jacobi’s transformation laws give an exact rescaling of the curve by *q*<sup>−3/2</sup>. The exponents suggest dimension 4/3. To prove the lower bound one must still control overlaps.
2. **Measure the information in one digit.** A 45° rotation excludes a one-dimensional range for the conditional covariance in the plane. An estimate for Gaussian observations then shows that, given the past and the finite state, the planar value determines the next digit almost surely. A scalar projection reveals three quarters of its conditional entropy.
3. **Count the cylinders that can meet a ball.** A probability distribution on digit strings for each ball transfers the entropy calculation to the original curve. For the scalar graph the horizontal coordinate also restricts the initial digits.

## Reading guide

Page numbers refer to the [17-page PDF](iuzhakov-riemann-curve-dimension.pdf). The links below open the corresponding passages in the LaTeX source for version 1.1.0.

| PDF pages | Section |
| :---: | --- |
| 1–2 | [Theorem A](https://github.com/ppadfoot/riemann-curve-dimension/blob/v1.1.0/iuzhakov-riemann-curve-dimension.tex#L79) and [Theorem B](https://github.com/ppadfoot/riemann-curve-dimension/blob/v1.1.0/iuzhakov-riemann-curve-dimension.tex#L100) |
| 3–4 | [§2 · Theta functions and continued fractions](https://github.com/ppadfoot/riemann-curve-dimension/blob/v1.1.0/iuzhakov-riemann-curve-dimension.tex#L142) |
| 5–9 | [§3 · Conditional covariance](https://github.com/ppadfoot/riemann-curve-dimension/blob/v1.1.0/iuzhakov-riemann-curve-dimension.tex#L293), [§4 · Gaussian observations](https://github.com/ppadfoot/riemann-curve-dimension/blob/v1.1.0/iuzhakov-riemann-curve-dimension.tex#L326) and [§5 · Digit entropy](https://github.com/ppadfoot/riemann-curve-dimension/blob/v1.1.0/iuzhakov-riemann-curve-dimension.tex#L405) |
| 10–12 | [§6 · Lower bounds for the original curve](https://github.com/ppadfoot/riemann-curve-dimension/blob/v1.1.0/iuzhakov-riemann-curve-dimension.tex#L448) |
| 12–13 | [§7 · Box dimensions and natural measures](https://github.com/ppadfoot/riemann-curve-dimension/blob/v1.1.0/iuzhakov-riemann-curve-dimension.tex#L534) and [§8 · Critical Hausdorff measures](https://github.com/ppadfoot/riemann-curve-dimension/blob/v1.1.0/iuzhakov-riemann-curve-dimension.tex#L561) |
| 13–14 | [§9 · The compact exceptional set](https://github.com/ppadfoot/riemann-curve-dimension/blob/v1.1.0/iuzhakov-riemann-curve-dimension.tex#L589) |
| 15–16 | [Appendix A · Finite differences](https://github.com/ppadfoot/riemann-curve-dimension/blob/v1.1.0/iuzhakov-riemann-curve-dimension.tex#L635) and [Appendix B · Direct counting](https://github.com/ppadfoot/riemann-curve-dimension/blob/v1.1.0/iuzhakov-riemann-curve-dimension.tex#L684) |

## Companion papers

- [Hausdorff dimension of Weierstrass cosine graphs for real bases](https://github.com/ppadfoot/weierstrass-real-bases) · [Zenodo](https://doi.org/10.5281/zenodo.24395193)
- [Hausdorff dimension of Takagi graphs for real bases](https://github.com/ppadfoot/takagi-real-bases) · [Zenodo](https://doi.org/10.5281/zenodo.24990650)
- [Hausdorff dimensions of complex Weierstrass curves and their graphs for real bases](https://github.com/ppadfoot/complex-weierstrass-real-bases)

## Reproducing the PDF and checking identities

The manuscript is a single LaTeX source with an embedded bibliography. With a standard TeX Live installation, run the following command from the repository root.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error \
  iuzhakov-riemann-curve-dimension.tex
```

The two optional Python 3 scripts use SymPy, NumPy and SciPy.

```sh
python3 -m pip install sympy numpy scipy
python3 checks/verify_identities.py
python3 checks/check_theta.py
```

- [verify_identities.py](checks/verify_identities.py) checks symbolic identities, the finite state permutations, the rotation, the parity labels and the dimension exponents.
- [check_theta.py](checks/check_theta.py) compares both sides of equation (2.3) at 72 choices of parameters for each of two Fourier truncations.

The proofs are analytical. These checks cover selected calculations only. This preprint has no accompanying Lean formalization.

## Acknowledgement of assistance

The author used OpenAI's GPT models extensively to develop the arguments, derive and check formulas, and prepare the manuscript.

## How to cite this preprint

Iuzhakov, Timofei (2026). *Hausdorff dimensions of the complex Riemann curve and its graphs* (preprint, version 1.1.0). Zenodo. [DOI 10.5281/zenodo.25130248](https://doi.org/10.5281/zenodo.25130248)

[View BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff) · [GitHub release v1.1.0](https://github.com/ppadfoot/riemann-curve-dimension/releases/tag/v1.1.0)

```bibtex
@unpublished{iuzhakov2026riemanncurve,
  author   = {Iuzhakov, Timofei},
  title    = {Hausdorff dimensions of the complex {Riemann} curve and its graphs},
  year     = {2026},
  month    = dec,
  date     = {2026-12-12},
  note     = {Zenodo preprint, version 1.1.0},
  doi      = {10.5281/zenodo.25130248},
  url      = {https://doi.org/10.5281/zenodo.25130248},
  keywords = {Riemann's non-differentiable function, Hausdorff dimension,
              Jacobi theta functions, continued fractions, conditional entropy}
}
```
