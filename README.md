# Hausdorff dimensions of the complex Riemann curve and its graphs

Contact email: <yuzhakovtimofei@gmail.com>

**Timofei Iuzhakov** · Preprint v1.1.0 · 12 December 2026

[Zenodo preprint (DOI 10.5281/zenodo.25130248)](https://doi.org/10.5281/zenodo.25130248) · [Read the paper](iuzhakov-riemann-curve-dimension.pdf) · [Download PDF](https://zenodo.org/records/25130248/files/iuzhakov-riemann-curve-dimension.pdf?download=1) · [LaTeX source](iuzhakov-riemann-curve-dimension.tex) · [BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff)

## The complex Riemann curve

The complex Riemann curve is defined for $t\in\mathbb{R}$ by the uniformly convergent series

$$
R(t)=\sum_{n=1}^{\infty}\frac{\exp(2\pi \mathrm{i}\,n^2t)}{n^2}.
$$

Its imaginary part gives Riemann’s classical sine series after a change of time.

On every interval of positive length, the **planar image** and the **space graph** both have Hausdorff dimension $4/3$. The graph of every nonzero real linear projection has Hausdorff dimension $5/4$.

## Main results

### Theorem A · Time sets of positive length

Let $E\subset\mathbb{R}$ be a bounded Borel set of positive Lebesgue measure. Put $f=R+g$, where $g\colon\mathbb{R}\to\mathbb{C}$ is any Lipschitz function. Let $v\colon\mathbb{C}\to\mathbb{R}$ be a nonzero real linear functional.

The planar image $f(E)$ records the points visited by the curve. The space graph $\operatorname{Gr}_E f$ records each time $t\in E$ together with the point $f(t)$. Their Hausdorff dimensions satisfy

$$
\dim_{\mathrm H} f(E)=\dim_{\mathrm H}\operatorname{Gr}_E f=\frac{4}{3}.
$$

For every such projection $v$, the graph of the scalar function $v\circ f$ has smaller Hausdorff dimension.

$$
\dim_{\mathrm H}\operatorname{Gr}_E(v\circ f)=\frac{5}{4}.
$$

In all three cases the packing, lower box and upper box dimensions agree with the Hausdorff dimension. Each map sends normalized Lebesgue measure on $E$ to an exact-dimensional measure of the indicated dimension. The Hausdorff measure of each set at its critical dimension is zero.

### Theorem B · A compact exceptional set

There is a compact set of times $E\subset[0,1]$ with $\dim_{\mathrm H}E=1/3$ on which the space graph and the graph of the imaginary part have the same dimension as the time set.

$$
\dim_{\mathrm H}\operatorname{Gr}_E R=\dim_{\mathrm H}\operatorname{Gr}_E(\operatorname{Im}R)=\frac{1}{3}.
$$

For the planar image, the theorem gives an upper bound

$$
\dim_{\mathrm H} R(E)\leq\frac{1}{3}.
$$

For this same set, all three formulas in [Conjecture 6.2(i) of Lai, Lau and Zhang](https://arxiv.org/html/2603.05986v2#S6) predict $4/9$ when $a=b=2$. Since $1/3 < 4/9$, this single compact set contradicts all three predictions.

## How the proof works

1. **Rescale using continued fractions.** A cylinder with denominator $q$ has length comparable to $q^{-2}$. Jacobi’s transformation laws give an exact rescaling of the curve by $q^{-3/2}$. The ratio of the two exponents suggests dimension $4/3$. To prove the lower bound one must still control overlaps.
2. **Measure the information in one digit.** A rotation by $\pi/4$ rules out rank one for the conditional covariance in the plane. An estimate for Gaussian observations then shows that, given the past and the finite state, the planar value determines the next digit almost surely. A scalar projection reveals three quarters of its conditional entropy.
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
