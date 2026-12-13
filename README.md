# Hausdorff dimensions of the complex Riemann curve and its graphs

Contact email: <yuzhakovtimofei@gmail.com>

**Timofei Iuzhakov** · Preprint v1.1.0 · 12 December 2026

[Article and abstract](https://ppadfoot.github.io/riemann-curve-dimension/) · [Zenodo preprint (DOI 10.5281/zenodo.25130248)](https://doi.org/10.5281/zenodo.25130248) · [Read the paper](iuzhakov-riemann-curve-dimension.pdf) · [Download PDF](https://zenodo.org/records/25130248/files/iuzhakov-riemann-curve-dimension.pdf?download=1) · [LaTeX source](iuzhakov-riemann-curve-dimension.tex) · [BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff) · [Author website](https://ppadfoot.github.io/) · [All four papers on fractal geometry](https://ppadfoot.github.io/weierstrass-real-bases/papers/)

The [web edition](https://ppadfoot.github.io/riemann-curve-dimension/iuzhakov-riemann-curve-dimension-web.pdf) makes the DOI of each companion paper visible in the bibliography. [Web edition source](iuzhakov-riemann-curve-dimension-web.tex). The original PDF and LaTeX source of the Zenodo release are unchanged.

## The complex Riemann curve

### What is the Hausdorff dimension of Riemann’s non-differentiable function?

The planar image of the complex series has dimension $4/3$. The graph of the classical real sine series has dimension $5/4$. The formulas concern different sets. The time coordinate distinguishes the space graph from the planar image, and a real projection keeps only one of the two spatial coordinates.

The complex Riemann curve is defined by the uniformly convergent series

$$
R(t)=\sum_{n=1}^{\infty} n^{-2}\exp(2\pi i n^2 t),
\qquad t\in\mathbb{R}.
$$

Write $S(t)$ for the imaginary part of $R(t)$. After a change of time, $S$ is Riemann’s classical sine series.

For a set of times $E$, the **planar image** $R(E)$ consists of the points visited by the curve. The **space graph** also records the time of each visit. We write $G_E(f)$ for the graph of $f$ over $E$ and $\dim_H$ for Hausdorff dimension.

On every interval of positive length, the Hausdorff dimension is $4/3$ for both the planar image and the space graph. The graph of any nonzero real linear projection has dimension $5/4$.

## Theorem A. Dimensions on sets of positive length

Let $E\subset\mathbb{R}$ be a bounded Borel set of positive Lebesgue measure. Put $f=R+g$, where $g$ is any complex-valued Lipschitz function on the real line. For every nonzero real linear functional $v$ on the complex plane,

$$
\dim_H f(E)=\dim_H G_E(f)=4/3,
\qquad \dim_H G_E(v\circ f)=5/4.
$$

In each case the packing and both box dimensions agree with the Hausdorff dimension. Each map sends normalized Lebesgue measure on $E$ to an exact-dimensional measure of the indicated dimension. Each set has zero Hausdorff measure at its critical dimension. [Theorem A, p. 1](iuzhakov-riemann-curve-dimension.pdf#page=1)

### How does this relate to earlier bounds?

[Eceizabarrena](https://doi.org/10.1090/tran/8489) proved the upper bound $4/3$ for the complex trajectory arising in vortex filament dynamics. Theorem A gives the matching lower bound and handles the linear term in that trajectory. For the real and imaginary parts, earlier work of Chamizo and Córdoba and of Chamizo and Ubis established the box dimension $5/4$. Here the Hausdorff lower bound holds for every nonzero real projection. [Earlier work, §1](iuzhakov-riemann-curve-dimension.pdf#page=2)

## Theorem B. A compact exceptional set

There is a compact set of times $E\subset[0,1]$ for which

$$
\dim_H E=\dim_H G_E(R)=\dim_H G_E(S)=1/3,
\qquad \dim_H R(E)\leq 1/3.
$$

For this same set, all three formulas in [Conjecture 6.2(i) of Lai, Lau and Zhang](https://arxiv.org/html/2603.05986v2#S6) predict $4/9$ when $a=b=2$. Since $1/3 < 4/9$, this single compact set contradicts all three predictions. [Theorem B, p. 2](iuzhakov-riemann-curve-dimension.pdf#page=2)

In the notation of Lai, Lau and Zhang, $R=R_{2,2}$ and $S=\widetilde R_{2,2}$. Part (iii) requires equal box and Hausdorff dimensions of the time set. The example has upper box dimension one, so this extra condition fails.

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

- [Hausdorff dimension of Weierstrass cosine graphs for real bases](https://ppadfoot.github.io/weierstrass-real-bases/) · [GitHub](https://github.com/ppadfoot/weierstrass-real-bases) · [DOI 10.5281/zenodo.24395193](https://doi.org/10.5281/zenodo.24395193)
- [Hausdorff dimension of Takagi graphs for real bases](https://ppadfoot.github.io/takagi-real-bases/) · [GitHub](https://github.com/ppadfoot/takagi-real-bases) · [DOI 10.5281/zenodo.24990650](https://doi.org/10.5281/zenodo.24990650)
- [Hausdorff dimensions of complex Weierstrass curves and their graphs for real bases](https://ppadfoot.github.io/complex-weierstrass-real-bases/) · [GitHub](https://github.com/ppadfoot/complex-weierstrass-real-bases) · [DOI 10.5281/zenodo.25134079](https://doi.org/10.5281/zenodo.25134079)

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

The proofs are analytical. These checks cover selected calculations only.

## Lean formalization

The folder [formalization](formalization) holds a complete Lean 4 formalization of Theorems A and B (Lean v4.33.1, Mathlib `0df444a`). Run `./verify.sh` there to check it.

- **Theorem A is fully proved** (`RiemannCurve.theoremA : TheoremA`), without `sorry` or extra axioms:
  - the upper bounds of §7: Hölder and Parseval estimates, chaining, shift averaging, the partition and the power covers;
  - the vanishing of the critical Hausdorff measures of §8 (`criticalInput`);
  - the lower small-ball bounds of §§3–6 (`lowerInput`): the natural extension and its ergodicity, Birkhoff's ergodic theorem, the rank dichotomy, de Bruijn's identity, the noise estimate (Proposition 4.1), the entropy theorem (Theorem 5.1), continuous codings (Lemma 6.1) and the transfer to the curve.
- **Theorem B is fully proved** (`RiemannCurve.theoremB : TheoremB`), together with the theta machinery of §2 it rests on (inversion laws, weighted primitives, Lemma 2.1, the cylinder identity, the cusp estimate (8.1)) and Lemma 9.1.
- Every one of the 2972 declarations depends only on `propext`, `Classical.choice` and `Quot.sound`.

Details are in [formalization/README.md](formalization/README.md) and [formalization/verification.log](formalization/verification.log).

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
