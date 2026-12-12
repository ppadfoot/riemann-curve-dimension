# Hausdorff dimensions of the complex Riemann curve and its graphs

Contact email: <yuzhakovtimofei@gmail.com>

**Timofei Iuzhakov** · Preprint v1.0.0 · 12 December 2026

[Read the paper (PDF)](iuzhakov-riemann-curve-dimension.pdf) · [LaTeX source](iuzhakov-riemann-curve-dimension.tex) · [BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff)

## The complex Riemann curve

Consider the complex series

$$
R(t)=\sum_{n=1}^{\infty}\frac{\exp(2\pi i n^2t)}{n^2}.
$$

Its imaginary part is Riemann's classical non-differentiable function after rescaling time. The paper studies three sets. The planar curve records only the value of the series. The space graph also records time. A scalar graph keeps time and one real linear projection of the value.

## Main results

### Theorem A · Time sets of positive length

Let $E$ be any bounded Borel set of positive Lebesgue measure. Let $f=R+g$ for a Lipschitz function $g$ from the real line to the complex plane. Let $v$ be any nonzero real linear functional on the plane.

| Set | Hausdorff dimension | Example with $g=0$ |
| --- | :---: | --- |
| Planar image $f(E)$ | **4/3** | The trace of the complex Riemann curve |
| Space graph of $f$ over $E$ | **4/3** | Time together with the real and imaginary parts |
| Graph of $v\circ f$ over $E$ | **5/4** | The graph of the classical sine series |

The packing and both box dimensions have the same values. In each row, the pushforward of normalized length on $E$ is exact dimensional, and the Hausdorff measure of the set at the indicated dimension is zero.

[Statement, p. 1](iuzhakov-riemann-curve-dimension.pdf#page=1) · [Lower bounds, §6](iuzhakov-riemann-curve-dimension.pdf#page=9) · [Box dimensions and measures, §§7–8](iuzhakov-riemann-curve-dimension.pdf#page=11)

### Theorem B · A compact exceptional set

For arbitrary Borel time sets, the Hausdorff dimension of the time set alone can give the wrong prediction. The paper constructs a compact set $E$ of dimension $1/3$. The space graph and the graph of the sine series over $E$ both have dimension $1/3$, and the planar image has dimension at most $1/3$.

All three formulas in [Conjecture 6.2(i) of Lai, Lau and Zhang](https://arxiv.org/html/2603.05986v2#S6) predict $4/9$ for this set when $a=b=2$. The example disproves those three predictions simultaneously.

[Statement, p. 2](iuzhakov-riemann-curve-dimension.pdf#page=2) · [Construction and proof, §9](iuzhakov-riemann-curve-dimension.pdf#page=13)

## How the proof works

1. **Rescale at continued fractions.** A cylinder with denominator $q$ has length comparable to $q^{-2}$. Jacobi's transformation laws give an exact formula for the curve on the cylinder with scale factor $q^{-3/2}$. The ratio of exponents suggests $4/3$. Overlaps are the obstacle to a matching lower bound. [§2](iuzhakov-riemann-curve-dimension.pdf#page=3)
2. **Measure how much a value tells us about a digit.** A rotation by 45 degrees rules out a one-dimensional range for the conditional covariance in the plane. An estimate for Gaussian observations then shows that the planar value retains the entire conditional entropy of the next digit. A scalar projection retains three quarters. [§§3–5](iuzhakov-riemann-curve-dimension.pdf#page=4)
3. **Count the cylinders that can meet a ball.** A probability distribution on digit strings for each ball transfers the entropy calculation to the original curve. For the scalar graph the horizontal coordinate restricts the initial digits as well. [§6](iuzhakov-riemann-curve-dimension.pdf#page=9)

The appendices give a [finite-difference proof of the noise estimate](iuzhakov-riemann-curve-dimension.pdf#page=13) and a [second counting argument for the planar image](iuzhakov-riemann-curve-dimension.pdf#page=14).

## Companion papers

- [Hausdorff dimension of Weierstrass cosine graphs for real bases](https://github.com/ppadfoot/weierstrass-real-bases) · [Zenodo](https://doi.org/10.5281/zenodo.24395193)
- [Hausdorff dimension of Takagi graphs for real bases](https://github.com/ppadfoot/takagi-real-bases) · [Zenodo](https://doi.org/10.5281/zenodo.24990650)
- [Hausdorff dimensions of complex Weierstrass curves and their graphs for real bases](https://github.com/ppadfoot/complex-weierstrass-real-bases)

## Reproducing the PDF and checking identities

The manuscript is a single LaTeX source with an embedded bibliography. With a standard TeX Live installation, run the following command from the repository root.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error iuzhakov-riemann-curve-dimension.tex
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

Iuzhakov, Timofei (2026). *Hausdorff dimensions of the complex Riemann curve and its graphs*. Preprint, version 1.0.0. [GitHub](https://github.com/ppadfoot/riemann-curve-dimension)

[Download BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff)

```bibtex
@unpublished{iuzhakov2026riemanncurve,
  author   = {Iuzhakov, Timofei},
  title    = {Hausdorff dimensions of the complex {Riemann} curve and its graphs},
  year     = {2026},
  month    = dec,
  date     = {2026-12-12},
  note     = {Preprint, version 1.0.0},
  url      = {https://github.com/ppadfoot/riemann-curve-dimension},
  keywords = {Riemann's non-differentiable function, Hausdorff dimension,
              Jacobi theta functions, continued fractions, conditional entropy}
}
```
