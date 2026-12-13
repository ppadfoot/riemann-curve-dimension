# Lean formalization (partial)

This folder holds a Lean 4 formalization for the preprint
*Hausdorff dimensions of the complex Riemann curve and its graphs*.
The status is stated exactly below.

**Status.** The following parts are fully proved:

* the upper half of Theorem A, and the deduction of Theorem A from two explicitly stated analytic inputs;
* §2 of the paper: the theta functions and their inversion laws, the primitives and weighted primitives, Lemma 2.1, the cylinder identity (2.4), and the cusp estimate (8.1);
* **Theorem B in full** (`RiemannCurve.theoremB : TheoremB`): Lemma 9.1, the digit construction of the compact exceptional set, the upper bound by covers at the scales `3^{-3 k_j}`, and the lower bound `dim E ≥ 1/3` by the mass distribution principle;
* **§8 in full** (`RiemannCurve.criticalInput : CriticalInput`): the critical Hausdorff measures `μH^{4/3}` of the image and the space graph and `μH^{5/4}` of every scalar graph vanish. Hence Theorem A follows from the lower input alone: `RiemannCurve.theoremA_of_lower : LowerInput → TheoremA`.

The one remaining analytic input of Theorem A is the lower small-ball estimate (§§3–6). Its formalization is in progress: the parameter derivatives `∂_y^n F_{i,y}`, the finite states with identity (2.6) and the cylinder identity (2.7), **Lemma 3.1** (the natural extension preserves the stationary measure and is ergodic: `measurePreserving_Smap`, `ergodic_Smap`), **Lemma 3.2** (`lemma_nonconstant`), **Lemma 3.3** (`lemma_tangent`) Birkhoff's pointwise ergodic theorem (`birkhoff_ergodic`, not in Mathlib) and the rank dichotomy of Proposition 3.4, for a real observation (`rank_dichotomy_one`) and for the planar observation (`rank_dichotomy_two`, rank one is excluded by the rotation through π/4), are proved, and rank zero determines the argument as a Borel function of `(s, V)` by Lemma 3.3 and the Lusin–Souslin theorem (`x_determined_one`, `x_determined_two`). For §§4–5, the Gaussian kernel on a Euclidean space, Gaussian mixtures with the heat equation, and **de Bruijn's identity** for their differential entropy (`deBruijn`, `ent_sub`) the Fisher information bound (`fis_le`), the behaviour of entropy under scaling and affine maps (`ent_smul`, `ent_map_affine`), and the conditional laws of the observation with their digit decomposition and the rescaling identity behind (2.6) (`nuS_sum`, `nuS_Ia_eq`), entropy bounds (`ent_bounds`), measurability of the conditional entropies, and the disintegration of the stationary measure along `(k, y)` (`integral_mS_disint`, `integral_rho_Phi`), and the averaged coding-cost identity `E[cost] = χ − B̄(r)` with `B̄(r) ≤ χ`, `B̄(r) ≤ d·E L` and `χ = 2 E log(a+y)` (`integral_ccost`, `Bbar_le_chi`, `Bbar_le_EL`, `chi_eq`), the sharpness criterion `E fis → 0 ⇒ B̄(r) → d·E L` (`Bbar_tendsto`), the Gibbs inequality for the digit posterior (`lintegral_ccost_le`), and the vanishing of the coding cost when the digit is a Borel function of `(s, V)` (`ccost_tendsto_zero`) are proved, and so is **Proposition 4.1** (the noise estimate: `E[χ MᵀCM] → 0` for every cutoff, `tendsto_T0`, and, when the conditional covariance `C` is positive definite almost surely, `E fis(ν_s, ρ) → 0`, `fis_tendsto_zero`), and so is **Theorem 5.1** in the form used later: the planar covariance has rank zero (`rank_zero_two`) and a real observation has full rank with coding cost tending to `χ/4` (`rank_full_one`, `ccost_tendsto_quarter`), together with **Lemma 6.1**, continuous codings of cost at most `ε` (`exists_coding_two`) and `χ/4 + ε` (`exists_coding_one`). The transfer of §6 is proved for the base curve `t ↦ P f_{(3,Id),0}(t) + g(t)` on `(0,1)` with Lipschitz `g`: small balls of exponent `4/3` for the planar image (`smallBalls_two`) and `5/4` for the graph of every nonzero real observation (`smallBalls_graph`), via Birkhoff averages along the orbit from `y = 0`, the coding tree and the comparison theorem; the reduction of `LowerInput` to the base curve (§6.3) remains.
There is no `sorry`, `admit`, `axiom` or `native_decide`.
Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`; see [verification.log](verification.log).

## Toolchain

* Lean `v4.33.1` (commit `819816b`), the same toolchain as the companion formalization `ppadfoot/complex-weierstrass-real-bases`.
* Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

To check everything, run `./verify.sh`.
It greps for proof bypasses, runs `lake build`, and runs `Audit.lean`.
`Audit.lean` collects the transitive axioms of all 2899 declarations in the `RiemannCurve` namespace.

## What is formalized

The curve is `curve t = ∑' n, wave (freq n) t / freq n` with `freq n = (n+1)^2` and `wave m t = exp(2π i m t)`.
In other words, `R(t) = ∑ n⁻² e^{2π i n² t}`.

| File | Content |
|---|---|
| `Curve.lean` | The series, its summability and continuity, 1-periodicity, and the symmetries `R(-t) = conj R(t)` and `R(1-t) = conj R(t)` |
| `Statements.lean` | `TheoremA` and `TheoremB` as propositions, matching the paper's statements, together with `PackingDimension` (modified upper box form) and `scalarTrack` |
| `Framework.lean` | Box, Hausdorff and local dimensions, `PowerCover`, `SmallBalls`, `Exact`, `Dimensions` and the observed measures. These are copied verbatim from the verified companion formalizations (see below) |
| `Holder.lean` | Hölder bound `‖R(t+u) − R(t)‖ ≤ C_θ |u|^θ` for `0 ≤ θ < 1/2` |
| `Parseval.lean` | Orthogonality of the harmonics on `[0,1]`, Parseval's identity `∫₀¹ ‖R(t+u) − R(t)‖² = ∑ ‖c_n(u)‖²`, and the L² modulus `≤ B_θ |u|^{2θ}` for `0 < θ < 3/4` |
| `Chain.lean` | Finite dyadic chaining with a Hölder remainder |
| `ShiftAverage.lean` | Averaging dyadic square sums over a uniform shift of a partition, using periodicity, and the continuous choice of a good shift |
| `Partition.lean` | `curve_partition`: for `1/2 < θ < 3/4`, every scale `h` admits a shifted partition into pieces of length `h` with `∑ ρ_k² ≲ (Nh+3) h^{2θ−1}` (§7) |
| `Grid.lean` | Elementary grid covers of balls in `ℝ` and `ℂ` |
| `Covers.lean` | Power covers of the image and the space graph of `R+g` with exponent `1/θ`, and of every scalar graph `v∘(R+g)` with exponent `2−θ`, for every Lipschitz `g` and every real functional `v` |
| `Upper.lean` | `upper_bounds`: unconditional upper bounds (see below), and `packing_of` |
| `Reduction.lean` | `LowerInput`, `CriticalInput` and `theoremA_of_inputs : LowerInput → CriticalInput → TheoremA` |
| `Theta.lean` | `θ₂, θ₃, θ₄`, the inversion laws `θᵢ(-1/z) = (-iz)^{1/2} θ_{σ i}(z)`, translations and conjugation (from Mathlib's `jacobiTheta₂` functional equation) |
| `ThetaPrimitive.lean` | The primitives `Fᵢ`, continuous on the closed upper half-plane, with `Fᵢ' = θᵢ` |
| `WeightedPrimitive.lean` | The weighted primitives `F_{i,y}` of (2.2), defined by integration by parts with wedge integrals, with derivative `w_y θᵢ` |
| `LemmaTheta.lean` | **Lemma 2.1**: `F_{i,y}(b_a t) = F_{i,y}(b_a 0) + (a+y)^{-3/2} U_{i,a} F_{τ^aσ i, b_a y}(t)` |
| `Cylinder.lean` | Iteration along words: the cylinder identity (2.4) in norm, with the continuant matrix entries |
| `Words.lean` | Every reduced `p/q` is `b_u(0)` for words of either parity, and the parity labelling: from index 3 the index reached along a word for odd `p/q` is 4 |
| `Cusp.lean`, `CuspBound.lean` | Uniform and Lipschitz bounds in the parameter, and the **cusp estimate** `|F_{4,y}(t)| ≤ C t^{3/2}` (8.1) |
| `LemmaOdd.lean` | Identity (2.1) `F₃(x) = x + (2/πi)(R(x/2) - R(0))` and **Lemma 9.1** |
| `Digits.lean` | The digit construction of §9: blocks `k₀ = 4`, `k_{j+1} = k_j²`, the parity digit and the forced zeros |
| `ExceptionalUpper.lean` | The compact set `E` and `dim_H G_E(R) ≤ 1/3` from Lemma 9.1 |
| `ExceptionalLower.lean` | The natural measure on `E`, its ball estimates, the density of free digits, and `dim_H E ≥ 1/3` |
| `TheoremB.lean` | **Theorem B** |
| `Gauss.lean` | The Gauss map, continued-fraction digits `wordOf n x`, cylinders `b_u([0,1])`, recovery of the digits from a point of a cylinder, and cylinder lengths |
| `CylinderBounds.lean` | Oscillation of `F₃` on cylinders, `≲ q_u^{-3/2}` from (2.4), and `≲ q_u^{-3/2} s^{3/2}` on `b_u([0,s])` for words ending at index 4 from (8.1); comparison with the cylinder lengths |
| `CriticalCover.lean` | Abstract part of §8: good covers, the notion of a critical set, its stability under unions, reparametrization, Lipschitz perturbation and projection, and the vanishing of `μH^{4/3}` of images and `μH^{5/4}` of scalar graphs over critical sets |
| `CriticalCore.lean` | `critical_F3`: `[0,1]` is critical for `F₃`. Null sets are covered by disjoint cylinders; by the Lebesgue density theorem almost every point lies in index-4 sub-cylinders `b_u([0,s])` of arbitrarily large depth; the Vitali covering theorem selects a disjoint family |
| `Critical.lean` | Transfer to `R + g` on bounded sets through (2.1) and the symmetries of `R`, and **`criticalInput`** |
| `RealPrim.lean` | The integration by parts formula (2.2) for `F_{i,y}` on `[0,1]` |
| `Weights.lean` | The parameter derivatives `D_n = ∂_y^n F_{i,y}` in integration by parts form, with `∂_y D_n = D_{n+1}` |
| `States.lean` | Finite states `(i, O)`, the digit action `P_a`, identity (2.6) and the cylinder identity (2.7) with states |
| `NonConstant.lean` | **Lemma 3.2**: no nonzero real functional of `F_i` is constant on a subinterval of `[0,1]` |
| `FiniteOrder.lean`, `FiniteOrder2.lean` | `C¹` approximation by `∑ c_m ∂_y^m w_{y₀}` (Weierstrass) and the finite order of vanishing of `y ↦ L(F_{i,y}(z) - F_{i,y}(x))`; this replaces the analyticity argument of the paper |
| `Dynamics.lean` | The natural extension `S(k,x,y) = (P_a k, Tx, b_a y)` on `St × ℝ²` and the invariance of `m = unif ⊗ dx dy / (log 2 (1+xy)²)` (Lemma 3.1, first part) |
| `Ergodic.lean` | **Ergodicity** (Lemma 3.1): an invariant bounded function is independent of `y` (forward contraction of the `y` coordinate and `L¹` approximation by continuous functions) and of `x` (the same argument for the inverse map), hence constant on each state slice, and the 48 states form one orbit |
| `CondTools.lean` | Conditional expectations: transport under measure preserving maps, null modifications of the σ-algebra, conditional variance, law of total variance, kernel transfer (`cvar_zero_transfer`) |
| `Observe.lean` | The observation `V = P f_s(x)` and its parameter derivative `G` on the natural extension; identity (2.6) and its `y`-derivative `G = A + λ·G∘S` (`G_rel`, `obsG_rel`) |
| `Rank.lean` | σ-algebras `σ(s,V)` and `σ(s,V,a) ∨ S⁻¹σ(s,V)` (equal to `S⁻¹σ(s,V)` mod null sets), invariant sets, **rank dichotomy** for `d = 1` (`rank_dichotomy_one`) |
| `Rank2.lean` | **Planar rank dichotomy**: `C ⪰ E[λ² C∘S | s,V]` via rational test vectors, kernel transfer for measurable kernel vectors, invariance of `{C = 0}` and `{det C = 0}`, the kernel projector in the rank-one case, the rotation `τ` with `C∘τ = R C Rᵀ` (`rank_dichotomy_two`) |
| `Determine.lean` | Rank zero: `G` is a function of `(s,V)`, the null set of Lemma 3.3 on the natural extension, injectivity of the observation, the Borel inverse (`x_determined`) |
| `Heat.lean` | The Gaussian kernel `gk r` on a finite-dimensional inner product space: normalisation, directional derivatives, heat equation |
| `Mixture.lean` | Gaussian mixtures `mix ν r = gk r ∗ ν` for measures of bounded support: bounds, Gaussian envelopes, derivatives in `z` and `r`, heat equation (`mixR_eq`) |
| `DeBruijn.lean` | Differential entropy `ent ν r`, its derivative, integration by parts, **de Bruijn's identity** `d/dr ent = fis/r` (`deBruijn`), monotonicity (`ent_mono`) |
| `Fisher.lean` | Gaussian second moment, weighted Cauchy–Schwarz, **Fisher information bound** `fis ν r ≤ d·ν(E)` (`fis_le`) |
| `MixOps.lean` | Total mass of a mixture, mixtures and entropies of scaled measures and of affine images (`ent_map_affine`) |
| `Info1.lean` | Conditional density `ρ_y(x) = (1+y)/(1+xy)²`, digit probabilities `p_n(y)`, the laws `nuS P k y S` of the observation, digit decomposition (`nuS_sum`) and rescaling of each digit piece (`nuS_Ia_eq`) |
| `Info2.lean` | Measurability of the conditional entropy `Hs`, uniform bounds, disintegration of `m` along `(k,y)`, Fubini for mixtures, `E[Φ | s] = -H(Q|s)` (`integral_rho_Phi`) |
| `Info3.lean` | Integrability of the log terms, the coding cost and its pointwise rescaling identity (`ccost_eq`), the averaging identity `E[cost] = χ − B̄(r)` (`integral_ccost`), `B̄ ≤ χ`, `B̄ ≤ d·E L`, `χ = 2 E log(a+y)` (`chi_eq`) |
| `Info4.lean` | Measurability of the conditional Fisher information, derivative of the averaged entropy, and **sharpness**: if `E fis(ν_s, ρ) → 0` then `B̄(r) → d·E L` (`Bbar_tendsto`) |
| `Gibbs.lean` | The digit posterior `piR` and the **Gibbs inequality**: the coding cost is at most the cost of any measurable sub-probability vector (`cond_gibbs`, `lintegral_gibbs`, `lintegral_ccost_le`) |
| `Determined.lean` | Gaussian averages at vanishing noise, explicit continuous class probabilities with tail weights, and **vanishing coding cost** when the digit is determined by `(s, V)` (`exists_coding_small`, `ccost_tendsto_zero`) |
| `Noise1.lean` | Noise estimate, kernel calculus: parameter derivatives of the observation and the density, the joint density `Hn` of `(y, Q_r)`, the posterior mean `Mn` of the noise and their `y`-derivatives (`hasDerivAt_Hn`, `hasDerivAt_Nn`, `hasDerivAt_Mn`) |
| `Noise2.lean` | Noise estimate, pointwise bounds: posterior moments, Cauchy–Schwarz, the fourth moment of `Mn`, and the bound `‖r ∂_y M‖ ≤ C(1 + E[|Z|² ∣ y, Q])` (`norm_Drn_le`, `Hn_Drn_sq_le`) |
| `Noise3.lean` | Noise estimate: the noisy probability space `mS ⊗ N(0, r²I)`, conversion of noisy expectations to kernel integrals, Gaussian moments, and uniform moment bounds `E|M|⁴ ≤ m₄`, `E|r ∂_y M|² ≤ C` (`lintegral_Mn4_le`, `lintegral_Drn2_le`) |
| `Noise4.lean` | Noise estimate: the second moment of the posterior mean equals the conditional Fisher information (`lintegral_wMn2`, `lintegral_Mn2_le`) |
| `Noise5.lean` | Noise estimate: integrability of polynomially bounded functions of the noisy observation and their expression as kernel integrals over `(y, x, z)` (`integral_nuR_explicit`, `integral_mu3_swap`) |
| `Noise6.lean` | Noise estimate: **integration by parts in the parameter `y`** with a `C¹` cutoff, pointwise (`ibp_y`) and averaged over the noisy law (`ibp_nuR`) |
| `Noise7.lean` | Noise estimate: orthogonality of `A − E[A | s, V]` to functions of the noisy observation (`nuR_condExp_orth`) and orthogonality of the posterior mean (`nuR_posterior_orth`) |
| `Noise8.lean` | Noise estimate: smooth cutoffs in `y` (`mkCutoff`), smooth compactly supported approximation (`exists_smooth_approx`, `smoothB_of`) and the zero-noise limit (`tendsto_nuR_sq`) |
| `Noise9.lean` | Noise estimate: moments of `M`, `Z = ζ/r` and `D_r` under the noisy law in integral form, `E‖M‖² = E fis` |
| `Noise10.lean` | Noise estimate: orthogonality to functions of the noisy observation (`orth_sigV`, `orthG`, `orthGG`), coordinates `G_i`, `μ_i`, `C_ij`, smooth approximation of `σ(s, V)`-measurable functions (`exists_smooth_sigV`) |
| `Noise11.lean` | Noise estimate: the three orthogonality identities in vector form |
| `Noise12.lean` | Noise estimate: the main estimate of `E[χ MᵀCM]` for fixed approximations (`T0_bound`) |
| `Noise13.lean` | **Proposition 4.1** (`tendsto_T0`, `fis_tendsto_zero`) |
| `Entropy.lean` | **Theorem 5.1**: rank zero for the planar observation, full rank for a real observation, coding cost `→ χ/4` |
| `Coding.lean` | **Lemma 6.1**: continuous codings from class probabilities (`exists_coding_le`), the smoothed posterior and Jensen's inequality, codings of cost `χ/4 + ε` |
| `Transfer1.lean` | Transfer: Besicovitch comparison, small balls from restricted uniform bounds at geometric radii |
| `Transfer2.lean` | Transfer: orbits from `y = 0`, `log q_N` as a Birkhoff sum, the cylinder identity for observations, prediction errors, Birkhoff averages from `y = 0` |
| `Transfer3.lean` | Transfer: codings, the coding tree (`tree_sum`) and the mass of points with large products (`mass_from_prefix`) |
| `Transfer4.lean` | Transfer: good sets, uniform prediction errors, small balls for the observed curve (`smallBalls_Fc`) |
| `Transfer5.lean` | Transfer: exponent `4/3` for the planar image (`smallBalls_two`), two cylinders meet a short interval, the mass bound for the graph |
| `Transfer6.lean` | Transfer: exponent `5/4` for the scalar graph (`smallBalls_graph`) |
| `Birkhoff.lean` | **Birkhoff's pointwise ergodic theorem** for ergodic maps of probability spaces, via Garsia's maximal ergodic lemma (`maximal_lemma`, `birkhoff_ergodic`) |
| `Tangent.lean` | **Lemma 3.3**: the cancellation `D_{l-1} - c D_0 = -∫ ∂_t c D_0`, a chart around each coincidence on which the parameter is a function of `z` with zero derivative (Sard), a countable cover, and Fubini |

### Proved unconditionally (`RiemannCurve.upper_bounds`)

Take a bounded set `E ⊂ ℝ` of positive length, any Lipschitz `g : ℝ → ℂ`, any real functional `v`, and put `f = R + g`. Then:

* `dimH f(E) ≤ 4/3` and `dimH Gr_E f ≤ 4/3`, and both sets have upper box dimension at most `4/3`.
* `dimH Gr_E(v∘f) ≤ 5/4`, and this set has upper box dimension at most `5/4`.
* The pushforwards of normalized Lebesgue measure on `E` have upper local dimension at most `4/3`, `4/3` and `5/4` almost everywhere.

This is the content of §7 of the paper.

### Assumed as hypotheses in `theoremA_of_inputs`

These are hypotheses of a theorem, not axioms.

* `LowerInput`: `SmallBalls (observed (R+g) E) (4/3)` and `SmallBalls (observed (scalarTrack v (R+g)) E) (5/4)`. This is the lower bound for local dimensions, proved in the paper with the theta transformation, the continued-fraction dynamics and the noise estimates. The graph lower bound follows from the image lower bound by projection, and this step is proved.
* `CriticalInput`: the three critical Hausdorff measures vanish (§8). **This input is now proved** (`criticalInput`), so `theoremA_of_lower` needs only `LowerInput`.

From these inputs, `theoremA_of_inputs` derives all of Theorem A:

* `Dimensions` for the image, the space graph and the scalar graphs. This covers Hausdorff dimension, two-sided box dimension and exact dimensionality.
* Packing dimension.
* The critical-measure statements.

### Not yet formalized

* The lower small-ball bounds (§§3–6).

## Provenance of `Framework.lean`

`Framework.lean` is copied verbatim from the following files of `ppadfoot/complex-weierstrass-real-bases` at revision `f2892777`:

* `Dimension.lean` (the definition of `LocalRate`)
* `Covers.lean`, `Local.lean`, `Mass.lean`, `Box.lean`, `Targets.lean`, `SliceCover.lean`, `Comparison.lean`, `Projection.lean` and `Curve.lean`

It also includes two lemmas of `Weierstrass/LocalDimension.lean` from `ppadfoot/weierstrass-real-bases`.
Weierstrass-specific results are omitted, and the namespace is renamed.
The files are vendored so that the project does not have to compile the whole real Weierstrass development, which those modules import.
The definitions are identical, so `Dimensions`, `BoxDimension`, `Exact` and the rest mean exactly what they mean in the companion.
