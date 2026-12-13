import RiemannCurve.Noise7
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-! # The noise estimate, part 8: cutoffs and smooth approximations -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The cutoff -/

/-- `χ(y) = st((y - α)/α) · st((1 - α - y)/α)`. -/
def chiF (α y : ℝ) : ℝ := smoothTransition ((y - α) / α) * smoothTransition ((1 - α - y) / α)

theorem contDiff_chiF (α : ℝ) : ContDiff ℝ ∞ (chiF α) := by
  unfold chiF
  exact (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const α)).mul
    (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const α))

theorem chiF_eq_zero {α y : ℝ} (hα : 0 < α) (hy : y ∉ Icc α (1 - α)) : chiF α y = 0 := by
  unfold chiF
  rw [mem_Icc, not_and_or, not_le, not_le] at hy
  rcases hy with h | h
  · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hα.le), zero_mul]
  · rw [smoothTransition.zero_of_nonpos (x := (1 - α - y) / α)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hα.le), mul_zero]

theorem chiF_eq_one {α y : ℝ} (hα : 0 < α) (hy : y ∈ Icc (2 * α) (1 - 2 * α)) : chiF α y = 1 := by
  unfold chiF
  rw [smoothTransition.one_of_one_le (by rw [le_div_iff₀ hα]; linarith [hy.1]),
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ hα]; linarith [hy.2]), mul_one]

theorem abs_chiF_le (α y : ℝ) : |chiF α y| ≤ 1 := by
  unfold chiF
  rw [abs_of_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))]
  exact mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)

theorem chiF_nonneg (α y : ℝ) : 0 ≤ chiF α y :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

theorem deriv_chiF_eq_zero {α y : ℝ} (hα : 0 < α) (hy : y ∉ Icc α (1 - α)) : deriv (chiF α) y = 0 := by
  have hopen : IsOpen (Icc α (1 - α))ᶜ := isClosed_Icc.isOpen_compl
  have hev : chiF α =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hy] with t ht
    exact chiF_eq_zero hα ht
  rw [hev.deriv_eq, deriv_const]

/-- The cutoff as a `Cutoff α`, for `0 < α < 1/2`. -/
def mkCutoff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) : Cutoff α where
  χ := chiF α
  χ' := deriv (chiF α)
  hα0 := hα0
  hα1 := hα1
  deriv y := ((contDiff_chiF α).differentiable (by simp)).differentiableAt.hasDerivAt
  cont' := (contDiff_chiF α).continuous_deriv (by simp)
  zero y hy := ⟨chiF_eq_zero hα0 hy, deriv_chiF_eq_zero hα0 hy⟩
  bound y := abs_chiF_le α y
  C' := (isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_chiF α).continuous_deriv (by simp)).continuousOn : ∃ C, ∀ y ∈ Icc α (1 - α),
      ‖deriv (chiF α) y‖ ≤ C).choose
  bound' y := by
    set h := (isCompact_Icc.exists_bound_of_continuousOn
      ((contDiff_chiF α).continuous_deriv (by simp)).continuousOn : ∃ C, ∀ y ∈ Icc α (1 - α),
        ‖deriv (chiF α) y‖ ≤ C)
    by_cases hy : y ∈ Icc α (1 - α)
    · have := h.choose_spec y hy
      rwa [Real.norm_eq_abs] at this
    · rw [deriv_chiF_eq_zero hα0 hy, abs_zero]
      have := h.choose_spec α ⟨le_rfl, by linarith⟩
      exact (norm_nonneg _).trans this

theorem mkCutoff_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) {y : ℝ}
    (hy : y ∈ Icc (2 * α) (1 - 2 * α)) : (mkCutoff hα0 hα1).χ y = 1 := chiF_eq_one hα0 hy

/-! ### Smooth compactly supported approximations -/

theorem abs_clampB_sub_le {B g i : ℝ} (hi : |i| ≤ B) : |max (-B) (min B g) - i| ≤ |g - i| := by
  rw [abs_le] at hi
  rcases le_total g B with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total (-B) g with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_left h1, max_eq_right (by linarith)]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- **Smooth approximation** of a bounded measurable function in `L¹` of a finite measure on
`ℝ × E`, by smooth compactly supported functions with the same bound up to `1`. -/
theorem exists_smooth_approx (μ : Measure (ℝ × E)) [IsFiniteMeasure μ] {ψ : ℝ × E → ℝ}
    (hψm : Measurable ψ) {B : ℝ} (hψb : ∀ u, |ψ u| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ × E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ u, |g u| ≤ B + 1) ∧
      ∫ u, |ψ u - g u| ∂μ ≤ ε := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hψb 0)
  have hψi : Integrable ψ μ := Integrable.of_bound hψm.aestronglyMeasurable B
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hψb u)
  obtain ⟨g1, hg1s, hg1i, hg1c, -⟩ := hψi.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  set g2 : ℝ × E → ℝ := fun u => max (-B) (min B (g1 u))
  have hg2c : Continuous g2 := continuous_const.max (continuous_const.min hg1c)
  have hg2s : HasCompactSupport g2 := by
    refine hg1s.mono fun u hu => ?_
    simp only [Function.mem_support] at hu ⊢
    intro h; apply hu; simp only [g2, h]; rw [min_eq_right hB, max_eq_right (by linarith)]
  have hg2b : ∀ u, |g2 u| ≤ B := fun u => by
    simp only [g2]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hg2e : ∀ u, |ψ u - g2 u| ≤ |ψ u - g1 u| := fun u => by
    rw [abs_sub_comm, abs_sub_comm (ψ u)]; exact abs_clampB_sub_le (hψb u)
  set δ : ℝ := min 1 (ε / (2 * ((μ univ).toReal + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hg2u : UniformContinuous g2 := hg2c.uniformContinuous_of_tendsto_cocompact hg2s.is_zero_at_infty
  obtain ⟨g3, hg3c, hg3e⟩ := hg2u.exists_contDiff_dist_le hδ
  obtain ⟨R, hR⟩ := hg2s.isCompact.isBounded.subset_closedBall (0 : ℝ × E)
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  let θ : ContDiffBump (0 : ℝ × E) := ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  refine ⟨fun u => θ u * g3 u, θ.contDiff.mul hg3c, θ.hasCompactSupport.mul_right, fun u => ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg θ.nonneg]
    have h1 : |g3 u| ≤ B + δ := by
      have := hg3e u; rw [Real.dist_eq] at this
      linarith [abs_sub_abs_le_abs_sub (g3 u) (g2 u), hg2b u]
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have h2 : |g3 u| ≤ B + 1 := by linarith
    calc θ u * |g3 u| ≤ 1 * (B + 1) := mul_le_mul θ.le_one h2 (abs_nonneg _) zero_le_one
      _ = B + 1 := one_mul _
  · have hclose : ∀ u, |g2 u - θ u * g3 u| ≤ δ := by
      intro u
      have he := hg3e u; rw [Real.dist_eq] at he
      by_cases hu : u ∈ closedBall (0 : ℝ × E) (max R 0 + 1)
      · rw [θ.one_of_mem_closedBall hu, one_mul, abs_sub_comm]; exact he.le
      · have hz : g2 u = 0 := by
          by_contra h
          apply hu
          have := hR (subset_tsupport _ (Function.mem_support.2 h))
          exact closedBall_subset_closedBall (by linarith [le_max_left R 0]) this
        rw [hz, zero_sub, abs_neg, abs_mul, abs_of_nonneg θ.nonneg]
        calc θ u * |g3 u| ≤ 1 * |g3 u - g2 u| := by
              rw [hz, sub_zero]; exact mul_le_mul θ.le_one le_rfl (abs_nonneg _) zero_le_one
          _ ≤ δ := by rw [one_mul]; exact he.le
    have hint2 : Integrable (fun u => |g2 u - θ u * g3 u|) μ :=
      Integrable.of_bound ((hg2c.sub (θ.continuous.mul hg3c.continuous)).abs.aestronglyMeasurable) δ
        (Eventually.of_forall fun u => by rw [Real.norm_eq_abs, abs_abs]; exact hclose u)
    have hint1 : Integrable (fun u => |ψ u - g2 u|) μ :=
      Integrable.of_bound ((continuous_abs.measurable.comp (hψm.sub hg2c.measurable)).aestronglyMeasurable) (2 * B)
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans (by linarith [hψb u, hg2b u]))
    calc ∫ u, |ψ u - θ u * g3 u| ∂μ ≤ ∫ u, (|ψ u - g2 u| + |g2 u - θ u * g3 u|) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun u => abs_nonneg _)
            (hint1.add hint2) (Eventually.of_forall fun u => ?_)
          exact abs_sub_le _ _ _
      _ = ∫ u, |ψ u - g2 u| ∂μ + ∫ u, |g2 u - θ u * g3 u| ∂μ := integral_add hint1 hint2
      _ ≤ ε / 2 + δ * (μ univ).toReal := by
          refine add_le_add ?_ ?_
          · refine (integral_mono hint1 ?_ fun u => hg2e u).trans hg1i
            exact (hψi.sub (hg1c.integrable_of_hasCompactSupport hg1s)).norm
          · calc ∫ u, |g2 u - θ u * g3 u| ∂μ ≤ ∫ u, δ ∂μ :=
                integral_mono hint2 (integrable_const _) hclose
              _ = δ * (μ univ).toReal := by rw [integral_const, smul_eq_mul, measureReal_def, mul_comm]
      _ ≤ ε := by
          have h1 : δ ≤ ε / (2 * ((μ univ).toReal + 1)) := min_le_right _ _
          have h2 : δ * (μ univ).toReal ≤ ε / (2 * ((μ univ).toReal + 1)) * (μ univ).toReal :=
            mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg
          have h3 : ε / (2 * ((μ univ).toReal + 1)) * (μ univ).toReal ≤ ε / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
            nlinarith [ENNReal.toReal_nonneg (a := μ univ)]
          linarith

/-- The `y`-derivative of a smooth function on `ℝ × E`. -/
def yD (g : ℝ × E → ℝ) (u : ℝ × E) : ℝ := fderiv ℝ g u ((1 : ℝ), (0 : E))

theorem hasDerivAt_yD {g : ℝ × E → ℝ} (hg : ContDiff ℝ ∞ g) (y : ℝ) (z : E) :
    HasDerivAt (fun y => g (y, z)) (yD g (y, z)) y := by
  have h1 : HasDerivAt (fun y : ℝ => ((y, z) : ℝ × E)) ((1 : ℝ), (0 : E)) y :=
    (hasDerivAt_id y).prodMk (hasDerivAt_const y z)
  have h2 := ((hg.differentiable (by simp)) (y, z)).hasFDerivAt
  exact h2.comp_hasDerivAt y h1

theorem continuous_yD {g : ℝ × E → ℝ} (hg : ContDiff ℝ ∞ g) : Continuous (yD g) :=
  ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)

theorem hasCompactSupport_yD {g : ℝ × E → ℝ} (hgs : HasCompactSupport g) : HasCompactSupport (yD g) := by
  have := hgs.fderiv (𝕜 := ℝ)
  exact this.mono fun u hu => by
    simp only [Function.mem_support, yD] at hu ⊢
    intro h; apply hu; rw [h]; rfl

/-- **Smooth families** built from smooth compactly supported coordinates. -/
theorem smoothB_of {ι : Type*} [Fintype ι] (e : ι → E) {g : ι → ℝ × E → ℝ}
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hgs : ∀ i, HasCompactSupport (g i)) :
    SmoothB (fun y z => ∑ i, g i (y, z) • e i) (fun y z => ∑ i, yD (g i) (y, z) • e i) where
  deriv y _ z := HasDerivAt.fun_sum fun i _ => (hasDerivAt_yD (hg i) y z).smul_const (e i)
  meas := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact ((hg i).continuous.measurable.comp measurable_id).smul_const (e i)
  measD := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact ((continuous_yD (hg i)).measurable.comp measurable_id).smul_const (e i)
  contD z := continuous_finsetSum _ fun i _ =>
    ((continuous_yD (hg i)).comp (continuous_id.prodMk continuous_const)).smul continuous_const
  bdd := by
    choose B1 hB1 using fun i => (hg i).continuous.bounded_above_of_compact_support (hgs i)
    choose B2 hB2 using fun i => (continuous_yD (hg i)).bounded_above_of_compact_support
      (hasCompactSupport_yD (hgs i))
    refine ⟨∑ i, (|B1 i| + |B2 i|) * ‖e i‖, fun y z => ⟨?_, ?_⟩⟩
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hB1 i (y, z)).trans ((le_abs_self _).trans
        (le_add_of_nonneg_right (abs_nonneg _)))) (norm_nonneg _)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hB2 i (y, z)).trans ((le_abs_self _).trans
        (le_add_of_nonneg_left (abs_nonneg _)))) (norm_nonneg _)

/-- **Zero-noise limit**: for bounded functions continuous in the observation,
`E[(φ(s, Q_r) - φ(s, V))²] → 0`. -/
theorem tendsto_nuR_sq (P : ℂ →L[ℝ] E) {φ : St → ℝ × E → ℝ} (hφm : ∀ k, Measurable (φ k))
    (hφc : ∀ k y, Continuous fun z => φ k (y, z)) {B : ℝ} (hφb : ∀ k u, |φ k u| ≤ B) :
    Tendsto (fun r => ∫ q, (φ q.1.1 (q.1.2.2, Qn P q) - φ q.1.1 (q.1.2.2, obsV P q.1)) ^ 2 ∂(nuR E r))
      (𝓝[>] 0) (𝓝 0) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hφb ⟨.three, false, 0⟩ 0)
  have hΦm : Measurable fun q : Om × E => (φ q.1.1 (q.1.2.2, Qn P q) - φ q.1.1 (q.1.2.2, obsV P q.1)) ^ 2 := by
    have h1 := measurable_state_fun (E := E) (G := φ) hφm
    have h2 : Measurable fun q : Om × E => φ q.1.1 (q.1.2.2, Qn P q) :=
      h1.comp (measurable_fst.prodMk (measurable_Qn P))
    have h3 : Measurable fun q : Om × E => φ q.1.1 (q.1.2.2, obsV P q.1) :=
      h1.comp (measurable_fst.prodMk ((measurable_obsV P).comp measurable_fst))
    exact (h2.sub h3).pow_const 2
  have hbd : ∀ q : Om × E, |(φ q.1.1 (q.1.2.2, Qn P q) - φ q.1.1 (q.1.2.2, obsV P q.1)) ^ 2| ≤ (2 * B) ^ 2 := by
    intro q
    rw [abs_of_nonneg (sq_nonneg _)]
    have : |φ q.1.1 (q.1.2.2, Qn P q) - φ q.1.1 (q.1.2.2, obsV P q.1)| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith [hφb q.1.1 (q.1.2.2, Qn P q), hφb q.1.1 (q.1.2.2, obsV P q.1)])
    calc _ = |φ q.1.1 (q.1.2.2, Qn P q) - φ q.1.1 (q.1.2.2, obsV P q.1)| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
  -- inner integral
  set inn : ℝ → Om → ℝ := fun r w => ∫ ζ, gk r ζ * (φ w.1 (w.2.2, obsV P w + ζ) - φ w.1 (w.2.2, obsV P w)) ^ 2
    with hinn
  have heq : ∀ r, 0 < r → ∫ q, (φ q.1.1 (q.1.2.2, Qn P q) - φ q.1.1 (q.1.2.2, obsV P q.1)) ^ 2 ∂(nuR E r) =
      ∫ w, inn r w ∂mS := by
    intro r hr
    have := gaussM_prob (E := E) hr
    have hI : Integrable (fun q : Om × E => (φ q.1.1 (q.1.2.2, Qn P q) - φ q.1.1 (q.1.2.2, obsV P q.1)) ^ 2)
        (mS.prod (gaussM E r)) :=
      Integrable.of_bound hΦm.aestronglyMeasurable _ (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs]; exact hbd q)
    unfold nuR
    rw [integral_prod _ hI]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [inn]
    rw [integral_gaussM]; rfl
  have hlim : Tendsto (fun r => ∫ w, inn r w ∂mS) (𝓝[>] 0) (𝓝 0) := by
    have key := tendsto_integral_filter_of_dominated_convergence (μ := mS) (l := 𝓝[>] (0 : ℝ))
      (F := fun r w => inn r w) (f := fun _ => (0 : ℝ)) (fun _ => (2 * B) ^ 2) ?_ ?_
      (integrable_const _) ?_
    · simpa using key
    · refine Eventually.of_forall fun r => ?_
      have hm : Measurable fun p : Om × E => gk r p.2 * (φ p.1.1 (p.1.2.2, obsV P p.1 + p.2) -
          φ p.1.1 (p.1.2.2, obsV P p.1)) ^ 2 := by
        have h1 := measurable_state_fun (E := E) (G := φ) hφm
        have h2 := h1.comp ((measurable_fst.prodMk (measurable_Qn P)) :
          Measurable fun p : Om × E => (p.1, Qn P p))
        have h3 := h1.comp ((measurable_fst.prodMk ((measurable_obsV P).comp measurable_fst)) :
          Measurable fun p : Om × E => (p.1, obsV P p.1))
        exact ((measurable_gk r).comp measurable_snd).mul ((h2.sub h3).pow_const 2)
      exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => Eventually.of_forall fun w => ?_
      have hb : ∀ ζ, ‖gk r ζ * (φ w.1 (w.2.2, obsV P w + ζ) - φ w.1 (w.2.2, obsV P w)) ^ 2‖ ≤
          gk r ζ * (2 * B) ^ 2 := fun ζ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gk_pos hr.ne' ζ)]
        exact mul_le_mul_of_nonneg_left (hbd (w, ζ)) (gk_pos hr.ne' ζ).le
      have := norm_integral_le_of_norm_le ((integrable_gk hr).mul_const ((2 * B) ^ 2)) (Eventually.of_forall hb)
      rwa [integral_mul_const, integral_gk hr, one_mul] at this
    · refine Eventually.of_forall fun w => ?_
      have hc : Continuous fun z : E => (φ w.1 (w.2.2, z) - φ w.1 (w.2.2, obsV P w)) ^ 2 :=
        ((hφc w.1 w.2.2).sub continuous_const).pow 2
      have h := tendsto_gauss_avg (B := (2 * B) ^ 2) hc (fun z => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by
          linarith [hφb w.1 (w.2.2, z), hφb w.1 (w.2.2, obsV P w)])) 2) (obsV P w)
      simpa using h
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun r hr => (heq r hr).symm)

end RiemannCurve
