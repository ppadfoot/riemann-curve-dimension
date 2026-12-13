import RiemannCurve.Cusp

/-! # The weighted primitives on the real segment

For real `t ∈ [0,1]` the weighted primitive is given by the integration by parts formula (2.2):
`F_{i,y}(t) = w_y(t) F_i(t) - ∫₀ᵗ ∂_s w_y(s) F_i(s) ds`. -/
noncomputable section
namespace RiemannCurve
open Set Complex MeasureTheory intervalIntegral
open scoped Real

theorem ofReal_mem_wdisc {s : ℝ} (h0 : -1 / 4 < s) (h1 : s < 5 / 4) : (s : ℂ) ∈ wdisc := by
  rw [wdisc, Metric.mem_ball, dist_eq_norm, show (s : ℂ) - 1 / 2 = ((s - 1 / 2 : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

/-- On the real line, `termQ` is the integral of the correction integrand. -/
theorem termQ_real {y : ℝ} (hy : Par y) (μ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    termQ y μ t = ∫ s in (0 : ℝ)..t, corrIntegrand y μ s := by
  have hmem : ∀ s ∈ uIcc (0 : ℝ) t, (s : ℂ) ∈ wdisc := by
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact ofReal_mem_wdisc (by linarith [hs.1]) (by linarith [hs.2, ht.2])
  have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun s : ℝ => termQ y μ s) (corrIntegrand y μ s) s :=
    fun s hs => (hasDerivAt_termQ hy μ (hmem s hs)).comp_ofReal
  have hc : ContinuousOn (fun s : ℝ => corrIntegrand y μ s) (uIcc 0 t) :=
    ((differentiableOn_corrIntegrand hy μ).continuousOn.comp continuous_ofReal.continuousOn
      (fun s hs => hmem s hs))
  rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp [termQ_zero]

/-- The integration by parts formula (2.2) for the weighted primitive on `[0,1]`. -/
theorem wPrim_real (i : Ix) {y : ℝ} (hy : Par y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    wPrim i y t = wt y t * thetaPrim i t - ∫ s in (0 : ℝ)..t, wt' y s * thetaPrim i s := by
  rw [wPrim]
  congr 1
  set T : Set ℝ := Ioo (-1 / 4) (5 / 4)
  have hT : IsOpen T := isOpen_Ioo
  have hTc : IsPreconnected T := isPreconnected_Ioo
  have hmem : ∀ s ∈ T, (s : ℂ) ∈ wdisc := fun s hs => ofReal_mem_wdisc hs.1 hs.2
  have hnorm : ∀ s ∈ T, ‖(s : ℂ)‖ ≤ 5 / 4 := by
    intro s hs; rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  -- derivative of the series of corrections
  have hD : ∀ s ∈ T, HasDerivAt (fun s : ℝ => ∑' n : ℤ, sgn i n * termQ y (mu i n) s)
      (wt' y s * thetaPrim i s) s := by
    intro s hs
    have h := hasDerivAt_tsum_of_isPreconnected (summable_maj' Cw) hT hTc
      (g := fun n (s : ℝ) => sgn i n * termQ y (mu i n) s)
      (g' := fun n (s : ℝ) => wt' y s * (sgn i n * expPrim (mu i n) s))
      (fun n s hs => by
        have := ((hasDerivAt_termQ hy (mu i n) (hmem s hs)).comp_ofReal).const_mul (sgn i n)
        have e : sgn i n * corrIntegrand y (mu i n) s = wt' y s * (sgn i n * expPrim (mu i n) s) := by
          unfold corrIntegrand; ring
        rw [e] at this; exact this)
      (fun n s hs => by
        rw [norm_mul]
        exact mul_le_mul (norm_wt'_le hy (hmem s hs))
          (norm_term_le_maj i n (hnorm s hs) (by rw [Complex.ofReal_im])) (norm_nonneg _) Cw_nonneg)
      (show (0 : ℝ) ∈ T by constructor <;> norm_num)
      (by simp [termQ_zero]) hs
    have e : ∑' n : ℤ, wt' y s * (sgn i n * expPrim (mu i n) s) = wt' y s * thetaPrim i s := by
      rw [tsum_mul_left]; rfl
    rw [e] at h; exact h
  have hint : ContinuousOn (fun s : ℝ => wt' y s * thetaPrim i s) (uIcc 0 t) := by
    refine ContinuousOn.mul ?_ ?_
    · exact (differentiableOn_wt' hy).continuousOn.comp continuous_ofReal.continuousOn
        (fun s hs => hmem s (by rw [uIcc_of_le ht.1] at hs; constructor <;> linarith [hs.1, hs.2, ht.2]))
    · exact (continuousOn_thetaPrim i).comp continuous_ofReal.continuousOn (fun s _ => by
        simp [closedUHP])
  rw [integral_eq_sub_of_hasDerivAt (fun s hs => hD s (by
    rw [uIcc_of_le ht.1] at hs; constructor <;> linarith [hs.1, hs.2, ht.2])) hint.intervalIntegrable]
  simp [termQ_zero]

end RiemannCurve
