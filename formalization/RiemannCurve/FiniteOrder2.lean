import RiemannCurve.FiniteOrder

noncomputable section
namespace RiemannCurve
open Set Complex intervalIntegral Filter Topology

/-! ### Finite order -/

theorem eq_zero_of_integral_sq {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (h : ∫ t in a..b, f t ^ 2 = 0) : ∀ t ∈ Icc a b, f t = 0 := by
  intro t0 ht0
  by_contra hne
  have hpos : 0 < f t0 ^ 2 := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 ((hf.pow 2) t0 ht0) (f t0 ^ 2 / 2)
    (by positivity)
  have hnear : ∀ s ∈ Icc a b, |s - t0| < δ → 0 < f s ^ 2 := by
    intro s hs hst
    have h1 := hball hs (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at h1
    have := (abs_lt.1 h1).1
    simp only [Pi.pow_apply] at this
    linarith
  set c := max a (t0 - δ / 2)
  set d := min b (t0 + δ / 2)
  have hcd : c < d := by
    simp only [c, d, max_lt_iff, lt_min_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [ht0.1, ht0.2]
  have hsub : ∀ s ∈ Ioo c d, s ∈ Icc a b ∧ |s - t0| < δ := by
    intro s hs
    have h1 : c < s := hs.1
    have h2 : s < d := hs.2
    simp only [c, d, max_lt_iff, lt_min_iff] at h1 h2
    refine ⟨⟨h1.1.le, h2.1.le⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have hint : IntervalIntegrable (fun t => f t ^ 2) MeasureTheory.volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab.le
  have hcdint : IntervalIntegrable (fun t => f t ^ 2) MeasureTheory.volume c d :=
    ((hf.pow 2).mono (by
      intro s hs
      exact ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩)).intervalIntegrable_of_Icc
      hcd.le
  have hp := intervalIntegral.intervalIntegral_pos_of_pos_on hcdint
    (fun s hs => hnear s (hsub s hs).1 (hsub s hs).2) hcd
  have hmono := intervalIntegral.integral_mono_interval (f := fun t => f t ^ 2) (μ := MeasureTheory.volume)
    (le_max_left a _) hcd.le (min_le_left b _)
    (Filter.Eventually.of_forall fun s => sq_nonneg (f s)) hint
  linarith

theorem contOn_Vd_t (m : ℕ) {y : ℝ} (hy : y ∈ Ioo (-1 / 4 : ℝ) (7 / 4)) :
    ContinuousOn (fun t => Vd m y t) (Icc 0 1) := by
  have h := (continuousOn_Vd m).comp (continuous_const.prodMk continuous_id :
    Continuous fun t : ℝ => (y, t)).continuousOn (fun s hs => mem_Reg_of hy hs)
  simpa only [Function.comp_def] using h

/-- If `Λ` vanishes on all `∂_y^m w_{y₀}`, it vanishes on every `C¹` function. -/
theorem Lam_zero_of_moments {φ : ℝ → ℝ} (hφ : Continuous φ) {a b y0 : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (hy0 : Par y0)
    (hLab : ∀ m, Lam φ (Wd m y0) (Vd m y0) a b = 0) {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg'c : Continuous g') : Lam φ g g' a b = 0 := by
  have hy0' : y0 ∈ Ioo (-1 / 4 : ℝ) (7 / 4) := ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn (s := Icc a b)
  have hM' : ∀ t ∈ Icc a b, |φ t| ≤ M := fun t ht => by simpa [Real.norm_eq_abs] using hM t ht
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' a ⟨le_rfl, hab.le⟩)
  by_contra hne
  have hL0 : 0 < |Lam φ g g' a b| := abs_pos.2 hne
  set K := 2 * M + (b - a) * M + 1
  have hK : 0 < K := by have : 0 ≤ (b - a) * M := mul_nonneg (by linarith) hM0; positivity
  obtain ⟨N, c, hc⟩ := approx_C1 hy0 ha hab.le hb (fun t _ => hg t) hg'c.continuousOn
    (show 0 < |Lam φ g g' a b| / (2 * K) by positivity)
  have hsum : Lam φ (fun t => ∑ m ∈ Finset.range N, c m * Wd m y0 t)
      (fun t => ∑ m ∈ Finset.range N, c m * Vd m y0 t) a b = 0 := by
    rw [Lam_sum]
    · exact Finset.sum_eq_zero fun m _ => by rw [hLab m, mul_zero]
    · intro m _
      exact (((contOn_Vd_t m hy0').mono (Icc_subset_Icc ha hb)).mul
        hφ.continuousOn).intervalIntegrable_of_Icc hab.le
  have hcont2 : ContinuousOn (fun t => ∑ m ∈ Finset.range N, c m * Vd m y0 t) (Icc a b) :=
    continuousOn_finsetSum (f := fun m t => c m * Vd m y0 t) (Finset.range N) fun m _ =>
      continuousOn_const.mul ((contOn_Vd_t m hy0').mono (Icc_subset_Icc ha hb))
  have key := Lam_sub_le hab.le hφ.continuousOn hg'c.continuousOn hcont2 hM'
    (fun t ht => (hc t ht).1) (fun t ht => (hc t ht).2)
  rw [hsum, sub_zero] at key
  have h2 : |Lam φ g g' a b| / (2 * K) * (2 * M + (b - a) * M) ≤ |Lam φ g g' a b| / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 2 * M + (b - a) * M ≤ K := by simp only [K]; linarith
    nlinarith
  linarith

/-- `L(D_m(i,y,t)) = ∫₀ᵗ ∂_y^m w_y dφ`. -/
theorem L_Dn (L : ℂ →L[ℝ] ℝ) (m : ℕ) (i : Ix) {y t : ℝ} (hy : y ∈ Ioo (-1 / 4 : ℝ) (7 / 4))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    L (Dn m i y t) = Wd m y t * L (thetaPrim i t) -
      ∫ s in (0 : ℝ)..t, Vd m y s * L (thetaPrim i s) := by
  rw [Dn, map_sub, real_mul_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm]
  · congr 1
    refine integral_congr fun s _ => ?_
    simp only [real_mul_apply]
  · exact ((contOn_integrand m i hy).mono (uIcc_sub ht)).intervalIntegrable

theorem contOn_Vd_phi (m : ℕ) (i : Ix) (L : ℂ →L[ℝ] ℝ) {y : ℝ} (hy : y ∈ Ioo (-1 / 4 : ℝ) (7 / 4)) :
    ContinuousOn (fun s => Vd m y s * L (thetaPrim i s)) (Icc 0 1) :=
  ((continuousOn_Vd m).comp (continuous_const.prodMk continuous_id).continuousOn
    fun s hs => mem_Reg_of hy hs).mul (L.continuous.comp (continuous_thetaPrim_real i)).continuousOn

theorem L_Dn_sub (L : ℂ →L[ℝ] ℝ) (m : ℕ) (i : Ix) {y x z : ℝ} (hy : y ∈ Ioo (-1 / 4 : ℝ) (7 / 4))
    (hx : x ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    L (Dn m i y z) - L (Dn m i y x) = Lam (fun s => L (thetaPrim i s)) (Wd m y) (Vd m y) x z := by
  rw [L_Dn L m i hy hz, L_Dn L m i hy hx, Lam]
  have hi : ∀ t ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun s => Vd m y s * L (thetaPrim i s))
      MeasureTheory.volume 0 t := fun t ht =>
    ((contOn_Vd_phi m i L hy).mono (uIcc_sub ht)).intervalIntegrable
  rw [← intervalIntegral.integral_interval_sub_left (hi z hz) (hi x hx)]
  ring

/-- **Finite order.** The parameter derivatives of `L(F_{i,y}(z) - F_{i,y}(x))` do not all vanish. -/
theorem finite_order (i : Ix) {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) {x z y0 : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (0 : ℝ) 1) (hxz : x ≠ z) (hy0 : Par y0) :
    ∃ m, L (Dn m i y0 z) ≠ L (Dn m i y0 x) := by
  by_contra hcon
  push Not at hcon
  have hy0' : y0 ∈ Ioo (-1 / 4 : ℝ) (7 / 4) := ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
  set φ : ℝ → ℝ := fun s => L (thetaPrim i s)
  have hφ : Continuous φ := L.continuous.comp (continuous_thetaPrim_real i)
  have hLam : ∀ m, Lam φ (Wd m y0) (Vd m y0) x z = 0 := fun m => by
    rw [← L_Dn_sub L m i hy0' hx hz, hcon m, sub_self]
  -- orient
  obtain ⟨a, b, ha, hab, hb, hLab⟩ : ∃ a b, a ∈ Icc (0 : ℝ) 1 ∧ a < b ∧ b ∈ Icc (0 : ℝ) 1 ∧
      ∀ m, Lam φ (Wd m y0) (Vd m y0) a b = 0 := by
    rcases lt_or_gt_of_ne hxz with h | h
    · exact ⟨x, z, hx, h, hz, hLam⟩
    · exact ⟨z, x, hz, h, hx, fun m => by rw [Lam_swap, hLam m, neg_zero]⟩
  -- the test function
  set φbar := (∫ s in a..b, φ s) / (b - a)
  set g : ℝ → ℝ := fun t => ∫ s in a..t, (φ s - φbar)
  set g' : ℝ → ℝ := fun t => φ t - φbar
  have hg : ∀ t, HasDerivAt g (g' t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right ((hφ.sub continuous_const).intervalIntegrable _ _)
      ((hφ.sub continuous_const).stronglyMeasurableAtFilter _ _) (hφ.sub continuous_const).continuousAt
  have hg'c : Continuous g' := hφ.sub continuous_const
  have hzero : Lam φ g g' a b = 0 := Lam_zero_of_moments hφ ha.1 hab hb.2 hy0 hLab hg hg'c
  -- consequences
  have hgb : g b = 0 := by
    simp only [g, φbar]
    rw [intervalIntegral.integral_sub (hφ.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    have : b - a ≠ 0 := by linarith
    field_simp; ring
  have hga : g a = 0 := by simp [g]
  have hsq : ∫ t in a..b, (φ t - φbar) ^ 2 = 0 := by
    have e1 : ∫ t in a..b, g' t * φ t = 0 := by
      have := hzero; rw [Lam, hgb, hga] at this; linarith
    have e2 : ∫ t in a..b, (φ t - φbar) ^ 2 = (∫ t in a..b, g' t * φ t) - φbar * g b := by
      simp only [g, g']
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
      · congr 1; funext t; ring
      · exact ((hφ.sub continuous_const).mul hφ).intervalIntegrable _ _
      · exact ((hφ.sub continuous_const).const_mul _).intervalIntegrable _ _
    rw [e2, e1, hgb, mul_zero, sub_zero]
  have hconst := eq_zero_of_integral_sq hab ((hφ.sub continuous_const).continuousOn) hsq
  apply lemma_nonconstant i hL ha.1 hab hb.2
  intro t ht
  have h1 := hconst t ht
  have h2 := hconst a ⟨le_rfl, hab.le⟩
  simp only [φ, Pi.sub_apply] at h1 h2
  linarith

end RiemannCurve
