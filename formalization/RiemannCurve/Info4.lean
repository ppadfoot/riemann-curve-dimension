import RiemannCurve.Info3

/-! # Sharpness of the entropy increment

If the averaged Fisher information `E fis(ν_s, ρ)` tends to zero as `ρ → 0`, then the averaged
entropy increment `B̄(r)` tends to its upper bound `d·E L`. -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Fisher information of the conditional law at the state `s = (k, y)`. -/
def FisS (P : ℂ →L[ℝ] E) (ρ : ℝ) (ω : Om) : ℝ := fis (nuS P ω.1 ω.2.2 U01) ρ

theorem FisS_nonneg (P : ℂ →L[ℝ] E) {ρ : ℝ} (hρ : 0 < ρ) (ω : Om) : 0 ≤ FisS P ρ ω :=
  fis_nonneg _ hρ

theorem FisS_le (P : ℂ →L[ℝ] E) {ρ : ℝ} (hρ : 0 < ρ) (ω : Om) : FisS P ρ ω ≤ finrank ℝ E := by
  have h := fis_le (adm_nuS P ω.1 ω.2.2) hρ
  rwa [probReal_univ, mul_one] at h

theorem hasDerivAt_Hs (P : ℂ →L[ℝ] E) (k : St) (y : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (Hs P k y) (fis (nuS P k y U01) ρ / ρ) ρ :=
  deBruijn (adm_nuS P k y) hρ

/-- Measurability of the Fisher information, as a limit of difference quotients of `Hs`. -/
theorem measurable_FisS (P : ℂ →L[ℝ] E) {ρ : ℝ} (hρ : 0 < ρ) : Measurable (FisS P ρ) := by
  set q : ℕ → Om → ℝ := fun n ω =>
    (1 / ((n : ℝ) + 1))⁻¹ * (Hs P ω.1 ω.2.2 (ρ + 1 / ((n : ℝ) + 1)) - Hs P ω.1 ω.2.2 ρ) with hq_def
  have hHm : ∀ x : ℝ, Measurable fun ω : Om => Hs P ω.1 ω.2.2 x := fun x =>
    (measurable_Hs P).comp (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_const))
  have hq : ∀ n, Measurable (q n) := fun n => measurable_const.mul ((hHm _).sub (hHm _))
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩
  have hlim : ∀ ω : Om, Tendsto (fun n => q n ω) atTop (𝓝 (FisS P ρ ω / ρ)) := by
    intro ω
    have hd := (hasDerivAt_Hs P ω.1 ω.2.2 hρ).tendsto_slope_zero_right
    exact hd.comp ht
  have hm : Measurable fun ω => FisS P ρ ω / ρ :=
    measurable_of_tendsto_metrizable hq (tendsto_pi_nhds.2 hlim)
  have e : FisS P ρ = fun ω => ρ * (FisS P ρ ω / ρ) := by
    funext ω; rw [mul_div_cancel₀ _ hρ.ne']
  rw [e]; exact measurable_const.mul hm

/-- The averaged entropy `E H(Q_ρ | s)`. -/
def Hbar (P : ℂ →L[ℝ] E) (ρ : ℝ) : ℝ := ∫ ω, Hs P ω.1 ω.2.2 ρ ∂mS

theorem hasDerivAt_Hbar (P : ℂ →L[ℝ] E) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (Hbar P) ((∫ ω, FisS P ρ ω ∂mS) / ρ) ρ := by
  have hmeas : ∀ x : ℝ, Measurable fun ω : Om => Hs P ω.1 ω.2.2 x := fun x =>
    (measurable_Hs P).comp (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_const))
  have hball : ∀ x ∈ ball ρ (ρ / 2), ρ / 2 < x := fun x hx => by
    rw [mem_ball, Real.dist_eq, abs_lt] at hx; linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := mS) (x₀ := ρ)
    (F := fun x ω => Hs P ω.1 ω.2.2 x) (F' := fun x ω => FisS P x ω / x)
    (bound := fun _ => finrank ℝ E / (ρ / 2)) (ball_mem_nhds ρ (half_pos hρ))
    (Eventually.of_forall fun x => (hmeas x).aestronglyMeasurable)
    (integrable_Hs_r P hρ) ((measurable_FisS P hρ).div_const ρ).aestronglyMeasurable
    (Eventually.of_forall fun ω x hx => by
      have hx0 := hball x hx
      have hxp : 0 < x := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (FisS_nonneg P hxp ω) hxp.le)]
      calc FisS P x ω / x ≤ finrank ℝ E / x := div_le_div_of_nonneg_right (FisS_le P hxp ω) hxp.le
        _ ≤ finrank ℝ E / (ρ / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hx0.le)
    (integrable_const _)
    (Eventually.of_forall fun ω x hx => hasDerivAt_Hs P ω.1 ω.2.2 (by linarith [hball x hx]))
  rw [← integral_div]; exact h.2

theorem Hs_sub_le_log (P : ℂ →L[ℝ] E) (k : St) (y : ℝ) {r ρ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) :
    Hs P k y ρ - Hs P k y r ≤ finrank ℝ E * log (ρ / r) := by
  set g : ℝ → ℝ := fun t => Hs P k y t - finrank ℝ E * log t
  have hg : ∀ t, 0 < t → HasDerivAt g (fis (nuS P k y U01) t / t - finrank ℝ E * t⁻¹) t :=
    fun t ht => (hasDerivAt_Hs P k y ht).sub ((hasDerivAt_log ht.ne').const_mul _)
  have hanti : AntitoneOn g (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => fis (nuS P k y U01) t / t - finrank ℝ E * t⁻¹) (convex_Ioi 0)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ioi] at ht; exact (hg t ht).hasDerivWithinAt
    · rw [interior_Ioi] at ht
      have ht0 : 0 < t := ht
      have h := fis_le (adm_nuS P k y) ht0
      rw [probReal_univ, mul_one] at h
      rw [div_eq_mul_inv, sub_nonpos]
      exact mul_le_mul_of_nonneg_right h (inv_nonneg.2 ht0.le)
  have := hanti (mem_Ioi.2 hr) (mem_Ioi.2 (hr.trans_le hrρ)) hrρ
  simp only [g] at this
  rw [log_div (hr.trans_le hrρ).ne' hr.ne']
  linarith

theorem EL_sub_Bbar (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    finrank ℝ E * EL - Bbar P r = ∫ ω, (Hs P ω.1 ω.2.2 (ρS r ω) - Hs P ω.1 ω.2.2 r) ∂mS := by
  rw [integral_sub (integrable_Hs_ρS P hr) (integrable_Hs_r P hr)]; unfold Bbar; ring

/-- The increment of the averaged entropy over `[r, c r]` vanishes as `r → 0`. -/
theorem Hbar_incr_small (P : ℂ →L[ℝ] E)
    (hfis : Tendsto (fun ρ => ∫ ω, FisS P ρ ω ∂mS) (𝓝[>] 0) (𝓝 0)) {c : ℝ} (hc : 1 < c)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ r, 0 < r → r < δ → Hbar P (c * r) - Hbar P r < ε := by
  have hc0 : 0 < c := by linarith
  obtain ⟨δ1, hδ1, h1⟩ := Metric.tendsto_nhdsWithin_nhds.1 hfis (ε / c) (div_pos hε hc0)
  refine ⟨δ1 / c, div_pos hδ1 hc0, fun r hr hrδ => ?_⟩
  have hlt : r < c * r := by nlinarith
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (Hbar P)
    (fun ρ => (∫ ω, FisS P ρ ω ∂mS) / ρ) hlt
    (fun x hx => (hasDerivAt_Hbar P (hr.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hasDerivAt_Hbar P (hr.trans hx.1))
  have hξ0 : 0 < ξ := hr.trans hξ.1
  have hξδ : ξ < δ1 := by
    calc ξ < c * r := hξ.2
      _ < c * (δ1 / c) := by gcongr
      _ = δ1 := by field_simp
  have hfξ : (∫ ω, FisS P ξ ω ∂mS) < ε / c := by
    have := h1 (mem_Ioi.2 hξ0) (by rw [Real.dist_eq, sub_zero, abs_of_pos hξ0]; exact hξδ)
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hfnn : 0 ≤ ∫ ω, FisS P ξ ω ∂mS := integral_nonneg fun ω => FisS_nonneg P hξ0 ω
  have hd : Hbar P (c * r) - Hbar P r = (∫ ω, FisS P ξ ω ∂mS) / ξ * (c * r - r) := by
    rw [hξe, div_mul_cancel₀ _ (sub_pos.2 hlt).ne']
  rw [hd]
  have h2 : (c * r - r) / ξ ≤ c := by
    rw [div_le_iff₀ hξ0]; nlinarith [hξ.1]
  calc (∫ ω, FisS P ξ ω ∂mS) / ξ * (c * r - r) = (∫ ω, FisS P ξ ω ∂mS) * ((c * r - r) / ξ) := by ring
    _ ≤ (∫ ω, FisS P ξ ω ∂mS) * c := mul_le_mul_of_nonneg_left h2 hfnn
    _ < ε / c * c := mul_lt_mul_of_pos_right hfξ hc0
    _ = ε := by field_simp

theorem tendsto_int_log_small :
    Tendsto (fun n : ℕ => ∫ ω, {ω : Om | ω.2.2 < 1 / ((n : ℝ) + 1)}.indicator
      (fun ω => |log ω.2.2|) ω ∂mS) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ ω : Om, (0 : ℝ) ∂mS := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun ω => |log ω.2.2|) (fun n => ?_)
    integrable_log_y.abs (fun n => Eventually.of_forall fun ω => ?_) ?_
  · have hm : Measurable fun ω : Om => |log ω.2.2| :=
      continuous_abs.measurable.comp (Real.measurable_log.comp measurable_snd.snd)
    exact (hm.indicator (measurableSet_lt measurable_snd.snd measurable_const)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => abs_nonneg _) _)]
    exact indicator_le_self' (fun _ _ => abs_nonneg _) ω
  · filter_upwards [ae_U01] with ω ⟨_, hy⟩
    have hev : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ ω.2.2 := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hy.1)
      exact this
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    rw [indicator_of_notMem (by simp only [mem_ofPred_eq, not_lt]; exact hn)]

/-- **Sharpness**: if the averaged Fisher information vanishes at small noise, then
`B̄(r) → d·E L`. -/
theorem Bbar_tendsto (P : ℂ →L[ℝ] E)
    (hfis : Tendsto (fun ρ => ∫ ω, FisS P ρ ω ∂mS) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (Bbar P) (𝓝[>] 0) (𝓝 (finrank ℝ E * EL)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set d : ℝ := (finrank ℝ E : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  obtain ⟨n, hn⟩ := (tendsto_int_log_small.eventually
    (gt_mem_nhds (div_pos hε (by positivity : (0 : ℝ) < 2 * (3 / 2 * d + 1))))).exists
  set y0 : ℝ := 1 / ((n : ℝ) + 1)
  have hy0 : 0 < y0 := by positivity
  have hy01 : y0 ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  set c : ℝ := 2 * y0 ^ (-(3 / 2 : ℝ))
  have hc1 : 1 < c := by
    have : 1 ≤ y0 ^ (-(3 / 2 : ℝ)) := one_le_rpow_of_pos_of_le_one_of_nonpos hy0 hy01 (by norm_num)
    linarith
  obtain ⟨δ, hδ, hδh⟩ := Hbar_incr_small P hfis hc1 (half_pos hε)
  refine ⟨δ, hδ, fun {r} hr hrδ => ?_⟩
  have hr0 : 0 < r := hr
  rw [Real.dist_eq, sub_zero, abs_of_pos hr0] at hrδ
  set T : Om → ℝ := {ω : Om | ω.2.2 < y0}.indicator (fun ω => |log ω.2.2|)
  have hTi : Integrable T mS := integrable_log_y.abs.indicator
    (measurableSet_lt measurable_snd.snd measurable_const)
  have hcr : 0 < c * r := by positivity
  have hpt : ∀ᵐ ω ∂mS, Hs P ω.1 ω.2.2 (ρS r ω) - Hs P ω.1 ω.2.2 r ≤
      (Hs P ω.1 ω.2.2 (c * r) - Hs P ω.1 ω.2.2 r) + 3 / 2 * d * T ω := by
    filter_upwards [ae_U01] with ω ⟨_, hy⟩
    have hmono : Hs P ω.1 ω.2.2 r ≤ Hs P ω.1 ω.2.2 (c * r) :=
      ent_mono (adm_nuS P ω.1 ω.2.2) hr0 (by nlinarith)
    by_cases hyy : ω.2.2 < y0
    · have hT : T ω = |log ω.2.2| := indicator_of_mem (show ω ∈ {ω : Om | ω.2.2 < y0} from hyy) _
      have h := Hs_sub_le_log P ω.1 ω.2.2 hr0 (ρS_ge hr0 hy)
      have he : log (ρS r ω / r) = -(3 / 2) * log ω.2.2 := by
        unfold ρS; rw [mul_div_cancel_left₀ _ hr0.ne', log_rpow hy.1]
      rw [he] at h
      have hl : log ω.2.2 < 0 := log_neg hy.1 hy.2
      rw [hT, abs_of_neg hl]
      nlinarith
    · have hT : T ω = 0 := indicator_of_notMem (show ω ∉ {ω : Om | ω.2.2 < y0} from hyy) _
      have hle : ρS r ω ≤ c * r := by
        unfold ρS
        have : ω.2.2 ^ (-(3 / 2 : ℝ)) ≤ y0 ^ (-(3 / 2 : ℝ)) :=
          rpow_le_rpow_of_nonpos hy0 (not_lt.1 hyy) (by norm_num)
        have hp : 0 ≤ y0 ^ (-(3 / 2 : ℝ)) := (rpow_pos_of_pos hy0 _).le
        nlinarith
      have := ent_mono (adm_nuS P ω.1 ω.2.2) (hr0.trans_le (ρS_ge hr0 hy)) hle
      rw [hT]; unfold Hs at *; linarith
  have hlow : ∀ᵐ ω ∂mS, 0 ≤ Hs P ω.1 ω.2.2 (ρS r ω) - Hs P ω.1 ω.2.2 r := by
    filter_upwards [ae_U01] with ω ⟨_, hy⟩
    exact sub_nonneg.2 (ent_mono (adm_nuS P ω.1 ω.2.2) hr0 (ρS_ge hr0 hy))
  have hA : Integrable (fun ω : Om => Hs P ω.1 ω.2.2 (ρS r ω) - Hs P ω.1 ω.2.2 r) mS :=
    (integrable_Hs_ρS P hr0).sub (integrable_Hs_r P hr0)
  have hB1 : Integrable (fun ω : Om => Hs P ω.1 ω.2.2 (c * r) - Hs P ω.1 ω.2.2 r) mS :=
    (integrable_Hs_r P hcr).sub (integrable_Hs_r P hr0)
  have hB2 : Integrable (fun ω : Om => 3 / 2 * d * T ω) mS := hTi.const_mul _
  have hint : ∫ ω, (Hs P ω.1 ω.2.2 (ρS r ω) - Hs P ω.1 ω.2.2 r) ∂mS ≤
      ∫ ω, ((Hs P ω.1 ω.2.2 (c * r) - Hs P ω.1 ω.2.2 r) + 3 / 2 * d * T ω) ∂mS :=
    integral_mono_ae hA (hB1.add hB2) hpt
  rw [integral_add hB1 hB2,
    integral_sub (integrable_Hs_r P hcr) (integrable_Hs_r P hr0), integral_const_mul,
    ← EL_sub_Bbar P hr0] at hint
  have hnn : 0 ≤ finrank ℝ E * EL - Bbar P r := by
    rw [EL_sub_Bbar P hr0]; exact integral_nonneg_of_ae hlow
  have h1 := hδh r hr0 hrδ
  unfold Hbar at h1
  have h2 : 3 / 2 * d * ∫ ω, T ω ∂mS ≤ 3 / 2 * d * (ε / (2 * (3 / 2 * d + 1))) :=
    mul_le_mul_of_nonneg_left hn.le (by positivity)
  have h3 : 3 / 2 * d * (ε / (2 * (3 / 2 * d + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end RiemannCurve
