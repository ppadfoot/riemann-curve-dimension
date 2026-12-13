import RiemannCurve.Heat

/-! # Gaussian mixtures

For a finite measure `ν` on `E` put `mix ν r z = ∫ gk r (z - c) dν(c)` (the density of `V + rZ`
when `V ∼ ν`).  Bounds, derivatives in `z` and `r`, and the heat equation. -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

section Kernel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem mul_exp_neg_sq_le {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    t * exp (-t ^ 2 / (2 * r ^ 2)) ≤ r := by
  have h1 : t / r ≤ exp (t ^ 2 / (2 * r ^ 2)) := by
    have := add_one_le_exp (t ^ 2 / (2 * r ^ 2))
    have h2 : t / r ≤ t ^ 2 / (2 * r ^ 2) + 1 := by
      rw [div_add_one (by positivity), div_le_div_iff₀ hr (by positivity)]
      nlinarith [sq_nonneg (t - r)]
    linarith
  rw [div_le_iff₀ hr] at h1
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith

theorem sq_mul_exp_neg_sq_le {r t : ℝ} (hr : 0 < r) :
    t ^ 2 * exp (-t ^ 2 / (2 * r ^ 2)) ≤ 2 * r ^ 2 := by
  have h1 : t ^ 2 / (2 * r ^ 2) ≤ exp (t ^ 2 / (2 * r ^ 2)) := by
    have := add_one_le_exp (t ^ 2 / (2 * r ^ 2)); linarith
  rw [div_le_iff₀ (by positivity)] at h1
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith

theorem norm_gkD_le {r : ℝ} (hr : 0 < r) (w : E) : ‖gkD r w‖ ≤ gc E r / r := by
  have h := mul_exp_neg_sq_le hr (norm_nonneg w)
  calc ‖gkD r w‖ = gk r w / r ^ 2 * ‖w‖ := by
        rw [gkD, norm_smul, innerSL_apply_norm, norm_neg, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (gk_pos hr.ne' w).le (by positivity))]
    _ = gc E r * (‖w‖ * exp (-‖w‖ ^ 2 / (2 * r ^ 2))) / r ^ 2 := by rw [gk]; ring
    _ ≤ gc E r * r / r ^ 2 := by have := gc_pos (E := E) hr.ne'; gcongr
    _ = gc E r / r := by field_simp

/-- The second derivative operator of `gk` in direction `v`. -/
def gkDD (r : ℝ) (v z : E) : E →L[ℝ] ℝ :=
  (-(⟪z, v⟫ / r ^ 2)) • gkD r z + (-(gk r z / r ^ 2)) • innerSL ℝ v

theorem norm_gkDD_le {r : ℝ} (hr : 0 < r) (v z : E) :
    ‖gkDD r v z‖ ≤ 3 * gc E r / r ^ 2 * ‖v‖ := by
  have hg := gk_pos hr.ne' z
  have h2 := sq_mul_exp_neg_sq_le hr (t := ‖z‖)
  have hc := gc_pos (E := E) hr.ne'
  have hD : ‖gkD r z‖ ≤ gk r z / r ^ 2 * ‖z‖ := by
    rw [gkD, norm_smul, innerSL_apply_norm, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hg.le (by positivity))]
  calc ‖gkDD r v z‖ ≤ |⟪z, v⟫| / r ^ 2 * ‖gkD r z‖ + gk r z / r ^ 2 * ‖v‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < r ^ 2)]
        · rw [norm_smul, innerSL_apply_norm, norm_neg, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg hg.le (by positivity))]
    _ ≤ ‖z‖ * ‖v‖ / r ^ 2 * (gk r z / r ^ 2 * ‖z‖) + gk r z / r ^ 2 * ‖v‖ := by
        gcongr
        · exact abs_real_inner_le_norm z v
    _ = ‖v‖ / r ^ 4 * (gc E r * (‖z‖ ^ 2 * exp (-‖z‖ ^ 2 / (2 * r ^ 2)))) +
          gk r z / r ^ 2 * ‖v‖ := by rw [gk]; field_simp
    _ ≤ ‖v‖ / r ^ 4 * (gc E r * (2 * r ^ 2)) + gc E r / r ^ 2 * ‖v‖ := by
        gcongr
        exact gk_le hr.ne' z
    _ = 3 * gc E r / r ^ 2 * ‖v‖ := by field_simp; ring

theorem hasFDerivAt_gkD' (r : ℝ) (v z : E) : HasFDerivAt (fun z => gkD r z v) (gkDD r v z) z :=
  hasFDerivAt_gkD r v z

theorem gkDD_self (r : ℝ) (v z : E) :
    gkDD r v z v = gk r z * (⟪z, v⟫ ^ 2 / r ^ 4 - ‖v‖ ^ 2 / r ^ 2) := gkDD_apply r v z

end Kernel

section Mix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem continuous_gk {r : ℝ} : Continuous fun z : E => gk r z := by
  unfold gk; fun_prop

/-- The Gaussian mixture `∫ gk r (z - c) dν(c)`. -/
def mix (ν : Measure E) (r : ℝ) (z : E) : ℝ := ∫ c, gk r (z - c) ∂ν

/-- Its gradient `∫ D gk(z - c) dν(c)`. -/
def mixD (ν : Measure E) (r : ℝ) (z : E) : E →L[ℝ] ℝ := ∫ c, gkD r (z - c) ∂ν

theorem continuous_gkD (r : ℝ) : Continuous fun z : E => gkD r z := by
  unfold gkD gk; fun_prop

theorem integrable_gk_shift (ν : Measure E) [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r) (z : E) :
    Integrable (fun c => gk r (z - c)) ν :=
  Integrable.of_bound (continuous_gk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (gc E r) (Eventually.of_forall fun c => by
      rw [Real.norm_eq_abs, abs_of_pos (gk_pos hr.ne' _)]; exact gk_le hr.ne' _)

theorem mix_nonneg (ν : Measure E) {r : ℝ} (hr : 0 < r) (z : E) : 0 ≤ mix ν r z :=
  integral_nonneg fun c => (gk_pos hr.ne' _).le

theorem mix_pos (ν : Measure E) [IsFiniteMeasure ν] [NeZero ν] {r : ℝ} (hr : 0 < r) (z : E) :
    0 < mix ν r z := by
  unfold mix
  rw [integral_pos_iff_support_of_nonneg (fun c => (gk_pos hr.ne' _).le)
    (integrable_gk_shift ν hr z)]
  have : Function.support (fun c => gk r (z - c)) = Set.univ :=
    Set.eq_univ_of_forall fun c => (gk_pos hr.ne' _).ne'
  rw [this]; exact Measure.measure_univ_pos.2 (NeZero.ne ν)

theorem mix_le (ν : Measure E) [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r) (z : E) :
    mix ν r z ≤ gc E r * ν.real Set.univ := by
  unfold mix
  calc ∫ c, gk r (z - c) ∂ν ≤ ∫ _c, gc E r ∂ν :=
        integral_mono (integrable_gk_shift ν hr z) (integrable_const _) fun c => gk_le hr.ne' _
    _ = gc E r * ν.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]

theorem hasFDerivAt_mix (ν : Measure E) [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r) (z : E) :
    HasFDerivAt (mix ν r) (mixD ν r z) z := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => gc E r / r)
    (F' := fun z c => gkD r (z - c)) Filter.univ_mem
    (Eventually.of_forall fun z => (integrable_gk_shift ν hr z).aestronglyMeasurable)
    (integrable_gk_shift ν hr z)
    ((continuous_gkD r).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun c z _ => norm_gkD_le hr _) (integrable_const _)
    (Eventually.of_forall fun c z _ => ?_)
  have h := (hasFDerivAt_gk r (z - c)).comp z ((hasFDerivAt_id z).sub_const c)
  exact h.congr_fderiv (ContinuousLinearMap.comp_id _)

theorem mixD_apply (ν : Measure E) [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r) (z v : E) :
    mixD ν r z v = ∫ c, gkD r (z - c) v ∂ν := by
  unfold mixD
  exact ContinuousLinearMap.integral_apply (Integrable.of_bound (f := fun c => gkD r (z - c))
    ((continuous_gkD r).comp (continuous_const.sub continuous_id)).aestronglyMeasurable (gc E r / r)
    (Eventually.of_forall fun c => norm_gkD_le hr _)) v

/-- The second derivative of the mixture in direction `v`. -/
def mixDD (ν : Measure E) (r : ℝ) (v z : E) : E →L[ℝ] ℝ := ∫ c, gkDD r v (z - c) ∂ν

theorem continuous_gkDD (r : ℝ) (v : E) : Continuous fun z : E => gkDD r v z := by
  unfold gkDD gkD gk; fun_prop

theorem hasFDerivAt_mixD (ν : Measure E) [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r) (v z : E) :
    HasFDerivAt (fun z => mixD ν r z v) (mixDD ν r v z) z := by
  have e : (fun z => mixD ν r z v) = fun z => ∫ c, gkD r (z - c) v ∂ν :=
    funext fun z => mixD_apply ν hr z v
  rw [e]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => 3 * gc E r / r ^ 2 * ‖v‖)
    (F' := fun z c => gkDD r v (z - c)) Filter.univ_mem
    (Eventually.of_forall fun z => (((continuous_gkD r).clm_apply continuous_const).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
    ((continuous_gkDD r v).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun c z _ => norm_gkDD_le hr _ _) (integrable_const _)
    (Eventually.of_forall fun c z _ => ?_)
  · refine Integrable.of_bound (((continuous_gkD r).clm_apply continuous_const).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable (gc E r / r * ‖v‖)
      (Eventually.of_forall fun c => ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact norm_gkD_le hr _)
  · have h := (hasFDerivAt_gkD' r v (z - c)).comp z ((hasFDerivAt_id z).sub_const c)
    exact h.congr_fderiv (ContinuousLinearMap.comp_id _)

theorem mixDD_apply (ν : Measure E) [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r) (v z : E) :
    mixDD ν r v z v = ∫ c, gk r (z - c) * (⟪z - c, v⟫ ^ 2 / r ^ 4 - ‖v‖ ^ 2 / r ^ 2) ∂ν := by
  unfold mixDD
  rw [ContinuousLinearMap.integral_apply (Integrable.of_bound (f := fun c => gkDD r v (z - c))
    ((continuous_gkDD r v).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (3 * gc E r / r ^ 2 * ‖v‖) (Eventually.of_forall fun c => norm_gkDD_le hr _ _)) v]
  simp only [gkDD_self]

/-! ### Gaussian envelopes -/

theorem integrable_genv {b : ℝ} (hb : 0 < b) : Integrable (fun z : E => exp (-b * ‖z‖ ^ 2)) := by
  by_contra h
  have h1 := integral_undef h
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb] at h1
  exact (rpow_pos_of_pos (div_pos pi_pos hb) _).ne' h1

theorem poly_le_genv (n : ℕ) {b : ℝ} (hb : 0 < b) : ∃ C, 0 ≤ C ∧ ∀ t : ℝ,
    (1 + t ^ 2) ^ n * exp (-b * t ^ 2) ≤ C * exp (-(b / 2) * t ^ 2) := by
  refine ⟨n.factorial * (2 / b) ^ n * exp (b / 2), by positivity, fun t => ?_⟩
  have h1 := pow_div_factorial_le_exp (x := b / 2 * (1 + t ^ 2)) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hf, mul_pow] at h1
  have h2 : (1 + t ^ 2) ^ n ≤ n.factorial * (2 / b) ^ n * exp (b / 2 * (1 + t ^ 2)) := by
    have hb2 : (b / 2) ^ n * (2 / b) ^ n = 1 := by
      rw [← mul_pow]; rw [show b / 2 * (2 / b) = 1 by field_simp]; simp
    calc (1 + t ^ 2) ^ n = ((b / 2) ^ n * (1 + t ^ 2) ^ n) * (2 / b) ^ n := by
          rw [show (b / 2) ^ n * (1 + t ^ 2) ^ n * (2 / b) ^ n =
            (1 + t ^ 2) ^ n * ((b / 2) ^ n * (2 / b) ^ n) by ring, hb2, mul_one]
      _ ≤ (exp (b / 2 * (1 + t ^ 2)) * n.factorial) * (2 / b) ^ n := by gcongr
      _ = _ := by ring
  calc (1 + t ^ 2) ^ n * exp (-b * t ^ 2)
      ≤ n.factorial * (2 / b) ^ n * exp (b / 2 * (1 + t ^ 2)) * exp (-b * t ^ 2) := by gcongr
    _ = n.factorial * (2 / b) ^ n * exp (b / 2) * exp (-(b / 2) * t ^ 2) := by
        rw [mul_assoc, ← exp_add, mul_assoc _ (exp (b / 2)), ← exp_add]; congr 2; ring

/-- `‖z‖² ≤ 2‖z - c‖² + 2‖c‖²`. -/
theorem norm_sq_le_two (z c : E) : ‖z‖ ^ 2 ≤ 2 * ‖z - c‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  have h := norm_le_norm_sub_add z c
  have h2 : ‖z‖ ^ 2 ≤ (‖z - c‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖z - c‖ - ‖c‖)]

theorem norm_sub_sq_le_two (z c : E) : ‖z - c‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  have h := norm_sub_le z c
  have h2 : ‖z - c‖ ^ 2 ≤ (‖z‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖z‖ - ‖c‖)]

/-- Gaussian tail of the shifted kernel. -/
theorem gk_shift_le {r R : ℝ} (hr : 0 < r) {z c : E} (hc : ‖c‖ ≤ R) :
    gk r (z - c) ≤ gc E r * exp (R ^ 2 / (2 * r ^ 2)) * exp (-(1 / (4 * r ^ 2)) * ‖z‖ ^ 2) := by
  unfold gk
  rw [mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (gc_pos hr.ne').le
  have h1 := norm_sq_le_two z c
  have h2 : ‖c‖ ^ 2 ≤ R ^ 2 := by have := norm_nonneg c; nlinarith
  have key : -‖z - c‖ ^ 2 / (2 * r ^ 2) - (R ^ 2 / (2 * r ^ 2) + -(1 / (4 * r ^ 2)) * ‖z‖ ^ 2) =
      -((2 * ‖z - c‖ ^ 2 + 2 * R ^ 2 - ‖z‖ ^ 2) / (4 * r ^ 2)) := by field_simp; ring
  have : 0 ≤ (2 * ‖z - c‖ ^ 2 + 2 * R ^ 2 - ‖z‖ ^ 2) / (4 * r ^ 2) :=
    div_nonneg (by nlinarith) (by positivity)
  linarith

theorem gk_shift_ge {r R : ℝ} (hr : 0 < r) {z c : E} (hc : ‖c‖ ≤ R) :
    gc E r * exp (-(‖z‖ ^ 2 + R ^ 2) / r ^ 2) ≤ gk r (z - c) := by
  unfold gk
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (gc_pos hr.ne').le
  have h1 := norm_sub_sq_le_two z c
  have h2 : ‖c‖ ^ 2 ≤ R ^ 2 := by have := norm_nonneg c; nlinarith
  have key : -‖z - c‖ ^ 2 / (2 * r ^ 2) - -(‖z‖ ^ 2 + R ^ 2) / r ^ 2 =
      (2 * ‖z‖ ^ 2 + 2 * R ^ 2 - ‖z - c‖ ^ 2) / (2 * r ^ 2) := by field_simp; ring
  have : 0 ≤ (2 * ‖z‖ ^ 2 + 2 * R ^ 2 - ‖z - c‖ ^ 2) / (2 * r ^ 2) :=
    div_nonneg (by nlinarith) (by positivity)
  linarith

/-! ### Mixtures of measures with bounded support -/

/-- Finite nonzero measures supported in the closed ball of radius `R`. -/
structure Adm (ν : Measure E) (R : ℝ) : Prop where
  fin : IsFiniteMeasure ν
  ne : ν ≠ 0
  supp : ∀ᵐ c ∂ν, ‖c‖ ≤ R

theorem Adm.R_nonneg {ν : Measure E} {R : ℝ} (h : Adm ν R) : 0 ≤ R := by
  have hne : (ae ν).NeBot := ae_neBot.2 h.ne
  obtain ⟨c, hc⟩ := h.supp.exists
  exact (norm_nonneg c).trans hc

theorem Adm.real_pos {ν : Measure E} {R : ℝ} (h : Adm ν R) : 0 < ν.real Set.univ := by
  have := h.fin
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  exact ⟨Measure.measure_univ_pos.2 h.ne, measure_lt_top _ _⟩

theorem mix_le_env {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r : ℝ} (hr : 0 < r) (z : E) :
    mix ν r z ≤ ν.real Set.univ * (gc E r * exp (R ^ 2 / (2 * r ^ 2))) *
      exp (-(1 / (4 * r ^ 2)) * ‖z‖ ^ 2) := by
  have := hν.fin
  unfold mix
  calc ∫ c, gk r (z - c) ∂ν ≤ ∫ _c, gc E r * exp (R ^ 2 / (2 * r ^ 2)) *
        exp (-(1 / (4 * r ^ 2)) * ‖z‖ ^ 2) ∂ν :=
        integral_mono_ae (integrable_gk_shift ν hr z) (integrable_const _)
          (by filter_upwards [hν.supp] with c hc using gk_shift_le hr hc)
    _ = _ := by rw [integral_const, smul_eq_mul]; ring

theorem mix_ge {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r : ℝ} (hr : 0 < r) (z : E) :
    ν.real Set.univ * (gc E r * exp (-(‖z‖ ^ 2 + R ^ 2) / r ^ 2)) ≤ mix ν r z := by
  have := hν.fin
  unfold mix
  calc ν.real Set.univ * (gc E r * exp (-(‖z‖ ^ 2 + R ^ 2) / r ^ 2))
      = ∫ _c, gc E r * exp (-(‖z‖ ^ 2 + R ^ 2) / r ^ 2) ∂ν := by rw [integral_const, smul_eq_mul]
    _ ≤ ∫ c, gk r (z - c) ∂ν :=
        integral_mono_ae (integrable_const _) (integrable_gk_shift ν hr z)
          (by filter_upwards [hν.supp] with c hc using gk_shift_ge hr hc)

theorem abs_gkD_apply_le {r : ℝ} (hr : 0 < r) (w v : E) :
    |gkD r w v| ≤ gk r w * (‖w‖ * ‖v‖ / r ^ 2) := by
  rw [gkD_apply, abs_mul, abs_neg, abs_div, abs_of_pos (gk_pos hr.ne' w),
    abs_of_pos (by positivity : 0 < r ^ 2)]
  have := abs_real_inner_le_norm w v
  have hg := gk_pos hr.ne' w
  calc gk r w / r ^ 2 * |⟪w, v⟫| ≤ gk r w / r ^ 2 * (‖w‖ * ‖v‖) := by gcongr
    _ = _ := by ring

theorem abs_mixD_le {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r : ℝ} (hr : 0 < r) (z v : E) :
    |mixD ν r z v| ≤ (‖z‖ + R) * ‖v‖ / r ^ 2 * mix ν r z := by
  have := hν.fin
  rw [mixD_apply ν hr, mix, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae ?_ ?_ ?_)
  · exact (Integrable.of_bound (((continuous_gkD r).clm_apply continuous_const).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable (gc E r / r * ‖v‖)
      (Eventually.of_forall fun c => (ContinuousLinearMap.le_opNorm _ _).trans
        (by gcongr; exact norm_gkD_le hr _))).abs
  · exact (integrable_gk_shift ν hr z).const_mul _
  · filter_upwards [hν.supp] with c hc
    refine (abs_gkD_apply_le hr _ _).trans ?_
    have h1 : ‖z - c‖ ≤ ‖z‖ + R := (norm_sub_le z c).trans (by linarith)
    have hg := gk_pos hr.ne' (z - c)
    calc gk r (z - c) * (‖z - c‖ * ‖v‖ / r ^ 2) ≤ gk r (z - c) * ((‖z‖ + R) * ‖v‖ / r ^ 2) := by
          gcongr
      _ = _ := by ring

theorem abs_gkDD_self_le {r : ℝ} (hr : 0 < r) (w v : E) :
    |gk r w * (⟪w, v⟫ ^ 2 / r ^ 4 - ‖v‖ ^ 2 / r ^ 2)| ≤
      gk r w * (‖w‖ ^ 2 * ‖v‖ ^ 2 / r ^ 4 + ‖v‖ ^ 2 / r ^ 2) := by
  rw [abs_mul, abs_of_pos (gk_pos hr.ne' w)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) (gk_pos hr.ne' w).le
  · rw [abs_div, abs_of_pos (by positivity : 0 < r ^ 4), abs_of_nonneg (sq_nonneg _)]
    gcongr
    have := abs_real_inner_le_norm w v
    calc ⟪w, v⟫ ^ 2 = |⟪w, v⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖w‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = ‖w‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _
  · rw [abs_div, abs_of_pos (by positivity : 0 < r ^ 2), abs_of_nonneg (sq_nonneg _)]

theorem abs_mixDD_le {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r : ℝ} (hr : 0 < r) (z v : E) :
    |mixDD ν r v z v| ≤ ((‖z‖ + R) ^ 2 * ‖v‖ ^ 2 / r ^ 4 + ‖v‖ ^ 2 / r ^ 2) * mix ν r z := by
  have := hν.fin
  rw [mixDD_apply ν hr, mix, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae ?_ ?_ ?_)
  · refine Integrable.abs (Integrable.of_bound ?_ (3 * gc E r / r ^ 2 * ‖v‖ * ‖v‖)
      (Eventually.of_forall fun c => ?_))
    · unfold gk; fun_prop
    · rw [← gkDD_self]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact norm_gkDD_le hr _ _)
  · exact (integrable_gk_shift ν hr z).const_mul _
  · filter_upwards [hν.supp] with c hc
    refine (abs_gkDD_self_le hr _ _).trans ?_
    have h1 : ‖z - c‖ ≤ ‖z‖ + R := (norm_sub_le z c).trans (by linarith)
    have h1' : ‖z - c‖ ^ 2 ≤ (‖z‖ + R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hg := gk_pos hr.ne' (z - c)
    calc gk r (z - c) * (‖z - c‖ ^ 2 * ‖v‖ ^ 2 / r ^ 4 + ‖v‖ ^ 2 / r ^ 2)
        ≤ gk r (z - c) * ((‖z‖ + R) ^ 2 * ‖v‖ ^ 2 / r ^ 4 + ‖v‖ ^ 2 / r ^ 2) := by gcongr
      _ = _ := by ring

/-! ### The derivative in `r` and the heat equation -/

def mixR (ν : Measure E) (r : ℝ) (z : E) : ℝ :=
  ∫ c, gk r (z - c) * (‖z - c‖ ^ 2 / r ^ 3 - finrank ℝ E / r) ∂ν

theorem gc_anti {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') : gc E r' ≤ gc E r := by
  unfold gc
  refine rpow_le_rpow_of_nonpos (by have := pi_pos; positivity) (by gcongr) ?_
  have : (0 : ℝ) ≤ finrank ℝ E := by positivity
  linarith

theorem abs_gk_r_le {r : ℝ} (hr : 0 < r) (w : E) :
    |gk r w * (‖w‖ ^ 2 / r ^ 3 - finrank ℝ E / r)| ≤ gc E r * (2 + finrank ℝ E) / r := by
  have hg := gk_pos hr.ne' w
  have h2 := sq_mul_exp_neg_sq_le hr (t := ‖w‖)
  rw [abs_mul, abs_of_pos hg]
  have hd : (0 : ℝ) ≤ finrank ℝ E := by positivity
  calc gk r w * |‖w‖ ^ 2 / r ^ 3 - finrank ℝ E / r|
      ≤ gk r w * (‖w‖ ^ 2 / r ^ 3 + finrank ℝ E / r) := by
        gcongr
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    _ = gc E r * (‖w‖ ^ 2 * exp (-‖w‖ ^ 2 / (2 * r ^ 2))) / r ^ 3 + gk r w * (finrank ℝ E / r) := by
        rw [gk]; ring
    _ ≤ gc E r * (2 * r ^ 2) / r ^ 3 + gc E r * (finrank ℝ E / r) := by
        have := gc_pos (E := E) hr.ne'
        gcongr
        exact gk_le hr.ne' w
    _ = gc E r * (2 + finrank ℝ E) / r := by field_simp

theorem hasDerivAt_mix_r (ν : Measure E) [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r) (z : E) :
    HasDerivAt (fun r => mix ν r z) (mixR ν r z) r := by
  have hr2 : 0 < r / 2 := by linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r c => gk r (z - c)) (F' := fun r c => gk r (z - c) * (‖z - c‖ ^ 2 / r ^ 3 -
      finrank ℝ E / r)) (bound := fun _ => gc E (r / 2) * (2 + finrank ℝ E) / (r / 2))
    (Ioo_mem_nhds (by linarith : r / 2 < r) (by linarith : r < 2 * r))
    (Eventually.of_forall fun r => (continuous_gk.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (integrable_gk_shift ν hr z) ?_ ?_ (integrable_const _) ?_).2
  · exact (by unfold gk; fun_prop : Continuous fun c : E => gk r (z - c) *
      (‖z - c‖ ^ 2 / r ^ 3 - finrank ℝ E / r)).aestronglyMeasurable
  · refine Eventually.of_forall fun c r' hr' => ?_
    have hr'0 : 0 < r' := hr2.trans hr'.1
    rw [Real.norm_eq_abs]
    refine (abs_gk_r_le hr'0 _).trans ?_
    have h1 := gc_anti (E := E) hr2 hr'.1.le
    have hd : (0 : ℝ) ≤ 2 + finrank ℝ E := by positivity
    calc gc E r' * (2 + finrank ℝ E) / r' ≤ gc E (r / 2) * (2 + finrank ℝ E) / r' := by
          gcongr
      _ ≤ gc E (r / 2) * (2 + finrank ℝ E) / (r / 2) := by
          have := gc_pos (E := E) hr2.ne'
          gcongr; exact hr'.1.le
  · exact Eventually.of_forall fun c r' hr' => hasDerivAt_gk_r (hr2.trans hr'.1) (z - c)

theorem gk_mul_sq_le {r : ℝ} (hr : 0 < r) (w : E) : gk r w * ‖w‖ ^ 2 ≤ 2 * gc E r * r ^ 2 := by
  have h2 := sq_mul_exp_neg_sq_le hr (t := ‖w‖)
  have := gc_pos (E := E) hr.ne'
  calc gk r w * ‖w‖ ^ 2 = gc E r * (‖w‖ ^ 2 * exp (-‖w‖ ^ 2 / (2 * r ^ 2))) := by rw [gk]; ring
    _ ≤ gc E r * (2 * r ^ 2) := by gcongr
    _ = _ := by ring

theorem abs_gkDD_unit_le {r : ℝ} (hr : 0 < r) (w v : E) (hv : ‖v‖ = 1) :
    |gk r w * (⟪w, v⟫ ^ 2 / r ^ 4 - ‖v‖ ^ 2 / r ^ 2)| ≤ 3 * gc E r / r ^ 2 := by
  refine (abs_gkDD_self_le hr _ _).trans ?_
  rw [hv, one_pow, mul_one]
  have h1 := gk_mul_sq_le hr w
  have h2 := gk_le hr.ne' w
  have hr4 : 0 < r ^ 4 := by positivity
  calc gk r w * (‖w‖ ^ 2 / r ^ 4 + 1 / r ^ 2) = gk r w * ‖w‖ ^ 2 / r ^ 4 + gk r w / r ^ 2 := by ring
    _ ≤ 2 * gc E r * r ^ 2 / r ^ 4 + gc E r / r ^ 2 := by gcongr
    _ = 3 * gc E r / r ^ 2 := by field_simp; ring

/-- **Heat equation for mixtures.** -/
theorem mixR_eq (ν : Measure E) [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r) (z : E) :
    mixR ν r z = r * ∑ i, mixDD ν r (stdOrthonormalBasis ℝ E i) z (stdOrthonormalBasis ℝ E i) := by
  simp only [mixR, mixDD_apply ν hr]
  have hint : ∀ i, Integrable (fun c => gk r (z - c) * (⟪z - c, stdOrthonormalBasis ℝ E i⟫ ^ 2 /
      r ^ 4 - ‖stdOrthonormalBasis ℝ E i‖ ^ 2 / r ^ 2)) ν := fun i => by
    refine Integrable.of_bound (by unfold gk; fun_prop) (3 * gc E r / r ^ 2)
      (Eventually.of_forall fun c => ?_)
    rw [Real.norm_eq_abs]
    exact abs_gkDD_unit_le hr _ _ ((stdOrthonormalBasis ℝ E).orthonormal.1 i)
  rw [← integral_finsetSum _ fun i _ => hint i, ← integral_const_mul]
  congr 1; funext c
  rw [heat_eq hr (z - c)]

end Mix
end RiemannCurve
