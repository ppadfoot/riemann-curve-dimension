import RiemannCurve.Noise4

/-! # The noise estimate, part 5: signed noisy expectations as kernel integrals -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem integral_mS_eq {F : Om → ℝ} (hF : Integrable F mS) :
    ∫ ω, F ω ∂mS = (Fintype.card St : ℝ)⁻¹ * ∑ k, ∫ q, F (k, q) ∂nu := by
  unfold mS
  rw [integral_prod _ hF, integral_unifSt]

theorem integrable_mS_slice {F : Om → ℝ} (hF : Integrable F mS) (k : St) :
    Integrable (fun q => F (k, q)) nu := by
  have hc : unifSt {k} ≠ 0 := by simp [unifSt]
  have := (integrable_prod_iff (by exact hF.aestronglyMeasurable)).1 hF
  have h1 := this.1
  rw [ae_iff] at h1
  by_contra hk
  exact hc (measure_mono_null (fun k' hk' => by
    simp only [mem_singleton_iff] at hk'; subst hk'; exact hk) h1)

theorem one_add_norm_pow_le (v w : E) (p : ℕ) :
    (1 + ‖v + w‖) ^ p ≤ (2 * (1 + ‖v‖)) ^ p * (1 + ‖w‖ ^ 2) ^ p := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ p
  have h1 : ‖v + w‖ ≤ ‖v‖ + ‖w‖ := norm_add_le _ _
  have h2 : ‖w‖ ≤ 1 + ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖w‖ - 1), norm_nonneg w]
  have h3 : 0 ≤ ‖v‖ := norm_nonneg _
  have h4 : 0 ≤ ‖w‖ := norm_nonneg _
  nlinarith [mul_nonneg h3 (sq_nonneg ‖w‖)]

/-- Gaussian integrals of polynomially bounded functions, uniformly in a bounded shift. -/
def Kpoly (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (r R : ℝ) (p : ℕ) : ℝ :=
  (2 * (1 + R)) ^ p * ∫ w : E, gk r w * (1 + ‖w‖ ^ 2) ^ p

theorem integrable_gk_poly2 {r : ℝ} (hr : 0 < r) (p : ℕ) :
    Integrable fun w : E => gk r w * (1 + ‖w‖ ^ 2) ^ p := by
  refine integrable_of_env ((measurable_gk r).mul ((measurable_const.add
    (measurable_norm.pow_const 2)).pow_const p)).aestronglyMeasurable
    (C := gc E r) (b := 1 / (2 * r ^ 2)) (by positivity) p fun w => ?_
  rw [abs_mul, abs_of_pos (gk_pos hr.ne' w), abs_of_nonneg (by positivity)]
  have h2 : gk r w = gc E r * exp (-(1 / (2 * r ^ 2)) * ‖w‖ ^ 2) := by
    unfold gk; congr 2; ring
  rw [h2]; apply le_of_eq; ring

theorem integrable_gk_poly_shift {r : ℝ} (hr : 0 < r) (v : E) (p : ℕ) :
    Integrable fun z : E => gk r (z - v) * (1 + ‖z‖) ^ p := by
  have h := ((integrable_gk_poly2 (E := E) hr p).const_mul ((2 * (1 + ‖v‖)) ^ p)).comp_sub_right v
  refine h.mono' (((measurable_gk r).comp (measurable_id.sub measurable_const)).mul
    ((measurable_const.add measurable_norm).pow_const p)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gk_pos hr.ne' _), abs_of_nonneg (by positivity)]
  have := one_add_norm_pow_le v (z - v) p
  rw [add_sub_cancel] at this
  calc gk r (z - v) * (1 + ‖z‖) ^ p ≤ gk r (z - v) * ((2 * (1 + ‖v‖)) ^ p * (1 + ‖z - v‖ ^ 2) ^ p) :=
        mul_le_mul_of_nonneg_left this (gk_pos hr.ne' _).le
    _ = _ := by ring

theorem integral_gk_poly_shift_le {r : ℝ} (hr : 0 < r) {v : E} {R : ℝ} (hv : ‖v‖ ≤ R) (p : ℕ) :
    ∫ z, gk r (z - v) * (1 + ‖z‖) ^ p ≤ Kpoly E r R p := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hv
  have h := ((integrable_gk_poly2 (E := E) hr p).const_mul ((2 * (1 + R)) ^ p)).comp_sub_right v
  calc ∫ z, gk r (z - v) * (1 + ‖z‖) ^ p
      ≤ ∫ z, (2 * (1 + R)) ^ p * (gk r (z - v) * (1 + ‖z - v‖ ^ 2) ^ p) := by
        refine integral_mono (integrable_gk_poly_shift hr v p) h fun z => ?_
        have := one_add_norm_pow_le v (z - v) p
        rw [add_sub_cancel] at this
        have h2 : (2 * (1 + ‖v‖)) ^ p ≤ (2 * (1 + R)) ^ p :=
          pow_le_pow_left₀ (by positivity) (by linarith) p
        have hg := (gk_pos hr.ne' (z - v)).le
        calc gk r (z - v) * (1 + ‖z‖) ^ p ≤ gk r (z - v) * ((2 * (1 + ‖v‖)) ^ p * (1 + ‖z - v‖ ^ 2) ^ p) :=
              mul_le_mul_of_nonneg_left this hg
          _ ≤ gk r (z - v) * ((2 * (1 + R)) ^ p * (1 + ‖z - v‖ ^ 2) ^ p) := by gcongr
          _ = _ := by ring
    _ = Kpoly E r R p := by
        rw [integral_const_mul, integral_sub_right_eq_self (fun w => gk r w * (1 + ‖w‖ ^ 2) ^ p) v]
        rfl

/-- The measure on `(y, (x, z))` used for kernel integrals. -/
def mu3 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : Measure (ℝ × ℝ × E) :=
  (volume.restrict U01).prod ((volume.restrict U01).prod volume)

theorem mu3_slices (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {Φ : ℝ × ℝ × E → ℝ}
    (hΦm : Measurable Φ) {C : ℝ} {p : ℕ}
    (hΦ : ∀ y ∈ U01, ∀ x ∈ U01, ∀ z, |Φ (y, x, z)| ≤ Kn P k r y x z * (C * (1 + ‖z‖) ^ p)) :
    Integrable Φ (mu3 E) ∧ (∀ y ∈ U01, Integrable (fun w : ℝ × E => Φ (y, w)) ((volume.restrict U01).prod volume)) ∧
      (∀ y ∈ U01, ∀ x ∈ U01, Integrable fun z => Φ (y, x, z)) := by
  have hRb : 0 ≤ Rb P := (norm_nonneg _).trans (norm_Vf_le P k 0 0)
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set B := 1 / Real.log 2 * |C| * Kpoly E r (Rb P) p
  have hinner : ∀ y ∈ U01, ∀ x ∈ U01, Integrable (fun z => Φ (y, x, z)) ∧
      ∫ z, ‖Φ (y, x, z)‖ ≤ B := by
    intro y hy x hx
    have hg := integrable_gk_poly_shift (E := E) hr (Vf P k y x) p
    have hbd : ∀ z, ‖Φ (y, x, z)‖ ≤ 1 / Real.log 2 * |C| * (gk r (z - Vf P k y x) * (1 + ‖z‖) ^ p) := by
      intro z
      rw [Real.norm_eq_abs]
      refine (hΦ y hy x hx z).trans ?_
      unfold Kn
      have hd := dens_le hx.1.le hy.1.le
      have hd0 := (dens_pos hx.1.le hy.1.le).le
      have hg0 := (gk_pos hr.ne' (z - Vf P k y x)).le
      have hp : 0 ≤ (1 + ‖z‖) ^ p := by positivity
      calc dens x y * gk r (z - Vf P k y x) * (C * (1 + ‖z‖) ^ p)
          ≤ dens x y * gk r (z - Vf P k y x) * (|C| * (1 + ‖z‖) ^ p) := by
            gcongr; exact le_abs_self C
        _ ≤ 1 / Real.log 2 * gk r (z - Vf P k y x) * (|C| * (1 + ‖z‖) ^ p) := by gcongr
        _ = _ := by ring
    have hm : Measurable fun z => Φ (y, x, z) := hΦm.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))
    refine ⟨(hg.const_mul (1 / Real.log 2 * |C|)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall hbd), ?_⟩
    calc ∫ z, ‖Φ (y, x, z)‖ ≤ ∫ z, 1 / Real.log 2 * |C| * (gk r (z - Vf P k y x) * (1 + ‖z‖) ^ p) :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _)
            (hg.const_mul _) (Eventually.of_forall hbd)
      _ = 1 / Real.log 2 * |C| * ∫ z, gk r (z - Vf P k y x) * (1 + ‖z‖) ^ p := integral_const_mul _ _
      _ ≤ B := mul_le_mul_of_nonneg_left (integral_gk_poly_shift_le hr (norm_Vf_le P k y x) p)
          (by positivity)
  have hB : 0 ≤ B := by
    have := (hinner (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩).2
    exact (integral_nonneg fun z => norm_nonneg _).trans this
  have hsl : ∀ y : ℝ, Measurable fun w : ℝ × E => Φ (y, w) := fun y => hΦm.comp measurable_prodMk_left
  have hslI : ∀ y ∈ U01, Integrable (fun w : ℝ × E => Φ (y, w)) ((volume.restrict U01).prod volume) := by
    intro y hy
    rw [integrable_prod_iff (hsl y).aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_U01] with x hx
      exact (hinner y hy x hx).1
    · refine Integrable.of_bound (μ := volume.restrict U01)
        ((hsl y).norm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable B ?_
      filter_upwards [ae_restrict_mem measurableSet_U01] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
      exact (hinner y hy x hx).2
  have hslB : ∀ y ∈ U01, ∫ w, ‖Φ (y, w)‖ ∂((volume.restrict U01).prod volume) ≤ B := by
    intro y hy
    rw [integral_prod _ (hslI y hy).norm]
    calc ∫ x in U01, ∫ z, ‖Φ (y, x, z)‖ ≤ ∫ x in U01, B := by
          refine setIntegral_mono_on ?_ (integrableOn_const (by simp [U01])) measurableSet_U01
            fun x hx => (hinner y hy x hx).2
          refine Integrable.of_bound (μ := volume.restrict U01)
            ((hsl y).norm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable B ?_
          filter_upwards [ae_restrict_mem measurableSet_U01] with x hx
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
          exact (hinner y hy x hx).2
      _ = B := by simp [U01, Real.volume_Ioo]
  refine ⟨?_, hslI, fun y hy x hx => (hinner y hy x hx).1⟩
  unfold mu3
  rw [integrable_prod_iff hΦm.aestronglyMeasurable]
  refine ⟨by filter_upwards [ae_restrict_mem measurableSet_U01] with y hy; exact hslI y hy, ?_⟩
  refine Integrable.of_bound (μ := volume.restrict U01) (hΦm.norm.stronglyMeasurable.integral_prod_right'
    (ν := (volume.restrict U01).prod volume)).aestronglyMeasurable B ?_
  filter_upwards [ae_restrict_mem measurableSet_U01] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
  exact hslB y hy

theorem integrable_mu3 (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {Φ : ℝ × ℝ × E → ℝ}
    (hΦm : Measurable Φ) {C : ℝ} {p : ℕ}
    (hΦ : ∀ y ∈ U01, ∀ x ∈ U01, ∀ z, |Φ (y, x, z)| ≤ Kn P k r y x z * (C * (1 + ‖z‖) ^ p)) :
    Integrable Φ (mu3 E) := (mu3_slices P k hr hΦm hΦ).1

theorem integrable_gaussM_of {r : ℝ} {h : E → ℝ} (hh : Integrable (fun ζ => gk r ζ * h ζ)) :
    Integrable h (gaussM E r) := by
  have hm : Measurable fun ζ : E => ENNReal.ofReal (gk r ζ) := ENNReal.measurable_ofReal.comp (measurable_gk r)
  unfold gaussM
  rw [integrable_withDensity_iff_integrable_smul' hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine hh.congr (Eventually.of_forall fun ζ => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal]
  unfold gk; exact mul_nonneg (rpow_nonneg (by positivity) _) (exp_pos _).le

/-- Integrability of polynomially bounded functions of the noisy observation. -/
theorem integrable_nuR_poly (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) {F : Om → E → ℝ}
    (hFm : Measurable (Function.uncurry F)) {C : ℝ} {p : ℕ} (hF : ∀ ω : Om, ω.2.1 ∈ U01 → ω.2.2 ∈ U01 → ∀ z, |F ω z| ≤ C * (1 + ‖z‖) ^ p) :
    Integrable (fun q => F q.1 (Qn P q)) (nuR E r) := by
  have hRb : 0 ≤ Rb P := (norm_nonneg _).trans (norm_Vf_le P ⟨.three, false, 0⟩ 0 0)
  have := gaussM_prob (E := E) hr
  have h2 : Integrable (fun ζ : E => gk r ζ * ((2 * (1 + Rb P)) ^ p * |C| * (1 + ‖ζ‖ ^ 2) ^ p)) :=
    ((integrable_gk_poly2 hr p).const_mul ((2 * (1 + Rb P)) ^ p * |C|)).congr
      (Eventually.of_forall fun ζ => by ring)
  have hg0 := (integrable_const (1 : ℝ) : Integrable (fun _ : Om => (1 : ℝ)) mS).mul_prod
    (integrable_gaussM_of h2)
  have hg : Integrable (fun q : Om × E => (1 : ℝ) * ((2 * (1 + Rb P)) ^ p * |C| * (1 + ‖q.2‖ ^ 2) ^ p))
      (nuR E r) := hg0
  have hae : ∀ᵐ q ∂(nuR E r), q.1.2.1 ∈ U01 ∧ q.1.2.2 ∈ U01 :=
    (Measure.quasiMeasurePreserving_fst (μ := mS) (ν := gaussM E r)).ae ae_U01
  refine hg.mono' (hFm.comp (measurable_fst.prodMk (measurable_Qn P))).aestronglyMeasurable ?_
  filter_upwards [hae] with q hq
  rw [Real.norm_eq_abs, one_mul]
  refine (hF _ hq.1 hq.2 _).trans ?_
  have h1 := one_add_norm_pow_le (obsV P q.1) q.2 p
  have hV : ‖obsV P q.1‖ ≤ Rb P := norm_Vf_le P q.1.1 q.1.2.2 q.1.2.1
  have h2 : (2 * (1 + ‖obsV P q.1‖)) ^ p ≤ (2 * (1 + Rb P)) ^ p :=
    pow_le_pow_left₀ (by positivity) (by linarith) p
  unfold Qn
  calc C * (1 + ‖obsV P q.1 + q.2‖) ^ p ≤ |C| * (1 + ‖obsV P q.1 + q.2‖) ^ p := by
        gcongr; exact le_abs_self C
    _ ≤ |C| * ((2 * (1 + ‖obsV P q.1‖)) ^ p * (1 + ‖q.2‖ ^ 2) ^ p) := by gcongr
    _ ≤ |C| * ((2 * (1 + Rb P)) ^ p * (1 + ‖q.2‖ ^ 2) ^ p) := by gcongr
    _ = _ := by ring

theorem kernel_bound_of {P : ℂ →L[ℝ] E} {k : St} {r : ℝ} (hr : 0 < r) {F : Om → E → ℝ} {C : ℝ} {p : ℕ}
    (hF : ∀ ω : Om, ω.2.1 ∈ U01 → ω.2.2 ∈ U01 → ∀ z, |F ω z| ≤ C * (1 + ‖z‖) ^ p) :
    ∀ y ∈ U01, ∀ x ∈ U01, ∀ z, |Kn P k r y x z * F (k, (x, y)) z| ≤ Kn P k r y x z * (C * (1 + ‖z‖) ^ p) := by
  intro y hy x hx z
  rw [abs_mul, abs_of_pos (Kn_pos P k hr hx.1.le hy.1.le z)]
  exact mul_le_mul_of_nonneg_left (hF _ hx hy _) (Kn_pos P k hr hx.1.le hy.1.le z).le

theorem measurable_kernelF (P : ℂ →L[ℝ] E) (k : St) (r : ℝ) {F : Om → E → ℝ}
    (hFm : Measurable (Function.uncurry F)) :
    Measurable fun w : ℝ × ℝ × E => Kn P k r w.1 w.2.1 w.2.2 * F (k, (w.2.1, w.1)) w.2.2 := by
  have hc : Measurable fun w : ℝ × ℝ × E => (((k, (w.2.1, w.1)) : Om), w.2.2) :=
    (measurable_const.prodMk (measurable_snd.fst.prodMk measurable_fst)).prodMk measurable_snd.snd
  exact (measurable_Kn3 P k r).mul (hFm.comp hc)

/-- **Signed noisy expectations as kernel integrals.** -/
theorem integral_nuR_explicit (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) {F : Om → E → ℝ}
    (hFm : Measurable (Function.uncurry F)) {C : ℝ} {p : ℕ} (hF : ∀ ω : Om, ω.2.1 ∈ U01 → ω.2.2 ∈ U01 → ∀ z, |F ω z| ≤ C * (1 + ‖z‖) ^ p) :
    ∫ q, F q.1 (Qn P q) ∂(nuR E r) = (Fintype.card St : ℝ)⁻¹ * ∑ k,
      ∫ w, Kn P k r w.1 w.2.1 w.2.2 * F (k, (w.2.1, w.1)) w.2.2 ∂(mu3 E) := by
  have := gaussM_prob (E := E) hr
  have hI := integrable_nuR_poly P hr hFm hF
  unfold nuR at hI
  rw [nuR, integral_prod _ hI]
  have hin : ∀ ω : Om, ∫ ζ, F ω (Qn P (ω, ζ)) ∂(gaussM E r) = ∫ z, gk r (z - obsV P ω) * F ω z := by
    intro ω
    rw [integral_gaussM, ← integral_sub_right_eq_self (fun ζ => gk r ζ * F ω (Qn P (ω, ζ))) (obsV P ω)]
    simp only [Qn, add_sub_cancel]
  simp only [hin]
  have hGi : Integrable (fun ω : Om => ∫ z, gk r (z - obsV P ω) * F ω z) mS := by
    have := hI.integral_prod_left
    exact this.congr (Eventually.of_forall fun ω => hin ω)
  rw [integral_mS_eq hGi]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_nu_eq (integrable_mS_slice hGi k)]
  obtain ⟨hΦ, hΦy, hΦz⟩ := mu3_slices P k hr (measurable_kernelF P k r hFm) (kernel_bound_of hr hF)
  unfold mu3 at hΦ ⊢
  rw [integral_prod _ hΦ]
  refine setIntegral_congr_fun measurableSet_U01 fun y hy => ?_
  rw [integral_prod _ (hΦy y hy)]
  refine setIntegral_congr_fun measurableSet_U01 fun x hx => ?_
  rw [← integral_const_mul]
  congr 1; funext z
  simp only [Kn, obsV, Vf]
  ring

/-- Reordering a kernel integral so that `y` is innermost. -/
theorem integral_mu3_swap (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {Φ : ℝ × ℝ × E → ℝ}
    (hΦm : Measurable Φ) {C : ℝ} {p : ℕ}
    (hΦ : ∀ y ∈ U01, ∀ x ∈ U01, ∀ z, |Φ (y, x, z)| ≤ Kn P k r y x z * (C * (1 + ‖z‖) ^ p)) :
    ∫ w, Φ w ∂(mu3 E) = ∫ x in U01, ∫ z, ∫ y in U01, Φ (y, x, z) := by
  have hI := integrable_mu3 P k hr hΦm hΦ
  unfold mu3 at hI ⊢
  rw [integral_prod_symm _ hI]
  have hI2 : Integrable (fun w : ℝ × E => ∫ y in U01, Φ (y, w)) ((volume.restrict U01).prod volume) :=
    hI.integral_prod_right
  rw [integral_prod _ hI2]

end RiemannCurve
