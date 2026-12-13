import RiemannCurve.Mixture

/-! # De Bruijn's identity

For the differential entropy `ent ν r = -∫ h log h` of the Gaussian mixture `h = mix ν r`
one has `d/dr ent ν r = r Σᵢ ∫ (∂ᵢh)²/h`. -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

section DB
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Integrability from a polynomial times Gaussian bound. -/
theorem integrable_of_env {f : E → ℝ} (hf : AEStronglyMeasurable f volume) {C b : ℝ}
    (hb : 0 < b) (n : ℕ) (h : ∀ z, |f z| ≤ C * (1 + ‖z‖ ^ 2) ^ n * exp (-b * ‖z‖ ^ 2)) :
    Integrable f := by
  obtain ⟨K, hK0, hK⟩ := poly_le_genv n hb
  refine ((integrable_genv (half_pos hb)).const_mul (|C| * K)).mono' hf
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  calc |f z| ≤ C * (1 + ‖z‖ ^ 2) ^ n * exp (-b * ‖z‖ ^ 2) := h z
    _ ≤ |C| * ((1 + ‖z‖ ^ 2) ^ n * exp (-b * ‖z‖ ^ 2)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (K * exp (-(b / 2) * ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hK ‖z‖) (abs_nonneg C)
    _ = |C| * K * exp (-(b / 2) * ‖z‖ ^ 2) := by ring

theorem continuous_mix (ν : Measure E) [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r) :
    Continuous (mix ν r) :=
  Differentiable.continuous fun z => (hasFDerivAt_mix ν hr z).differentiableAt

theorem continuous_mixD (ν : Measure E) [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r) (v : E) :
    Continuous fun z => mixD ν r z v :=
  Differentiable.continuous fun z => (hasFDerivAt_mixD ν hr v z).differentiableAt

theorem measurable_mixDD (ν : Measure E) [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r) (v : E) :
    Measurable fun z => mixDD ν r v z v := by
  have e : (fun z => mixDD ν r v z v) = fun z => fderiv ℝ (fun z => mixD ν r z v) z v :=
    funext fun z => by rw [(hasFDerivAt_mixD ν hr v z).fderiv]
  rw [e]; exact measurable_fderiv_apply_const ℝ _ v

/-- `(‖z‖ + R)² ≤ (2 + 2R²)(1 + ‖z‖²)`. -/
theorem add_sq_le_poly (z : E) {R : ℝ} : (‖z‖ + R) ^ 2 ≤ (2 + 2 * R ^ 2) * (1 + ‖z‖ ^ 2) := by
  nlinarith [sq_nonneg (‖z‖ - R), sq_nonneg (‖z‖ * R), sq_nonneg R, norm_nonneg z]

theorem abs_mixR_le {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r : ℝ} (hr : 0 < r) (z : E) :
    |mixR ν r z| ≤ ((‖z‖ + R) ^ 2 / r ^ 3 + finrank ℝ E / r) * mix ν r z := by
  have := hν.fin
  rw [mixR, mix, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae ?_ ?_ ?_)
  · exact (Integrable.of_bound (by unfold gk; fun_prop) (gc E r * (2 + finrank ℝ E) / r)
      (Eventually.of_forall fun c => by rw [Real.norm_eq_abs]; exact abs_gk_r_le hr _)).abs
  · exact (integrable_gk_shift ν hr z).const_mul _
  · filter_upwards [hν.supp] with c hc
    have hg := gk_pos hr.ne' (z - c)
    have h1 : ‖z - c‖ ≤ ‖z‖ + R := (norm_sub_le z c).trans (by linarith)
    have h1' : ‖z - c‖ ^ 2 ≤ (‖z‖ + R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [abs_mul, abs_of_pos hg, mul_comm]
    gcongr
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    gcongr

theorem log_mix_le {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r : ℝ} (hr : 0 < r) (z : E) :
    log (mix ν r z) ≤ log (ν.real univ * gc E r) := by
  have := hν.fin; have := NeZero.mk hν.ne
  exact log_le_log (mix_pos ν hr z) ((mix_le ν hr z).trans (le_of_eq (mul_comm _ _)))

theorem log_mix_ge {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r : ℝ} (hr : 0 < r) (z : E) :
    log (ν.real univ * gc E r) - (‖z‖ ^ 2 + R ^ 2) / r ^ 2 ≤ log (mix ν r z) := by
  have := hν.fin
  have h := mix_ge hν hr z
  have hp : 0 < ν.real univ * gc E r := mul_pos hν.real_pos (gc_pos hr.ne')
  have := log_le_log (mul_pos hν.real_pos (mul_pos (gc_pos hr.ne') (exp_pos _))) h
  rw [← mul_assoc, log_mul hp.ne' (exp_pos _).ne', log_exp] at this
  rw [neg_div] at this; linarith

theorem abs_log_mix_le {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r : ℝ} (hr : 0 < r) (z : E) :
    |log (mix ν r z)| ≤ |log (ν.real univ * gc E r)| + (R ^ 2 + 1) / r ^ 2 * (1 + ‖z‖ ^ 2) := by
  rw [abs_le]
  have h1 := log_mix_le hν hr z
  have h2 := log_mix_ge hν hr z
  have h3 : (‖z‖ ^ 2 + R ^ 2) / r ^ 2 ≤ (R ^ 2 + 1) / r ^ 2 * (1 + ‖z‖ ^ 2) := by
    rw [div_mul_eq_mul_div]
    gcongr
    nlinarith [sq_nonneg R, sq_nonneg ‖z‖, mul_nonneg (sq_nonneg R) (sq_nonneg ‖z‖)]
  have h4 : 0 ≤ (R ^ 2 + 1) / r ^ 2 * (1 + ‖z‖ ^ 2) := by positivity
  constructor
  · linarith [neg_abs_le (log (ν.real univ * gc E r))]
  · linarith [le_abs_self (log (ν.real univ * gc E r))]

/-! ### The entropy and its derivative -/

/-- The differential entropy of `V + rZ`. -/
def ent (ν : Measure E) (r : ℝ) : ℝ := -∫ z, mix ν r z * log (mix ν r z)

theorem abs_log_gc_le {r : ℝ} (hr : 0 < r) :
    |log (gc E r)| ≤ finrank ℝ E / 2 * (|log (2 * π)| + 2 * |log r|) := by
  have hp : 0 < 2 * π * r ^ 2 := by have := pi_pos; positivity
  rw [gc, log_rpow hp, log_mul (by have := pi_pos; positivity) (by positivity), log_pow]
  rw [abs_mul, neg_div, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ finrank ℝ E / 2)]
  gcongr
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]; norm_num

/-- Uniform bounds on `[r/2, 2r]`. -/
theorem unif_bounds {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r : ℝ} (hr : 0 < r) :
    ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧ ∀ r' ∈ Ioo (r / 2) (2 * r), ∀ z : E,
      mix ν r' z ≤ A * exp (-(1 / (16 * r ^ 2)) * ‖z‖ ^ 2) ∧
      |mixR ν r' z| ≤ K * (1 + ‖z‖ ^ 2) * mix ν r' z ∧
      |log (mix ν r' z) + 1| ≤ K * (1 + ‖z‖ ^ 2) := by
  have hR := hν.R_nonneg
  have hr2 : 0 < r / 2 := by linarith
  set A := ν.real univ * (gc E (r / 2) * exp (R ^ 2 / (2 * (r / 2) ^ 2)))
  set L := 1 + |log (ν.real univ)| + finrank ℝ E / 2 * (|log (2 * π)| + 2 * (|log (r / 2)| +
    |log (2 * r)|)) + (R ^ 2 + 1) / (r / 2) ^ 2
  set K1 := (2 + 2 * R ^ 2) / (r / 2) ^ 3 + finrank ℝ E / (r / 2)
  refine ⟨A, max K1 L, by have := hν.real_pos; have := gc_pos (E := E) hr2.ne'; positivity,
    le_max_of_le_left (by positivity), fun r' hr' z => ⟨?_, ?_, ?_⟩⟩
  · have hr'0 : 0 < r' := hr2.trans hr'.1
    refine (mix_le_env hν hr'0 z).trans ?_
    have hm := hν.real_pos
    have h1 := gc_anti (E := E) hr2 hr'.1.le
    have h2 : exp (R ^ 2 / (2 * r' ^ 2)) ≤ exp (R ^ 2 / (2 * (r / 2) ^ 2)) := by
      gcongr; exact hr'.1.le
    have h3' : 1 / (16 * r ^ 2) ≤ 1 / (4 * r' ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hr'.2, hr'0]
    have h3 : exp (-(1 / (4 * r' ^ 2)) * ‖z‖ ^ 2) ≤ exp (-(1 / (16 * r ^ 2)) * ‖z‖ ^ 2) :=
      exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right h3' (sq_nonneg ‖z‖); linarith)
    have := gc_pos (E := E) hr'0.ne'
    have := gc_pos (E := E) hr2.ne'
    calc ν.real univ * (gc E r' * exp (R ^ 2 / (2 * r' ^ 2))) * exp (-(1 / (4 * r' ^ 2)) * ‖z‖ ^ 2)
        ≤ ν.real univ * (gc E (r / 2) * exp (R ^ 2 / (2 * (r / 2) ^ 2))) *
          exp (-(1 / (16 * r ^ 2)) * ‖z‖ ^ 2) := by gcongr
      _ = _ := rfl
  · have hr'0 : 0 < r' := hr2.trans hr'.1
    have := hν.fin; have := NeZero.mk hν.ne
    refine (abs_mixR_le hν hr'0 z).trans ?_
    have hm := mix_pos ν hr'0 z
    have hp := add_sq_le_poly z (R := R)
    gcongr
    calc (‖z‖ + R) ^ 2 / r' ^ 3 + finrank ℝ E / r'
        ≤ (2 + 2 * R ^ 2) * (1 + ‖z‖ ^ 2) / (r / 2) ^ 3 + finrank ℝ E / (r / 2) := by
          gcongr; exact hr'.1.le; exact hr'.1.le
      _ ≤ K1 * (1 + ‖z‖ ^ 2) := by
          have hP : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
          have : (finrank ℝ E : ℝ) / (r / 2) ≤ finrank ℝ E / (r / 2) * (1 + ‖z‖ ^ 2) :=
            le_mul_of_one_le_right (by positivity) hP
          calc (2 + 2 * R ^ 2) * (1 + ‖z‖ ^ 2) / (r / 2) ^ 3 + finrank ℝ E / (r / 2)
              ≤ (2 + 2 * R ^ 2) * (1 + ‖z‖ ^ 2) / (r / 2) ^ 3 +
                finrank ℝ E / (r / 2) * (1 + ‖z‖ ^ 2) := by linarith
            _ = K1 * (1 + ‖z‖ ^ 2) := by simp only [K1]; ring
      _ ≤ max K1 L * (1 + ‖z‖ ^ 2) := by gcongr; exact le_max_left _ _
  · have hr'0 : 0 < r' := hr2.trans hr'.1
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    have h1 := abs_log_mix_le hν hr'0 z
    have hl : |log (ν.real univ * gc E r')| ≤ |log (ν.real univ)| + finrank ℝ E / 2 *
        (|log (2 * π)| + 2 * (|log (r / 2)| + |log (2 * r)|)) := by
      rw [log_mul hν.real_pos.ne' (gc_pos hr'0.ne').ne']
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_log_gc_le hr'0).trans ?_))
      gcongr
      rw [abs_le]
      have a1 := log_le_log hr2 hr'.1.le
      have a2 := log_le_log hr'0 hr'.2.le
      constructor <;> linarith [neg_abs_le (log (r / 2)), le_abs_self (log (2 * r)),
        abs_nonneg (log (r / 2)), abs_nonneg (log (2 * r))]
    have h2 : (R ^ 2 + 1) / r' ^ 2 ≤ (R ^ 2 + 1) / (r / 2) ^ 2 := by gcongr; exact hr'.1.le
    have h1z : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
    calc |log (mix ν r' z)| + 1 ≤ 1 + (|log (ν.real univ * gc E r')| +
          (R ^ 2 + 1) / r' ^ 2 * (1 + ‖z‖ ^ 2)) := by linarith
      _ ≤ L * (1 + ‖z‖ ^ 2) := by
          simp only [L]
          have h0 : 0 ≤ |log (ν.real univ)| + finrank ℝ E / 2 *
              (|log (2 * π)| + 2 * (|log (r / 2)| + |log (2 * r)|)) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ 1 + ‖z‖ ^ 2)]
      _ ≤ max K1 L * (1 + ‖z‖ ^ 2) := by gcongr; exact le_max_right _ _

theorem continuous_logmix (ν : Measure E) [IsFiniteMeasure ν] [NeZero ν] {r : ℝ} (hr : 0 < r) :
    Continuous fun z => log (mix ν r z) :=
  (continuous_mix ν hr).log fun z => (mix_pos ν hr z).ne'

theorem measurable_mixR (ν : Measure E) [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r) :
    Measurable (mixR ν r) := by
  have e : mixR ν r = fun z => r * ∑ i, mixDD ν r (stdOrthonormalBasis ℝ E i) z
      (stdOrthonormalBasis ℝ E i) := funext fun z => mixR_eq ν hr z
  rw [e]
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_mixDD ν hr _)

/-- The entropy is differentiable in the noise level. -/
theorem hasDerivAt_ent {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (ent ν) (-∫ z, mixR ν r z * (log (mix ν r z) + 1)) r := by
  have := hν.fin; have := NeZero.mk hν.ne
  obtain ⟨A, K, hA, hK, hb⟩ := unif_bounds hν hr
  have hr2 : 0 < r / 2 := by linarith
  have hs : Ioo (r / 2) (2 * r) ∈ 𝓝 r := Ioo_mem_nhds (by linarith) (by linarith)
  have hrs : r ∈ Ioo (r / 2) (2 * r) := ⟨by linarith, by linarith⟩
  have hb0 : 0 < 1 / (16 * r ^ 2) := by positivity
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun r z => mix ν r z * log (mix ν r z))
    (F' := fun r z => mixR ν r z * (log (mix ν r z) + 1))
    (bound := fun z => K * K * A * (1 + ‖z‖ ^ 2) ^ 2 * exp (-(1 / (16 * r ^ 2)) * ‖z‖ ^ 2)) hs
    (Filter.eventually_of_mem hs fun r' hr' =>
      ((continuous_mix ν (hr2.trans hr'.1)).mul
        (continuous_logmix ν (hr2.trans hr'.1))).aestronglyMeasurable)
    (integrable_of_env ((continuous_mix ν hr).mul (continuous_logmix ν hr)).aestronglyMeasurable
      hb0 1 (C := A * (K + 1)) fun z => ?_)
    ((measurable_mixR ν hr).mul ((continuous_logmix ν hr).measurable.add_const 1)).aestronglyMeasurable
    (Eventually.of_forall fun z r' hr' => ?_)
    (integrable_of_env (by fun_prop) hb0 2 (C := K * K * A) fun z => ?_)
    (Eventually.of_forall fun z r' hr' => ?_)
  · exact key.2.neg
  · obtain ⟨h1, -, h3⟩ := hb r hrs z
    have hm := mix_pos ν hr z
    have hl : |log (mix ν r z)| ≤ (K + 1) * (1 + ‖z‖ ^ 2) := by
      have := abs_sub_le (log (mix ν r z) + 1) 0 1
      simp only [sub_zero, add_sub_cancel_right] at this
      have h1z : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
      calc |log (mix ν r z)| ≤ |log (mix ν r z) + 1| + 1 := by
            have := abs_add_le (log (mix ν r z) + 1) (-1); simp at this; linarith
        _ ≤ K * (1 + ‖z‖ ^ 2) + 1 * (1 + ‖z‖ ^ 2) := by linarith
        _ = (K + 1) * (1 + ‖z‖ ^ 2) := by ring
    rw [abs_mul, abs_of_pos hm, pow_one]
    calc mix ν r z * |log (mix ν r z)| ≤ (A * exp (-(1 / (16 * r ^ 2)) * ‖z‖ ^ 2)) *
          ((K + 1) * (1 + ‖z‖ ^ 2)) := mul_le_mul h1 hl (abs_nonneg _) (by positivity)
      _ = A * (K + 1) * (1 + ‖z‖ ^ 2) * exp (-(1 / (16 * r ^ 2)) * ‖z‖ ^ 2) := by ring
  · obtain ⟨h1, h2, h3⟩ := hb r' hr' z
    have hm := mix_pos ν (hr2.trans hr'.1) z
    rw [Real.norm_eq_abs, abs_mul]
    calc |mixR ν r' z| * |log (mix ν r' z) + 1|
        ≤ (K * (1 + ‖z‖ ^ 2) * mix ν r' z) * (K * (1 + ‖z‖ ^ 2)) :=
          mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
      _ ≤ (K * (1 + ‖z‖ ^ 2) * (A * exp (-(1 / (16 * r ^ 2)) * ‖z‖ ^ 2))) * (K * (1 + ‖z‖ ^ 2)) := by
          gcongr
      _ = K * K * A * (1 + ‖z‖ ^ 2) ^ 2 * exp (-(1 / (16 * r ^ 2)) * ‖z‖ ^ 2) := by ring
  · rw [abs_of_nonneg (by positivity)]
  · have hr'0 := hr2.trans hr'.1
    have hm := mix_pos ν hr'0 z
    have h1 := hasDerivAt_mix_r ν hr'0 z
    refine (h1.mul (h1.log hm.ne')).congr_deriv ?_
    field_simp

/-! ### Integration by parts in `z` -/

theorem hasFDerivAt_logmix (ν : Measure E) [IsFiniteMeasure ν] [NeZero ν] {r : ℝ} (hr : 0 < r)
    (z : E) : HasFDerivAt (fun z => log (mix ν r z) + 1) ((mix ν r z)⁻¹ • mixD ν r z) z :=
  ((hasFDerivAt_mix ν hr z).log (mix_pos ν hr z).ne').add_const 1

/-- `∫ (∂ᵥh)²/h = -∫ ∂ᵥ²h (log h + 1)`. -/
theorem ibp_dir {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r : ℝ} (hr : 0 < r) (v : E) :
    ∫ z, mixD ν r z v ^ 2 / mix ν r z = -∫ z, mixDD ν r v z v * (log (mix ν r z) + 1) := by
  have := hν.fin; have := NeZero.mk hν.ne
  have hR := hν.R_nonneg
  obtain ⟨A, K, hA, hK, hb⟩ := unif_bounds hν hr
  have hrs : r ∈ Ioo (r / 2) (2 * r) := ⟨by linarith, by linarith⟩
  have hb0 : 0 < 1 / (16 * r ^ 2) := by positivity
  set f : E → ℝ := fun z => mixD ν r z v
  set g : E → ℝ := fun z => log (mix ν r z) + 1
  have hfd : ∀ z, fderiv ℝ f z v = mixDD ν r v z v := fun z => by
    rw [(hasFDerivAt_mixD ν hr v z).fderiv]
  have hgd : ∀ z, fderiv ℝ g z v = (mix ν r z)⁻¹ * mixD ν r z v := fun z => by
    rw [(hasFDerivAt_logmix ν hr z).fderiv]; simp
  have hpoly1 : ∀ z : E, ‖z‖ + R ≤ (1 + R) * (1 + ‖z‖ ^ 2) := fun z => by
    nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z, mul_nonneg hR (sq_nonneg ‖z‖)]
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f) (g := g)
    (v := v) ?_ ?_ ?_ (fun z _ => (hasFDerivAt_mixD ν hr v z).differentiableAt)
    (fun z _ => (hasFDerivAt_logmix ν hr z).differentiableAt)
  · simp only [hfd, hgd, f, g] at key
    rw [← key]; congr 1; funext z
    rw [div_eq_mul_inv, sq]; ring
  · -- ∂ᵥ²h (log h + 1)
    simp only [hfd, g]
    refine integrable_of_env ((measurable_mixDD ν hr v).mul
      ((continuous_logmix ν hr).measurable.add_const 1)).aestronglyMeasurable hb0 2
      (C := ((2 + 2 * R ^ 2) * ‖v‖ ^ 2 / r ^ 4 + ‖v‖ ^ 2 / r ^ 2) * K * A) fun z => ?_
    obtain ⟨h1, -, h3⟩ := hb r hrs z
    have hm := mix_pos ν hr z
    have hD := abs_mixDD_le hν hr z v
    have hp := add_sq_le_poly z (R := R)
    have h1z : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
    have hc : (‖z‖ + R) ^ 2 * ‖v‖ ^ 2 / r ^ 4 + ‖v‖ ^ 2 / r ^ 2 ≤
        ((2 + 2 * R ^ 2) * ‖v‖ ^ 2 / r ^ 4 + ‖v‖ ^ 2 / r ^ 2) * (1 + ‖z‖ ^ 2) := by
      have e1 : (‖z‖ + R) ^ 2 * ‖v‖ ^ 2 / r ^ 4 ≤ (2 + 2 * R ^ 2) * ‖v‖ ^ 2 / r ^ 4 * (1 + ‖z‖ ^ 2) := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg ‖v‖)]
      have e2 : ‖v‖ ^ 2 / r ^ 2 ≤ ‖v‖ ^ 2 / r ^ 2 * (1 + ‖z‖ ^ 2) :=
        le_mul_of_one_le_right (by positivity) h1z
      nlinarith
    rw [abs_mul]
    calc |mixDD ν r v z v| * |log (mix ν r z) + 1|
        ≤ (((2 + 2 * R ^ 2) * ‖v‖ ^ 2 / r ^ 4 + ‖v‖ ^ 2 / r ^ 2) * (1 + ‖z‖ ^ 2) * mix ν r z) *
          (K * (1 + ‖z‖ ^ 2)) := by
          refine mul_le_mul (hD.trans ?_) h3 (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hc hm.le
      _ ≤ (((2 + 2 * R ^ 2) * ‖v‖ ^ 2 / r ^ 4 + ‖v‖ ^ 2 / r ^ 2) * (1 + ‖z‖ ^ 2) *
          (A * exp (-(1 / (16 * r ^ 2)) * ‖z‖ ^ 2))) * (K * (1 + ‖z‖ ^ 2)) := by gcongr
      _ = _ := by ring
  · -- (∂ᵥh)²/h
    simp only [hgd, f]
    refine integrable_of_env (((continuous_mixD ν hr v).mul (((continuous_mix ν hr).inv₀
      fun z => (mix_pos ν hr z).ne').mul (continuous_mixD ν hr v)))).aestronglyMeasurable hb0 2
      (C := ((1 + R) * ‖v‖ / r ^ 2) ^ 2 * A) fun z => ?_
    obtain ⟨h1, -, -⟩ := hb r hrs z
    have hm := mix_pos ν hr z
    have hD := abs_mixD_le hν hr z v
    have hD' : |mixD ν r z v| ≤ (1 + R) * ‖v‖ / r ^ 2 * (1 + ‖z‖ ^ 2) * mix ν r z := by
      refine hD.trans (mul_le_mul_of_nonneg_right ?_ hm.le)
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
      have := hpoly1 z
      calc (‖z‖ + R) * ‖v‖ ≤ (1 + R) * (1 + ‖z‖ ^ 2) * ‖v‖ := by gcongr
        _ = _ := by ring
    have e : mixD ν r z v * ((mix ν r z)⁻¹ * mixD ν r z v) = mixD ν r z v ^ 2 / mix ν r z := by
      field_simp
    rw [e, abs_div, abs_of_pos hm, abs_pow, div_le_iff₀ hm]
    have h1z : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
    calc |mixD ν r z v| ^ 2 ≤ ((1 + R) * ‖v‖ / r ^ 2 * (1 + ‖z‖ ^ 2) * mix ν r z) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hD' 2
      _ = ((1 + R) * ‖v‖ / r ^ 2) ^ 2 * (1 + ‖z‖ ^ 2) ^ 2 * mix ν r z * mix ν r z := by ring
      _ ≤ ((1 + R) * ‖v‖ / r ^ 2) ^ 2 * (1 + ‖z‖ ^ 2) ^ 2 *
          (A * exp (-(1 / (16 * r ^ 2)) * ‖z‖ ^ 2)) * mix ν r z := by gcongr
      _ = _ := by ring
  · -- ∂ᵥh (log h + 1)
    refine integrable_of_env ((continuous_mixD ν hr v).mul
      ((continuous_logmix ν hr).add continuous_const)).aestronglyMeasurable hb0 2
      (C := (1 + R) * ‖v‖ / r ^ 2 * K * A) fun z => ?_
    obtain ⟨h1, -, h3⟩ := hb r hrs z
    have hm := mix_pos ν hr z
    have hD := abs_mixD_le hν hr z v
    have hD' : |mixD ν r z v| ≤ (1 + R) * ‖v‖ / r ^ 2 * (1 + ‖z‖ ^ 2) * mix ν r z := by
      refine hD.trans (mul_le_mul_of_nonneg_right ?_ hm.le)
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
      have := hpoly1 z
      calc (‖z‖ + R) * ‖v‖ ≤ (1 + R) * (1 + ‖z‖ ^ 2) * ‖v‖ := by gcongr
        _ = _ := by ring
    simp only [f, g]
    rw [abs_mul]
    calc |mixD ν r z v| * |log (mix ν r z) + 1|
        ≤ ((1 + R) * ‖v‖ / r ^ 2 * (1 + ‖z‖ ^ 2) * mix ν r z) * (K * (1 + ‖z‖ ^ 2)) :=
          mul_le_mul hD' h3 (abs_nonneg _) (by positivity)
      _ ≤ ((1 + R) * ‖v‖ / r ^ 2 * (1 + ‖z‖ ^ 2) * (A * exp (-(1 / (16 * r ^ 2)) * ‖z‖ ^ 2))) *
          (K * (1 + ‖z‖ ^ 2)) := by gcongr
      _ = _ := by ring

theorem integrable_mixDD_log {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r : ℝ} (hr : 0 < r) (v : E) :
    Integrable fun z => mixDD ν r v z v * (log (mix ν r z) + 1) := by
  have := hν.fin; have := NeZero.mk hν.ne
  have hR := hν.R_nonneg
  obtain ⟨A, K, hA, hK, hb⟩ := unif_bounds hν hr
  have hrs : r ∈ Ioo (r / 2) (2 * r) := ⟨by linarith, by linarith⟩
  have hb0 : 0 < 1 / (16 * r ^ 2) := by positivity
  refine integrable_of_env ((measurable_mixDD ν hr v).mul
    ((continuous_logmix ν hr).measurable.add_const 1)).aestronglyMeasurable hb0 2
    (C := ((2 + 2 * R ^ 2) * ‖v‖ ^ 2 / r ^ 4 + ‖v‖ ^ 2 / r ^ 2) * K * A) fun z => ?_
  obtain ⟨h1, -, h3⟩ := hb r hrs z
  have hm := mix_pos ν hr z
  have hD := abs_mixDD_le hν hr z v
  have hp := add_sq_le_poly z (R := R)
  have h1z : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
  have hc : (‖z‖ + R) ^ 2 * ‖v‖ ^ 2 / r ^ 4 + ‖v‖ ^ 2 / r ^ 2 ≤
      ((2 + 2 * R ^ 2) * ‖v‖ ^ 2 / r ^ 4 + ‖v‖ ^ 2 / r ^ 2) * (1 + ‖z‖ ^ 2) := by
    have e1 : (‖z‖ + R) ^ 2 * ‖v‖ ^ 2 / r ^ 4 ≤ (2 + 2 * R ^ 2) * ‖v‖ ^ 2 / r ^ 4 * (1 + ‖z‖ ^ 2) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg ‖v‖)]
    have e2 : ‖v‖ ^ 2 / r ^ 2 ≤ ‖v‖ ^ 2 / r ^ 2 * (1 + ‖z‖ ^ 2) :=
      le_mul_of_one_le_right (by positivity) h1z
    nlinarith
  rw [abs_mul]
  calc |mixDD ν r v z v| * |log (mix ν r z) + 1|
      ≤ (((2 + 2 * R ^ 2) * ‖v‖ ^ 2 / r ^ 4 + ‖v‖ ^ 2 / r ^ 2) * (1 + ‖z‖ ^ 2) * mix ν r z) *
        (K * (1 + ‖z‖ ^ 2)) := by
        refine mul_le_mul (hD.trans ?_) h3 (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right hc hm.le
    _ ≤ (((2 + 2 * R ^ 2) * ‖v‖ ^ 2 / r ^ 4 + ‖v‖ ^ 2 / r ^ 2) * (1 + ‖z‖ ^ 2) *
        (A * exp (-(1 / (16 * r ^ 2)) * ‖z‖ ^ 2))) * (K * (1 + ‖z‖ ^ 2)) := by gcongr
    _ = _ := by ring

/-- The Fisher information term `r² Σᵢ ∫ (∂ᵢh)²/h = ∫ h |M|²`. -/
def fis (ν : Measure E) (r : ℝ) : ℝ :=
  r ^ 2 * ∑ i, ∫ z, mixD ν r z (stdOrthonormalBasis ℝ E i) ^ 2 / mix ν r z

theorem fis_nonneg (ν : Measure E) [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r) : 0 ≤ fis ν r :=
  mul_nonneg (sq_nonneg r) (Finset.sum_nonneg fun i _ => integral_nonneg fun z =>
    div_nonneg (sq_nonneg _) (mix_nonneg ν hr z))

/-- **De Bruijn's identity**: `d/dr ent = fis / r`. -/
theorem deBruijn {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (ent ν) (fis ν r / r) r := by
  have := hν.fin
  refine (hasDerivAt_ent hν hr).congr_deriv ?_
  set b := stdOrthonormalBasis ℝ E
  have e : (fun z => mixR ν r z * (log (mix ν r z) + 1)) =
      fun z => ∑ i, r * (mixDD ν r (b i) z (b i) * (log (mix ν r z) + 1)) := by
    funext z; rw [mixR_eq ν hr z, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [e, integral_finsetSum _ (fun i _ => (integrable_mixDD_log hν hr (b i)).const_mul r)]
  simp only [integral_const_mul, fis]
  rw [← Finset.mul_sum]
  have h2 : ∀ i, ∫ z, mixDD ν r (b i) z (b i) * (log (mix ν r z) + 1) =
      -∫ z, mixD ν r z (b i) ^ 2 / mix ν r z := fun i => by rw [ibp_dir hν hr, neg_neg]
  simp only [h2, Finset.sum_neg_distrib]
  field_simp
  rfl

theorem continuous_ent {ν : Measure E} {R : ℝ} (hν : Adm ν R) :
    ContinuousOn (ent ν) (Ioi 0) := fun _r hr =>
  (deBruijn hν hr).continuousAt.continuousWithinAt

/-- The entropy increases with the noise level, at the rate given by de Bruijn's identity. -/
theorem ent_sub {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r1 r2 : ℝ} (h1 : 0 < r1) (h12 : r1 ≤ r2) :
    ent ν r2 - ent ν r1 = ∫ ρ in r1..r2, fis ν ρ / ρ := by
  have := hν.fin
  have hc : ContinuousOn (ent ν) (Icc r1 r2) := (continuous_ent hν).mono fun x hx =>
    (lt_of_lt_of_le h1 hx.1 : 0 < x)
  have hd : ∀ x ∈ Ioo r1 r2, HasDerivAt (ent ν) (fis ν x / x) x := fun x hx =>
    deBruijn hν (h1.trans hx.1)
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12 hc hd ?_).symm
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (by rwa [uIcc_of_le h12])
    (by rw [min_eq_left h12, max_eq_right h12]; exact hd) ?_
  rw [min_eq_left h12, max_eq_right h12]
  exact fun x hx => div_nonneg (fis_nonneg ν (h1.trans hx.1)) (h1.trans hx.1).le

theorem ent_mono {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r1 r2 : ℝ} (h1 : 0 < r1)
    (h12 : r1 ≤ r2) : ent ν r1 ≤ ent ν r2 := by
  have := hν.fin
  have h := ent_sub hν h1 h12
  have : 0 ≤ ∫ ρ in r1..r2, fis ν ρ / ρ := intervalIntegral.integral_nonneg h12 fun x hx =>
    div_nonneg (fis_nonneg ν (h1.trans_le hx.1)) (h1.trans_le hx.1).le
  linarith

end DB
end RiemannCurve
