import RiemannCurve.Noise1

/-! # The noise estimate, part 2: pointwise bounds for the posterior mean and its derivative -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Unnormalized posterior moments of the noise. -/
def Wpm (P : ℂ →L[ℝ] E) (k : St) (r y : ℝ) (z : E) (j : ℕ) : ℝ :=
  ∫ x in U01, Kn P k r y x z * ‖z - Vf P k y x‖ ^ j

theorem integrableOn_Kn_pow (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : 0 ≤ y)
    (z : E) (j : ℕ) : IntegrableOn (fun x => Kn P k r y x z * ‖z - Vf P k y x‖ ^ j) U01 := by
  have hm : Measurable fun x => Kn P k r y x z * ‖z - Vf P k y x‖ ^ j :=
    (measurable_Kn_x P k r y z).mul ((measurable_const.sub (measurable_Vf P k y)).norm.pow_const j)
  refine Integrable.of_bound hm.aestronglyMeasurable (1 / Real.log 2 * gc E r * (‖z‖ + Rb P) ^ j) ?_
  filter_upwards [ae_restrict_mem measurableSet_U01] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Kn_pos P k hr hx.1.le hy z), abs_pow, abs_norm]
  exact mul_le_mul (Kn_le P k hr hx.1.le hy z) (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_Vf_le P k y x z) j) (by positivity)
    (by have := gc_pos (E := E) hr.ne'; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)

theorem Wpm_zero (P : ℂ →L[ℝ] E) (k : St) (r y : ℝ) (z : E) : Wpm P k r y z 0 = Hn P k r y z := by
  simp [Wpm, Hn]

theorem Wpm_nonneg (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : 0 ≤ y) (z : E)
    (j : ℕ) : 0 ≤ Wpm P k r y z j :=
  setIntegral_nonneg measurableSet_U01 fun x hx =>
    mul_nonneg (Kn_pos P k hr hx.1.le hy z).le (by positivity)

theorem Wpm_le (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : 0 ≤ y) (z : E) (j : ℕ) :
    Wpm P k r y z j ≤ (‖z‖ + Rb P) ^ j * Hn P k r y z := by
  rw [Hn, ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_Kn_pow P k hr hy z j)
    ((integrableOn_Kn P k hr hy z).const_mul _) measurableSet_U01 fun x hx => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_Vf_le P k y x z) j)
    (Kn_pos P k hr hx.1.le hy z).le

/-- Cauchy–Schwarz for the posterior moments. -/
theorem Wpm_sq_le (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : 0 ≤ y) (z : E) (j : ℕ) :
    Wpm P k r y z j ^ 2 ≤ Hn P k r y z * Wpm P k r y z (2 * j) := by
  have h := sq_integral_le (μ := volume.restrict U01) (w := fun x => Kn P k r y x z)
    (a := fun x => ‖z - Vf P k y x‖ ^ j)
    (by filter_upwards [ae_restrict_mem measurableSet_U01] with x hx
        exact (Kn_pos P k hr hx.1.le hy z).le)
    (integrableOn_Kn P k hr hy z)
    ((integrableOn_Kn_pow P k hr hy z j).congr (Eventually.of_forall fun x => mul_comm _ _))
    ((integrableOn_Kn_pow P k hr hy z (2 * j)).congr (Eventually.of_forall fun x => by
      simp only; rw [mul_comm, ← pow_mul, mul_comm j 2]))
  have e1 : ∫ x in U01, ‖z - Vf P k y x‖ ^ j * Kn P k r y x z = Wpm P k r y z j := by
    unfold Wpm; congr 1; funext x; ring
  have e2 : ∫ x in U01, (‖z - Vf P k y x‖ ^ j) ^ 2 * Kn P k r y x z = Wpm P k r y z (2 * j) := by
    unfold Wpm; congr 1; funext x; rw [← pow_mul, mul_comm j 2]; ring
  rw [e1, e2] at h
  exact h

theorem norm_Nn_le (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : 0 ≤ y) (z : E) :
    ‖Nn P k r y z‖ ≤ Wpm P k r y z 1 := by
  unfold Nn
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  unfold Wpm
  refine setIntegral_congr_fun measurableSet_U01 fun x hx => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Kn_pos P k hr hx.1.le hy z), pow_one]

theorem norm_Mn_le (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : y ∈ U01) (z : E) :
    ‖Mn P k r y z‖ ≤ Wpm P k r y z 1 / (r * Hn P k r y z) := by
  have hH := Hn_pos P k hr hy z
  unfold Mn
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (mul_pos hr hH)), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_Nn_le P k hr hy.1.le z) (mul_pos hr hH).le

theorem norm_Mn_le_crude (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : y ∈ U01) (z : E) :
    ‖Mn P k r y z‖ ≤ (‖z‖ + Rb P) / r := by
  have hH := Hn_pos P k hr hy z
  refine (norm_Mn_le P k hr hy z).trans ?_
  rw [div_le_div_iff₀ (mul_pos hr hH) hr]
  have := Wpm_le P k hr hy.1.le z 1
  rw [pow_one] at this
  nlinarith

/-- The fourth moment of the posterior mean. -/
theorem Hn_Mn4_le (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : y ∈ U01) (z : E) :
    Hn P k r y z * ‖Mn P k r y z‖ ^ 4 ≤ Wpm P k r y z 4 / r ^ 4 := by
  have hH := Hn_pos P k hr hy z
  have h1 := Wpm_sq_le P k hr hy.1.le z 1
  have h2 := Wpm_sq_le P k hr hy.1.le z 2
  simp only [mul_one, show 2 * 2 = 4 from rfl] at h1 h2
  have hM := norm_Mn_le P k hr hy z
  have hW1 := Wpm_nonneg P k hr hy.1.le z 1
  have hW2 := Wpm_nonneg P k hr hy.1.le z 2
  have hM4 : ‖Mn P k r y z‖ ^ 4 ≤ (Wpm P k r y z 1 / (r * Hn P k r y z)) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) hM 4
  have key : Hn P k r y z * (Wpm P k r y z 1 / (r * Hn P k r y z)) ^ 4 ≤ Wpm P k r y z 4 / r ^ 4 := by
    rw [div_pow, mul_pow, le_div_iff₀ (by positivity)]
    have e : Hn P k r y z * (Wpm P k r y z 1 ^ 4 / (r ^ 4 * Hn P k r y z ^ 4)) * r ^ 4 =
        Wpm P k r y z 1 ^ 4 / Hn P k r y z ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have h3 : Wpm P k r y z 1 ^ 4 ≤ Hn P k r y z ^ 2 * Wpm P k r y z 2 ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg _) h1 2
      rw [← pow_mul, mul_pow] at this; simpa using this
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (Hn P k r y z))]
  calc Hn P k r y z * ‖Mn P k r y z‖ ^ 4 ≤ Hn P k r y z * (Wpm P k r y z 1 / (r * Hn P k r y z)) ^ 4 :=
        mul_le_mul_of_nonneg_left hM4 hH.le
    _ ≤ _ := key

/-- The normalized derivative `D = r ∂_y M` of the posterior mean. -/
def Drn (P : ℂ →L[ℝ] E) (k : St) (r y : ℝ) (z : E) : E := r • MnD P k r y z

theorem integrableOn_KnLn (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : 0 ≤ y)
    (z : E) : IntegrableOn (fun x => Kn P k r y x z * Ln P k r y x z) U01 := by
  refine Integrable.of_bound ((measurable_Kn_x P k r y z).mul (measurable_Ln_x P k r y z)).aestronglyMeasurable
    (1 / Real.log 2 * gc E r * (2 + (‖z‖ + Rb P) * BG P 1 / r ^ 2)) ?_
  filter_upwards [ae_restrict_mem measurableSet_U01] with x hx
  exact norm_KnLn_le P k hr hx hy z

theorem integrableOn_KnLn_w (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : 0 ≤ y)
    (z : E) : IntegrableOn (fun x => (Kn P k r y x z * Ln P k r y x z) • (z - Vf P k y x)) U01 := by
  have hRb : 0 ≤ Rb P := (norm_nonneg _).trans (norm_Vf_le P k 0 0)
  refine Integrable.of_bound (((measurable_Kn_x P k r y z).mul (measurable_Ln_x P k r y z)).smul
    (measurable_const.sub (measurable_Vf P k y))).aestronglyMeasurable
    (1 / Real.log 2 * gc E r * (2 + (‖z‖ + Rb P) * BG P 1 / r ^ 2) * (‖z‖ + Rb P)) ?_
  filter_upwards [ae_restrict_mem measurableSet_U01] with x hx
  rw [norm_smul]
  exact mul_le_mul (norm_KnLn_le P k hr hx hy z) (norm_sub_Vf_le P k y x z) (norm_nonneg _)
    (by have := gc_pos (E := E) hr.ne'; have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        have := BG_nonneg P 1; positivity)

theorem integrableOn_Kn_G (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : 0 ≤ y)
    (z : E) : IntegrableOn (fun x => Kn P k r y x z • fG P 1 k y x) U01 := by
  refine Integrable.of_bound ((measurable_Kn_x P k r y z).smul (measurable_fG_x P 1 k y)).aestronglyMeasurable
    (1 / Real.log 2 * gc E r * BG P 1) ?_
  filter_upwards [ae_restrict_mem measurableSet_U01] with x hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Kn_pos P k hr hx.1.le hy z)]
  exact mul_le_mul (Kn_le P k hr hx.1.le hy z) (norm_fG_le P 1 k y x) (norm_nonneg _)
    (by have := gc_pos (E := E) hr.ne'; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)

theorem integrableOn_Dint (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : 0 ≤ y)
    (z c : E) : IntegrableOn (fun x => (Kn P k r y x z * Ln P k r y x z) • (z - Vf P k y x - c) -
      Kn P k r y x z • fG P 1 k y x) U01 := by
  have := ((integrableOn_KnLn_w P k hr hy z).sub ((integrableOn_KnLn P k hr hy z).smul_const c)).sub
    (integrableOn_Kn_G P k hr hy z)
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply, smul_sub]

theorem Drn_eq (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : y ∈ U01) (z : E) :
    Drn P k r y z = (Hn P k r y z)⁻¹ • ∫ x in U01, ((Kn P k r y x z * Ln P k r y x z) •
      (z - Vf P k y x - (Hn P k r y z)⁻¹ • Nn P k r y z) - Kn P k r y x z • fG P 1 k y x) := by
  have hH := Hn_pos P k hr hy z
  set c := (Hn P k r y z)⁻¹ • Nn P k r y z
  have hi1 := integrableOn_KnLn_w P k hr hy.1.le z
  have hi2 := integrableOn_Kn_G P k hr hy.1.le z
  have hi3 := integrableOn_KnLn P k hr hy.1.le z
  have e : (fun x => (Kn P k r y x z * Ln P k r y x z) • (z - Vf P k y x - c) - Kn P k r y x z • fG P 1 k y x)
      = fun x => ((Kn P k r y x z * Ln P k r y x z) • (z - Vf P k y x) - Kn P k r y x z • fG P 1 k y x) -
        (Kn P k r y x z * Ln P k r y x z) • c := by
    funext x; rw [smul_sub]; abel
  rw [e, integral_sub (f := fun x => (Kn P k r y x z * Ln P k r y x z) • (z - Vf P k y x) -
    Kn P k r y x z • fG P 1 k y x) (g := fun x => (Kn P k r y x z * Ln P k r y x z) • c)
    (hi1.sub hi2) (hi3.smul_const c), integral_smul_const]
  unfold Drn MnD NnD HnD
  have h1 : r * (r * Hn P k r y z)⁻¹ = (Hn P k r y z)⁻¹ := by field_simp
  have h2 : r * (-(r * ∫ x in U01, Kn P k r y x z * Ln P k r y x z) / (r * Hn P k r y z) ^ 2) =
      -((Hn P k r y z)⁻¹ * (∫ x in U01, Kn P k r y x z * Ln P k r y x z) * (Hn P k r y z)⁻¹) := by
    field_simp
  rw [smul_add, smul_smul, smul_smul, h1, h2]
  simp only [c, smul_smul, neg_smul, sub_eq_add_neg]
  rw [smul_add, smul_neg, smul_smul]
  congr 3
  ring

/-- **Pointwise bound** for `D`. -/
theorem norm_Drn_le (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {y : ℝ}
    (hy : y ∈ U01) (z : E) :
    ‖Drn P k r y z‖ ≤ (2 + 3 * BG P 1) * (1 + Wpm P k r y z 2 / (r ^ 2 * Hn P k r y z)) := by
  have hH := Hn_pos P k hr hy z
  have hB := BG_nonneg P 1
  set H := Hn P k r y z
  set c := H⁻¹ • Nn P k r y z
  set B := BG P 1
  set W1 := Wpm P k r y z 1
  set W2 := Wpm P k r y z 2
  have hW1 : 0 ≤ W1 := Wpm_nonneg P k hr hy.1.le z 1
  have hW2 : 0 ≤ W2 := Wpm_nonneg P k hr hy.1.le z 2
  have hc : ‖c‖ ≤ W1 / H := by
    simp only [c, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hH), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_Nn_le P k hr hy.1.le z) hH.le
  have hCS : W1 ^ 2 ≤ H * W2 := by
    have := Wpm_sq_le P k hr hy.1.le z 1; simpa using this
  -- the integrand bound
  have hpt : ∀ x ∈ U01, ‖(Kn P k r y x z * Ln P k r y x z) • (z - Vf P k y x - c) -
      Kn P k r y x z • fG P 1 k y x‖ ≤ (2 * ‖c‖ + B) * Kn P k r y x z +
        (2 + B * ‖c‖ / r ^ 2) * (Kn P k r y x z * ‖z - Vf P k y x‖ ^ 1) +
          B / r ^ 2 * (Kn P k r y x z * ‖z - Vf P k y x‖ ^ 2) := by
    intro x hx
    have hK := Kn_pos P k hr hx.1.le hy.1.le z
    have hLb : |Ln P k r y x z| ≤ 2 + ‖z - Vf P k y x‖ * B / r ^ 2 := by
      unfold Ln
      refine (abs_add_le _ _).trans (add_le_add (abs_bet_le ⟨hx.1.le, hx.2.le⟩ hy.1.le) ?_)
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < r ^ 2)]
      exact div_le_div_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_fG_le P 1 k y x) (norm_nonneg _))) (by positivity)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hK]
    have h1 : ‖z - Vf P k y x - c‖ ≤ ‖z - Vf P k y x‖ + ‖c‖ := norm_sub_le _ _
    have h2 := norm_fG_le P 1 k y x
    have hu := norm_nonneg (z - Vf P k y x)
    have hcn := norm_nonneg c
    calc Kn P k r y x z * |Ln P k r y x z| * ‖z - Vf P k y x - c‖ + Kn P k r y x z * ‖fG P 1 k y x‖
        ≤ Kn P k r y x z * (2 + ‖z - Vf P k y x‖ * B / r ^ 2) * (‖z - Vf P k y x‖ + ‖c‖) +
          Kn P k r y x z * B := by gcongr
      _ = _ := by ring
  have hI0 := integrableOn_Kn P k hr hy.1.le z
  have hI1 := integrableOn_Kn_pow P k hr hy.1.le z 1
  have hI2 := integrableOn_Kn_pow P k hr hy.1.le z 2
  have hA : IntegrableOn (fun x => (2 * ‖c‖ + B) * Kn P k r y x z) U01 := hI0.const_mul _
  have hA1 : IntegrableOn (fun x => (2 + B * ‖c‖ / r ^ 2) * (Kn P k r y x z * ‖z - Vf P k y x‖ ^ 1)) U01 :=
    hI1.const_mul _
  have hA2 : IntegrableOn (fun x => B / r ^ 2 * (Kn P k r y x z * ‖z - Vf P k y x‖ ^ 2)) U01 :=
    hI2.const_mul _
  have hint : ‖∫ x in U01, ((Kn P k r y x z * Ln P k r y x z) • (z - Vf P k y x - c) -
      Kn P k r y x z • fG P 1 k y x)‖ ≤ (2 * ‖c‖ + B) * H + (2 + B * ‖c‖ / r ^ 2) * W1 + B / r ^ 2 * W2 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hAA : IntegrableOn (fun x => (2 * ‖c‖ + B) * Kn P k r y x z +
        (2 + B * ‖c‖ / r ^ 2) * (Kn P k r y x z * ‖z - Vf P k y x‖ ^ 1)) U01 := hA.add hA1
    have hAAA : IntegrableOn (fun x => (2 * ‖c‖ + B) * Kn P k r y x z +
        (2 + B * ‖c‖ / r ^ 2) * (Kn P k r y x z * ‖z - Vf P k y x‖ ^ 1) +
        B / r ^ 2 * (Kn P k r y x z * ‖z - Vf P k y x‖ ^ 2)) U01 := hAA.add hA2
    refine (setIntegral_mono_on (integrableOn_Dint P k hr hy.1.le z c).norm hAAA
      measurableSet_U01 hpt).trans (le_of_eq ?_)
    rw [integral_add hAA hA2, integral_add hA hA1, integral_const_mul, integral_const_mul,
      integral_const_mul]
    rfl
  rw [Drn_eq P k hr hy z, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hH)]
  have hq : ‖c‖ * W1 ≤ W1 ^ 2 / H := by
    have := mul_le_mul_of_nonneg_right hc hW1
    calc ‖c‖ * W1 ≤ W1 / H * W1 := this
      _ = W1 ^ 2 / H := by ring
  have hAM : 4 * W1 ≤ 2 * r * H + 2 * W2 / r := by
    have h0 : 0 ≤ (r * H - W1) ^ 2 := sq_nonneg _
    rw [div_eq_mul_inv]
    have : 4 * W1 * (r * H) ≤ 2 * (r * H) ^ 2 + 2 * W1 ^ 2 := by nlinarith
    have h3 : 2 * W1 ^ 2 ≤ 2 * (H * W2) := by linarith
    have hrH : 0 < r * H := mul_pos hr hH
    have h4 : 4 * W1 * (r * H) ≤ (2 * r * H + 2 * W2 * r⁻¹) * (r * H) := by
      have e : (2 * r * H + 2 * W2 * r⁻¹) * (r * H) = 2 * (r * H) ^ 2 + 2 * (H * W2) := by
        field_simp
      rw [e]; linarith
    exact le_of_mul_le_mul_right h4 hrH
  have hbound : (2 * ‖c‖ + B) * H + (2 + B * ‖c‖ / r ^ 2) * W1 + B / r ^ 2 * W2 ≤
      H * ((2 + 3 * B) * (1 + W2 / (r ^ 2 * H))) := by
    have hcH : 2 * ‖c‖ * H ≤ 2 * W1 := by
      have := mul_le_mul_of_nonneg_right hc hH.le
      rw [div_mul_cancel₀ _ hH.ne'] at this; linarith
    have hcW : ‖c‖ * W1 ≤ W2 := hq.trans (by rw [div_le_iff₀ hH]; linarith)
    have hBc : B * ‖c‖ / r ^ 2 * W1 ≤ B * W2 / r ^ 2 := by
      calc B * ‖c‖ / r ^ 2 * W1 = B * (‖c‖ * W1) / r ^ 2 := by ring
        _ ≤ B * W2 / r ^ 2 := by gcongr
    have hr2 : 0 < r ^ 2 := by positivity
    have e : H * ((2 + 3 * B) * (1 + W2 / (r ^ 2 * H))) = (2 + 3 * B) * H + (2 + 3 * B) * W2 / r ^ 2 := by
      field_simp
    rw [e]
    have hW2r : 2 * W2 / r ≤ 2 * W2 / r ^ 2 := by
      apply div_le_div_of_nonneg_left (by positivity) hr2
      nlinarith [mul_le_mul_of_nonneg_left hr1 hr.le]
    have h2rH : 2 * r * H ≤ 2 * H := by nlinarith [mul_nonneg (sub_nonneg.2 hr1) hH.le]
    have e2 : (2 * ‖c‖ + B) * H + (2 + B * ‖c‖ / r ^ 2) * W1 + B / r ^ 2 * W2 =
        2 * ‖c‖ * H + B * H + 2 * W1 + B * ‖c‖ / r ^ 2 * W1 + B * W2 / r ^ 2 := by ring
    rw [e2]
    have h6 : B * W2 / r ^ 2 + B * W2 / r ^ 2 + (2 * W2 / r ^ 2) ≤ (2 + 3 * B) * W2 / r ^ 2 := by
      have : 0 ≤ B * W2 / r ^ 2 := by positivity
      rw [show (2 + 3 * B) * W2 / r ^ 2 = 2 * W2 / r ^ 2 + 3 * (B * W2 / r ^ 2) by ring]; linarith
    have h7 : B * H ≤ 3 * B * H := by nlinarith [mul_nonneg hB hH.le]
    linarith [hcH, hAM, h2rH, hW2r, hBc, h6, h7]
  calc (Hn P k r y z)⁻¹ * ‖∫ x in U01, ((Kn P k r y x z * Ln P k r y x z) • (z - Vf P k y x - c) -
        Kn P k r y x z • fG P 1 k y x)‖
      ≤ H⁻¹ * (H * ((2 + 3 * B) * (1 + W2 / (r ^ 2 * H)))) :=
        mul_le_mul_of_nonneg_left (hint.trans hbound) (inv_pos.2 hH).le
    _ = (2 + 3 * B) * (1 + W2 / (r ^ 2 * H)) := by field_simp

theorem Hn_Drn_sq_le (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {y : ℝ}
    (hy : y ∈ U01) (z : E) :
    Hn P k r y z * ‖Drn P k r y z‖ ^ 2 ≤
      2 * (2 + 3 * BG P 1) ^ 2 * (Hn P k r y z + Wpm P k r y z 4 / r ^ 4) := by
  have hH := Hn_pos P k hr hy z
  have hD := norm_Drn_le P k hr hr1 hy z
  set C0 := 2 + 3 * BG P 1
  have hC0 : 0 ≤ C0 := by have := BG_nonneg P 1; positivity
  set m := Wpm P k r y z 2 / (r ^ 2 * Hn P k r y z)
  have hm : 0 ≤ m := div_nonneg (Wpm_nonneg P k hr hy.1.le z 2) (by positivity)
  have h1 : ‖Drn P k r y z‖ ^ 2 ≤ 2 * C0 ^ 2 * (1 + m ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg _) hD 2
    nlinarith [sq_nonneg (1 - m), sq_nonneg C0]
  have h2 : Hn P k r y z * m ^ 2 ≤ Wpm P k r y z 4 / r ^ 4 := by
    have hCS := Wpm_sq_le P k hr hy.1.le z 2
    simp only [show 2 * 2 = 4 from rfl] at hCS
    simp only [m, div_pow, mul_pow]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have e : Hn P k r y z * Wpm P k r y z 2 ^ 2 * r ^ 4 = (Wpm P k r y z 2 ^ 2) * (r ^ 4 * Hn P k r y z) := by ring
    rw [e]
    have e2 : Wpm P k r y z 4 * ((r ^ 2) ^ 2 * Hn P k r y z ^ 2) =
        (Hn P k r y z * Wpm P k r y z 4) * (r ^ 4 * Hn P k r y z) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right hCS (by positivity)
  calc Hn P k r y z * ‖Drn P k r y z‖ ^ 2 ≤ Hn P k r y z * (2 * C0 ^ 2 * (1 + m ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 hH.le
    _ = 2 * C0 ^ 2 * (Hn P k r y z + Hn P k r y z * m ^ 2) := by ring
    _ ≤ 2 * C0 ^ 2 * (Hn P k r y z + Wpm P k r y z 4 / r ^ 4) := by gcongr

theorem norm_Drn_le_crude (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {y : ℝ}
    (hy : y ∈ U01) (z : E) :
    ‖Drn P k r y z‖ ≤ (2 + 3 * BG P 1) * (1 + (‖z‖ + Rb P) ^ 2 / r ^ 2) := by
  have hH := Hn_pos P k hr hy z
  refine (norm_Drn_le P k hr hr1 hy z).trans ?_
  have hC0 : 0 ≤ 2 + 3 * BG P 1 := by have := BG_nonneg P 1; positivity
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have := Wpm_le P k hr hy.1.le z 2
  have h : Wpm P k r y z 2 / (r ^ 2 * Hn P k r y z) ≤ (‖z‖ + Rb P) ^ 2 / r ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg r]
  linarith

end RiemannCurve
