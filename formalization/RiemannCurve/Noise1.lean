import RiemannCurve.Determined
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # The noise estimate, part 1: the kernel and its parameter derivative

At a fixed state `k` and noise level `r`, the joint density of `(y, Q_r)` is
`Hn y z = ∫ dens(x, y) gk_r(z - f_y(x)) dx`.  The posterior mean of the normalized noise is
`Mn = Nn / (r Hn)` with `Nn y z = ∫ dens(x, y) gk_r(z - f_y(x)) (z - f_y(x)) dx`. -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Parameter derivatives of the observation -/

theorem hasDerivAt_Fy (n : ℕ) (k : St) {y x : ℝ} (hy : y ∈ U01) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun y => Fy n k y x) (Fy (n + 1) k y x) y := by
  have hy' : y ∈ Ioo (-1 / 4 : ℝ) (7 / 4) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h := hasDerivAt_omapDn k n hy' hx
  have hval : Fy (n + 1) k y x = omap k (Dn (n + 1) k.i y x) := by
    simp only [Fy, clamp01_of_mem hx, clamp01_of_mem ⟨hy.1.le, hy.2.le⟩]
  rw [hval]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hy] with y' hy'
  simp only [Fy, clamp01_of_mem hx, clamp01_of_mem ⟨hy'.1.le, hy'.2.le⟩]

/-- The parameter derivative of the observation. -/
def fG (P : ℂ →L[ℝ] E) (n : ℕ) (k : St) (y x : ℝ) : E := P (Fy n k y x)

theorem hasDerivAt_fG (P : ℂ →L[ℝ] E) (n : ℕ) (k : St) {y x : ℝ} (hy : y ∈ U01)
    (hx : x ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun y => fG P n k y x) (fG P (n + 1) k y x) y :=
  P.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_Fy n k hy hx)

/-- Uniform bounds for the parameter derivatives. -/
def BG (P : ℂ →L[ℝ] E) (n : ℕ) : ℝ := ‖P‖ * (Fy_bound n).choose

theorem norm_fG_le (P : ℂ →L[ℝ] E) (n : ℕ) (k : St) (y x : ℝ) : ‖fG P n k y x‖ ≤ BG P n :=
  (P.le_opNorm _).trans (by unfold BG; gcongr; exact (Fy_bound n).choose_spec k y x)

theorem BG_nonneg (P : ℂ →L[ℝ] E) (n : ℕ) : 0 ≤ BG P n :=
  (norm_nonneg _).trans (norm_fG_le P n ⟨.three, false, 0⟩ 0 0)

theorem fG_zero (P : ℂ →L[ℝ] E) (k : St) (y x : ℝ) : fG P 0 k y x = Vf P k y x := rfl

theorem continuous_fG (P : ℂ →L[ℝ] E) (n : ℕ) (k : St) :
    Continuous fun p : ℝ × ℝ => fG P n k p.1 p.2 :=
  P.continuous.comp (continuous_Fy n k)

/-! ### The density and its logarithmic derivative -/

/-- `∂_y log dens(x, y)`. -/
def bet (x y : ℝ) : ℝ := -2 * x / (1 + x * y)

theorem abs_bet_le {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : 0 ≤ y) : |bet x y| ≤ 2 := by
  unfold bet
  have h1 : 0 < 1 + x * y := by nlinarith [hx.1]
  rw [abs_div, abs_of_pos h1, div_le_iff₀ h1, abs_mul]
  norm_num
  rw [abs_of_nonneg hx.1]; nlinarith [hx.1, hx.2]

theorem hasDerivAt_dens {x y : ℝ} (hxy : 0 < 1 + x * y) :
    HasDerivAt (fun y => dens x y) (bet x y * dens x y) y := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h1 : HasDerivAt (fun y => 1 + x * y) x y := by
    simpa using ((hasDerivAt_id y).const_mul x).const_add 1
  have h2 : HasDerivAt (fun y => (1 + x * y) ^ 2) (2 * (1 + x * y) * x) y := by
    have := h1.pow 2
    refine this.congr_deriv ?_
    push_cast; ring
  have hu : HasDerivAt (fun y => Real.log 2 * (1 + x * y) ^ 2) (Real.log 2 * (2 * (1 + x * y) * x)) y :=
    h2.const_mul _
  have hne : Real.log 2 * (1 + x * y) ^ 2 ≠ 0 := by positivity
  have h := (hasDerivAt_const y (1 : ℝ)).div hu hne
  unfold dens
  refine h.congr_deriv ?_
  unfold bet
  field_simp
  ring

theorem dens_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : dens x y ≤ 1 / Real.log 2 := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold dens
  rw [div_le_div_iff₀ (by positivity) hl]
  have : 1 ≤ (1 + x * y) ^ 2 := by nlinarith [mul_nonneg hx hy]
  nlinarith

theorem measurable_dens2 : Measurable fun q : ℝ × ℝ => dens q.1 q.2 := by
  unfold dens; fun_prop

/-! ### The kernel -/

/-- The joint density kernel of `(x, y, Q_r)` at the state `k`. -/
def Kn (P : ℂ →L[ℝ] E) (k : St) (r y x : ℝ) (z : E) : ℝ := dens x y * gk r (z - Vf P k y x)

theorem Kn_pos (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y x : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (z : E) : 0 < Kn P k r y x z :=
  mul_pos (dens_pos hx hy) (gk_pos hr.ne' _)

theorem hasDerivAt_gk_comp (P : ℂ →L[ℝ] E) (k : St) (r : ℝ) {y x : ℝ} (hy : y ∈ U01)
    (hx : x ∈ Icc (0 : ℝ) 1) (z : E) :
    HasDerivAt (fun y => gk r (z - Vf P k y x))
      (gk r (z - Vf P k y x) * (⟪z - Vf P k y x, fG P 1 k y x⟫ / r ^ 2)) y := by
  have hV : HasDerivAt (fun y => z - Vf P k y x) (-fG P 1 k y x) y := by
    have := hasDerivAt_fG P 0 k hy hx
    simpa [fG_zero] using this.const_sub z
  have h := (hasFDerivAt_gk r (z - Vf P k y x)).comp_hasDerivAt y hV
  refine h.congr_deriv ?_
  simp only [gkD, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
    inner_neg_right]
  ring

theorem hasDerivAt_Kn (P : ℂ →L[ℝ] E) (k : St) (r : ℝ) {y x : ℝ} (hy : y ∈ U01)
    (hx : x ∈ Icc (0 : ℝ) 1) (z : E) :
    HasDerivAt (fun y => Kn P k r y x z)
      (Kn P k r y x z * (bet x y + ⟪z - Vf P k y x, fG P 1 k y x⟫ / r ^ 2)) y := by
  have hxy : 0 < 1 + x * y := by nlinarith [hx.1, hy.1]
  have h := (hasDerivAt_dens hxy).mul (hasDerivAt_gk_comp P k r hy hx z)
  unfold Kn
  refine h.congr_deriv ?_
  ring

theorem measurable_Kn3 (P : ℂ →L[ℝ] E) (k : St) (r : ℝ) :
    Measurable fun q : ℝ × ℝ × E => Kn P k r q.1 q.2.1 q.2.2 := by
  have hgk : Continuous fun w : E => gk r w := by unfold gk; fun_prop
  have h1 := measurable_dens2.comp (measurable_snd.fst.prodMk measurable_fst :
    Measurable fun q : ℝ × ℝ × E => (q.2.1, q.1))
  have h2 := (measurable_Vf3 P k).comp (measurable_fst.prodMk measurable_snd.fst :
    Measurable fun q : ℝ × ℝ × E => (q.1, q.2.1))
  have h3 := hgk.measurable.comp ((measurable_snd.snd : Measurable fun q : ℝ × ℝ × E => q.2.2).sub h2)
  exact h1.mul h3

theorem Kn_le (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y x : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (z : E) : Kn P k r y x z ≤ 1 / Real.log 2 * gc E r :=
  mul_le_mul (dens_le hx hy) (gk_le hr.ne' _) (gk_pos hr.ne' _).le
    (le_trans (dens_pos hx hy).le (dens_le hx hy))

theorem norm_sub_Vf_le (P : ℂ →L[ℝ] E) (k : St) (y x : ℝ) (z : E) :
    ‖z - Vf P k y x‖ ≤ ‖z‖ + Rb P :=
  (norm_sub_le _ _).trans (by linarith [norm_Vf_le P k y x])

/-- The joint density of `(y, Q_r)` at the state `k`. -/
def Hn (P : ℂ →L[ℝ] E) (k : St) (r y : ℝ) (z : E) : ℝ := ∫ x in U01, Kn P k r y x z

/-- The unnormalized posterior mean of the noise. -/
def Nn (P : ℂ →L[ℝ] E) (k : St) (r y : ℝ) (z : E) : E :=
  ∫ x in U01, Kn P k r y x z • (z - Vf P k y x)

/-- The posterior mean `E[Z | k, y, Q_r = z]` of the normalized noise. -/
def Mn (P : ℂ →L[ℝ] E) (k : St) (r y : ℝ) (z : E) : E := (r * Hn P k r y z)⁻¹ • Nn P k r y z

theorem integrableOn_Kn (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : 0 ≤ y) (z : E) :
    IntegrableOn (fun x => Kn P k r y x z) U01 := by
  refine Integrable.of_bound ((measurable_Kn3 P k r).comp (measurable_const.prodMk
    (measurable_id.prodMk measurable_const))).aestronglyMeasurable (1 / Real.log 2 * gc E r) ?_
  filter_upwards [ae_restrict_mem measurableSet_U01] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Kn_pos P k hr hx.1.le hy z)]
  exact Kn_le P k hr hx.1.le hy z

theorem Hn_pos (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : y ∈ U01) (z : E) :
    0 < Hn P k r y z := by
  have hc : 0 < 1 / (4 * Real.log 2) * (gc E r * exp (-(‖z‖ + Rb P) ^ 2 / (2 * r ^ 2))) := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have := gc_pos (E := E) hr.ne'
    positivity
  have hlow : ∀ x ∈ U01, 1 / (4 * Real.log 2) * (gc E r * exp (-(‖z‖ + Rb P) ^ 2 / (2 * r ^ 2))) ≤
      Kn P k r y x z := by
    intro x hx
    unfold Kn gk
    refine mul_le_mul (dens_ge hx hy) (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (gc_pos hr.ne').le)
      (mul_nonneg (gc_pos hr.ne').le (exp_pos _).le) (dens_pos hx.1.le hy.1.le).le
    have h1 := norm_sub_Vf_le P k y x z
    have h0 := norm_nonneg (z - Vf P k y x)
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  have hvol : (volume (U01 : Set ℝ)).toReal = 1 := by
    simp [U01, Real.volume_Ioo]
  calc 0 < 1 / (4 * Real.log 2) * (gc E r * exp (-(‖z‖ + Rb P) ^ 2 / (2 * r ^ 2))) := hc
    _ = ∫ x in U01, 1 / (4 * Real.log 2) * (gc E r * exp (-(‖z‖ + Rb P) ^ 2 / (2 * r ^ 2))) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol, one_mul]
    _ ≤ Hn P k r y z := setIntegral_mono_on (integrableOn_const (by simp [U01])) (integrableOn_Kn P k hr hy.1.le z)
        measurableSet_U01 hlow

/-- The `y`-derivative of the kernel, divided by the kernel. -/
def Ln (P : ℂ →L[ℝ] E) (k : St) (r y x : ℝ) (z : E) : ℝ :=
  bet x y + ⟪z - Vf P k y x, fG P 1 k y x⟫ / r ^ 2

theorem abs_Ln_le (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : 0 ≤ y) (z : E) : |Ln P k r y x z| ≤ 2 + (‖z‖ + Rb P) * BG P 1 / r ^ 2 := by
  unfold Ln
  refine (abs_add_le _ _).trans (add_le_add (abs_bet_le hx hy) ?_)
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < r ^ 2)]
  refine div_le_div_of_nonneg_right ((abs_real_inner_le_norm _ _).trans ?_) (by positivity)
  exact mul_le_mul (norm_sub_Vf_le P k y x z) (norm_fG_le P 1 k y x) (norm_nonneg _)
    (add_nonneg (norm_nonneg z) ((norm_nonneg _).trans (norm_Vf_le P k 0 0)))

theorem measurable_Kn_x (P : ℂ →L[ℝ] E) (k : St) (r y : ℝ) (z : E) :
    Measurable fun x => Kn P k r y x z := by
  have hc : Measurable fun x : ℝ => ((y, x, z) : ℝ × ℝ × E) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have := (measurable_Kn3 P k r).comp hc
  exact this

theorem measurable_Ln_x (P : ℂ →L[ℝ] E) (k : St) (r y : ℝ) (z : E) :
    Measurable fun x => Ln P k r y x z := by
  have hc : Measurable fun x : ℝ => ((y, x) : ℝ × ℝ) := measurable_const.prodMk measurable_id
  have h1 := (continuous_fG P 1 k).measurable.comp hc
  have h2 := measurable_Vf P k y
  have h3 : Measurable fun x : ℝ => bet x y := by unfold bet; fun_prop
  have h5 : Measurable fun x : ℝ => z - Vf P k y x := measurable_const.sub h2
  have h4 := Measurable.inner (𝕜 := ℝ) h5 h1
  unfold Ln
  exact h3.add (h4.div_const _)

theorem norm_KnLn_le (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y x : ℝ} (hx : x ∈ U01)
    (hy : 0 ≤ y) (z : E) : ‖Kn P k r y x z * Ln P k r y x z‖ ≤
      1 / Real.log 2 * gc E r * (2 + (‖z‖ + Rb P) * BG P 1 / r ^ 2) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Kn_pos P k hr hx.1.le hy z)]
  exact mul_le_mul (Kn_le P k hr hx.1.le hy z) (abs_Ln_le P k hr ⟨hx.1.le, hx.2.le⟩ hy z) (abs_nonneg _)
    (by have := gc_pos (E := E) hr.ne'; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)

theorem hasDerivAt_Hn (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : y ∈ U01) (z : E) :
    HasDerivAt (fun y => Hn P k r y z) (∫ x in U01, Kn P k r y x z * Ln P k r y x z) y := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict U01) (x₀ := y)
    (F := fun y' x => Kn P k r y' x z) (F' := fun y' x => Kn P k r y' x z * Ln P k r y' x z)
    (bound := fun _ => 1 / Real.log 2 * gc E r * (2 + (‖z‖ + Rb P) * BG P 1 / r ^ 2))
    (isOpen_Ioo.mem_nhds hy)
    (Eventually.of_forall fun y' => (measurable_Kn_x P k r y' z).aestronglyMeasurable)
    (integrableOn_Kn P k hr hy.1.le z)
    ((measurable_Kn_x P k r y z).mul (measurable_Ln_x P k r y z)).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_U01] with x hx y' hy'
      exact norm_KnLn_le P k hr hx hy'.1.le z)
    (integrable_const _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_U01] with x hx y' hy'
      exact hasDerivAt_Kn P k r hy' ⟨hx.1.le, hx.2.le⟩ z)
  exact h.2

/-- The `y`-derivative of `Hn`. -/
def HnD (P : ℂ →L[ℝ] E) (k : St) (r y : ℝ) (z : E) : ℝ := ∫ x in U01, Kn P k r y x z * Ln P k r y x z

/-- The `y`-derivative of `Nn`. -/
def NnD (P : ℂ →L[ℝ] E) (k : St) (r y : ℝ) (z : E) : E :=
  ∫ x in U01, ((Kn P k r y x z * Ln P k r y x z) • (z - Vf P k y x) - Kn P k r y x z • fG P 1 k y x)

theorem measurable_fG_x (P : ℂ →L[ℝ] E) (n : ℕ) (k : St) (y : ℝ) : Measurable fun x => fG P n k y x := by
  have hc : Measurable fun x : ℝ => ((y, x) : ℝ × ℝ) := measurable_const.prodMk measurable_id
  have := (continuous_fG P n k).measurable.comp hc
  exact this

theorem hasDerivAt_Nn (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : y ∈ U01) (z : E) :
    HasDerivAt (fun y => Nn P k r y z) (NnD P k r y z) y := by
  have hRb : 0 ≤ Rb P := (norm_nonneg _).trans (norm_Vf_le P k 0 0)
  have hB := BG_nonneg P 1
  have hgc := gc_pos (E := E) hr.ne'
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hF : ∀ y', Measurable fun x => Kn P k r y' x z • (z - Vf P k y' x) := fun y' =>
    (measurable_Kn_x P k r y' z).smul (measurable_const.sub (measurable_Vf P k y'))
  have hF' : Measurable fun x => (Kn P k r y x z * Ln P k r y x z) • (z - Vf P k y x) -
      Kn P k r y x z • fG P 1 k y x :=
    (((measurable_Kn_x P k r y z).mul (measurable_Ln_x P k r y z)).smul
      (measurable_const.sub (measurable_Vf P k y))).sub
      ((measurable_Kn_x P k r y z).smul (measurable_fG_x P 1 k y))
  have hint : IntegrableOn (fun x => Kn P k r y x z • (z - Vf P k y x)) U01 := by
    refine Integrable.of_bound (hF y).aestronglyMeasurable (1 / Real.log 2 * gc E r * (‖z‖ + Rb P)) ?_
    filter_upwards [ae_restrict_mem measurableSet_U01] with x hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Kn_pos P k hr hx.1.le hy.1.le z)]
    exact mul_le_mul (Kn_le P k hr hx.1.le hy.1.le z) (norm_sub_Vf_le P k y x z) (norm_nonneg _)
      (by positivity)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict U01) (x₀ := y)
    (F := fun y' x => Kn P k r y' x z • (z - Vf P k y' x))
    (F' := fun y' x => (Kn P k r y' x z * Ln P k r y' x z) • (z - Vf P k y' x) -
      Kn P k r y' x z • fG P 1 k y' x)
    (bound := fun _ => 1 / Real.log 2 * gc E r * (2 + (‖z‖ + Rb P) * BG P 1 / r ^ 2) * (‖z‖ + Rb P) +
      1 / Real.log 2 * gc E r * BG P 1)
    (isOpen_Ioo.mem_nhds hy) (Eventually.of_forall fun y' => (hF y').aestronglyMeasurable) hint
    hF'.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_U01] with x hx y' hy'
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        exact mul_le_mul (norm_KnLn_le P k hr hx hy'.1.le z) (norm_sub_Vf_le P k y' x z)
          (norm_nonneg _) (by positivity)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Kn_pos P k hr hx.1.le hy'.1.le z)]
        exact mul_le_mul (Kn_le P k hr hx.1.le hy'.1.le z) (norm_fG_le P 1 k y' x) (norm_nonneg _)
          (by positivity))
    (integrable_const _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_U01] with x hx y' hy'
      have hK := hasDerivAt_Kn P k r hy' ⟨hx.1.le, hx.2.le⟩ z
      have hV : HasDerivAt (fun y => z - Vf P k y x) (-fG P 1 k y' x) y' := by
        have := hasDerivAt_fG P 0 k hy' ⟨hx.1.le, hx.2.le⟩
        simpa [fG_zero] using this.const_sub z
      have := hK.smul hV
      refine this.congr_deriv ?_
      simp only [Ln, smul_neg]
      abel)
  exact h.2

/-- The `y`-derivative of the posterior mean. -/
def MnD (P : ℂ →L[ℝ] E) (k : St) (r y : ℝ) (z : E) : E :=
  (r * Hn P k r y z)⁻¹ • NnD P k r y z +
    (-(r * HnD P k r y z) / (r * Hn P k r y z) ^ 2) • Nn P k r y z

theorem hasDerivAt_Mn (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : y ∈ U01) (z : E) :
    HasDerivAt (fun y => Mn P k r y z) (MnD P k r y z) y := by
  have hH := Hn_pos P k hr hy z
  have h1 : HasDerivAt (fun y => r * Hn P k r y z) (r * HnD P k r y z) y :=
    (hasDerivAt_Hn P k hr hy z).const_mul r
  have h2 := h1.inv (by positivity)
  have h3 := h2.smul (hasDerivAt_Nn P k hr hy z)
  unfold Mn MnD
  exact h3

end RiemannCurve
