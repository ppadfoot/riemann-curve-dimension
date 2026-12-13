import RiemannCurve.Noise5

/-! # The noise estimate, part 6: integration by parts in the parameter `y` -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A `C¹` cutoff in `y` supported in `[α, 1 - α]`. -/
structure Cutoff (α : ℝ) where
  χ : ℝ → ℝ
  χ' : ℝ → ℝ
  hα0 : 0 < α
  hα1 : α < 1 / 2
  deriv : ∀ y, HasDerivAt χ (χ' y) y
  cont' : Continuous χ'
  zero : ∀ y, y ∉ Icc α (1 - α) → χ y = 0 ∧ χ' y = 0
  bound : ∀ y, |χ y| ≤ 1
  C' : ℝ
  bound' : ∀ y, |χ' y| ≤ C'

/-- A family `b(y, z)` differentiable in `y` with bounded derivative. -/
structure SmoothB (b bD : ℝ → E → E) : Prop where
  deriv : ∀ y ∈ U01, ∀ z, HasDerivAt (fun y => b y z) (bD y z) y
  meas : Measurable (Function.uncurry b)
  measD : Measurable (Function.uncurry bD)
  contD : ∀ z, Continuous fun y => bD y z
  bdd : ∃ B, ∀ y z, ‖b y z‖ ≤ B ∧ ‖bD y z‖ ≤ B

theorem intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {a c B : ℝ}
    (hb : ∀ y ∈ Icc a c, |f y| ≤ B) (hac : a ≤ c) : IntervalIntegrable f volume a c := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hac]
  refine Measure.integrableOn_of_bounded (M := B) (by simp) hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [Real.norm_eq_abs]; exact hb y hy

theorem measurable_Mn_y (P : ℂ →L[ℝ] E) (k : St) (r : ℝ) (z : E) : Measurable fun y => Mn P k r y z := by
  have hc : Measurable fun y : ℝ => ((y, z) : ℝ × E) := measurable_id.prodMk measurable_const
  have := (measurable_Mn2 P k r).comp hc
  exact this

theorem measurable_Drn_y (P : ℂ →L[ℝ] E) (k : St) (r : ℝ) (z : E) : Measurable fun y => Drn P k r y z := by
  have hc : Measurable fun y : ℝ => ((y, z) : ℝ × E) := measurable_id.prodMk measurable_const
  have := (measurable_Drn2 P k r).comp hc
  exact this

theorem MnD_eq_Drn (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) (y : ℝ) (z : E) :
    MnD P k r y z = r⁻¹ • Drn P k r y z := by
  unfold Drn; rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

theorem measurable_Kn_y (P : ℂ →L[ℝ] E) (k : St) (r x : ℝ) (z : E) : Measurable fun y => Kn P k r y x z := by
  have hc : Measurable fun y : ℝ => ((y, x, z) : ℝ × ℝ × E) :=
    measurable_id.prodMk (measurable_const.prodMk measurable_const)
  have := (measurable_Kn3 P k r).comp hc
  exact this

theorem continuousOn_Kn_y (P : ℂ →L[ℝ] E) (k : St) (r : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (z : E) :
    ContinuousOn (fun y => Kn P k r y x z) U01 := fun y hy =>
  (hasDerivAt_Kn P k r hy hx z).continuousAt.continuousWithinAt

theorem continuousOn_Ln_y (P : ℂ →L[ℝ] E) (k : St) (r : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (z : E) :
    ContinuousOn (fun y => Ln P k r y x z) U01 := by
  intro y hy
  have hb : ContinuousAt (fun y => bet x y) y := by
    unfold bet
    exact continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (by nlinarith [hx.1, hy.1])
  have hV : ContinuousAt (fun y => Vf P k y x) y := (hasDerivAt_fG P 0 k hy hx).continuousAt
  have hG : ContinuousAt (fun y => fG P 1 k y x) y := (hasDerivAt_fG P 1 k hy hx).continuousAt
  unfold Ln
  exact (hb.add (((continuousAt_const.sub hV).inner hG).div_const _)).continuousWithinAt

theorem measurable_fG_y (P : ℂ →L[ℝ] E) (n : ℕ) (k : St) (x : ℝ) : Measurable fun y => fG P n k y x := by
  have hc : Measurable fun y : ℝ => ((y, x) : ℝ × ℝ) := measurable_id.prodMk measurable_const
  have := (continuous_fG P n k).measurable.comp hc
  exact this

theorem measurable_sec {F : ℝ → E → E} (hF : Measurable (Function.uncurry F)) (z : E) :
    Measurable fun y => F y z := hF.comp (measurable_id.prodMk measurable_const)

/-- **Integration by parts in `y`** at fixed `x` and noisy observation `z`. -/
theorem ibp_y (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {α : ℝ} (χ : Cutoff α)
    {b bD : ℝ → E → E} (hb : SmoothB b bD) {x : ℝ} (hx : x ∈ U01) (z : E) :
    ∫ y in U01, Kn P k r y x z * (χ.χ y * (⟪fG P 1 k y x - b y z, Mn P k r y z⟫ *
      (⟪z - Vf P k y x, fG P 1 k y x⟫ / r) + ⟪fG P 1 k y x - b y z, Drn P k r y z⟫)) =
    -r * ∫ y in U01, Kn P k r y x z * ((χ.χ' y + bet x y * χ.χ y) * ⟪fG P 1 k y x - b y z, Mn P k r y z⟫ +
      χ.χ y * ⟪fG P 2 k y x - bD y z, Mn P k r y z⟫) := by
  have hα0 := χ.hα0; have hα1 := χ.hα1
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  set a := α / 2
  set c := 1 - α / 2
  have hac : a ≤ c := by simp only [a, c]; linarith
  have hsub : Icc a c ⊆ U01 := fun y hy => ⟨by simp only [a] at hy; linarith [hy.1], by
    simp only [c] at hy; linarith [hy.2]⟩
  obtain ⟨Bb, hBb⟩ := hb.bdd
  have hRb : 0 ≤ Rb P := (norm_nonneg _).trans (norm_Vf_le P k 0 0)
  -- the pieces
  set u : ℝ → ℝ := fun y => Kn P k r y x z
  set u' : ℝ → ℝ := fun y => Kn P k r y x z * Ln P k r y x z
  set Φ : ℝ → ℝ := fun y => ⟪fG P 1 k y x - b y z, Mn P k r y z⟫
  set I : ℝ → ℝ := fun y => ⟪fG P 1 k y x - b y z, MnD P k r y z⟫
  set Φ' : ℝ → ℝ := fun y => I y + ⟪fG P 2 k y x - bD y z, Mn P k r y z⟫
  set v : ℝ → ℝ := fun y => χ.χ y * Φ y
  set v' : ℝ → ℝ := fun y => χ.χ' y * Φ y + χ.χ y * Φ' y
  have hΦd : ∀ y ∈ U01, HasDerivAt Φ (Φ' y) y := by
    intro y hy
    have hf : HasDerivAt (fun y => fG P 1 k y x - b y z) (fG P 2 k y x - bD y z) y :=
      (hasDerivAt_fG P 1 k hy hxI).sub (hb.deriv y hy z)
    have := hf.inner (𝕜 := ℝ) (hasDerivAt_Mn P k hr hy z)
    exact this
  have hu : ∀ y ∈ uIcc a c, HasDerivAt u (u' y) y := fun y hy => by
    rw [uIcc_of_le hac] at hy
    exact hasDerivAt_Kn P k r (hsub hy) hxI z
  have hv : ∀ y ∈ uIcc a c, HasDerivAt v (v' y) y := fun y hy => by
    rw [uIcc_of_le hac] at hy
    exact (χ.deriv y).mul (hΦd y (hsub hy))
  -- measurability and bounds
  have hMy := measurable_Mn_y P k r z
  have hDy := measurable_Drn_y P k r z
  have hMDy : Measurable fun y => MnD P k r y z := by
    have : (fun y => MnD P k r y z) = fun y => r⁻¹ • Drn P k r y z := funext fun y => MnD_eq_Drn P k hr y z
    rw [this]; exact hDy.const_smul _
  have hbm := measurable_sec hb.meas z
  have hbDm := measurable_sec hb.measD z
  have hG1 := measurable_fG_y P 1 k x
  have hG2 := measurable_fG_y P 2 k x
  have hΦm : Measurable Φ := Measurable.inner (𝕜 := ℝ) (hG1.sub hbm) hMy
  have hIm : Measurable I := Measurable.inner (𝕜 := ℝ) (hG1.sub hbm) hMDy
  have hΦ'm : Measurable Φ' := hIm.add (Measurable.inner (𝕜 := ℝ) (hG2.sub hbDm) hMy)
  have hum : Measurable u := measurable_Kn_y P k r x z
  have hu'm : Measurable u' := hum.mul (by
    have hc : Measurable fun y : ℝ => ((y, x, z) : ℝ × ℝ × E) :=
      measurable_id.prodMk (measurable_const.prodMk measurable_const)
    have h4 := (measurable_Ln4 P k r).comp ((measurable_id.prodMk measurable_const).prodMk measurable_const :
      Measurable fun y : ℝ => (((y, z) : ℝ × E), x))
    exact h4)
  have hχm : Measurable χ.χ := (continuous_iff_continuousAt.2 fun y => (χ.deriv y).continuousAt).measurable
  have hχ'm : Measurable χ.χ' := χ.cont'.measurable
  have hvm : Measurable v := hχm.mul hΦm
  have hv'm : Measurable v' := (hχ'm.mul hΦm).add (hχm.mul hΦ'm)
  have hbetm : Measurable fun y => bet x y := by unfold bet; fun_prop
  set BM := (‖z‖ + Rb P) / r
  set BD := (2 + 3 * BG P 1) * (1 + (‖z‖ + Rb P) ^ 2 / r ^ 2) / r
  set BK := 1 / Real.log 2 * gc E r
  set BL := 2 + (‖z‖ + Rb P) * BG P 1 / r ^ 2
  have hB1 := BG_nonneg P 1; have hB2 := BG_nonneg P 2
  have hBb0 : 0 ≤ Bb := (norm_nonneg _).trans (hBb 0 0).1
  have hBM : 0 ≤ BM := by positivity
  have hBD : 0 ≤ BD := by positivity
  have hBK : 0 ≤ BK := by have := gc_pos (E := E) hr.ne'; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hC' : 0 ≤ χ.C' := (abs_nonneg _).trans (χ.bound' 0)
  have bM : ∀ y ∈ U01, ‖Mn P k r y z‖ ≤ BM := fun y hy => norm_Mn_le_crude P k hr hy z
  have bMD : ∀ y ∈ U01, ‖MnD P k r y z‖ ≤ BD := fun y hy => by
    rw [MnD_eq_Drn P k hr, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_Drn_le_crude P k hr hr1 hy z) hr.le
  have bK : ∀ y ∈ U01, |u y| ≤ BK := fun y hy => by
    simp only [u]; rw [abs_of_pos (Kn_pos P k hr hx.1.le hy.1.le z)]; exact Kn_le P k hr hx.1.le hy.1.le z
  have bL : ∀ y ∈ U01, |Ln P k r y x z| ≤ BL := fun y hy => abs_Ln_le P k hr hxI hy.1.le z
  have bGb1 : ∀ y, ‖fG P 1 k y x - b y z‖ ≤ BG P 1 + Bb := fun y =>
    (norm_sub_le _ _).trans (add_le_add (norm_fG_le P 1 k y x) (hBb y z).1)
  have bGb2 : ∀ y, ‖fG P 2 k y x - bD y z‖ ≤ BG P 2 + Bb := fun y =>
    (norm_sub_le _ _).trans (add_le_add (norm_fG_le P 2 k y x) (hBb y z).2)
  have bΦ : ∀ y ∈ U01, |Φ y| ≤ (BG P 1 + Bb) * BM := fun y hy =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (bGb1 y) (bM y hy) (norm_nonneg _) (by positivity))
  have bI : ∀ y ∈ U01, |I y| ≤ (BG P 1 + Bb) * BD := fun y hy =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (bGb1 y) (bMD y hy) (norm_nonneg _) (by positivity))
  have bΦ' : ∀ y ∈ U01, |Φ' y| ≤ (BG P 1 + Bb) * BD + (BG P 2 + Bb) * BM := fun y hy =>
    (abs_add_le _ _).trans (add_le_add (bI y hy) ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (bGb2 y) (bM y hy) (norm_nonneg _) (by positivity))))
  have bv : ∀ y ∈ U01, |v y| ≤ (BG P 1 + Bb) * BM := fun y hy => by
    simp only [v]; rw [abs_mul]
    calc |χ.χ y| * |Φ y| ≤ 1 * ((BG P 1 + Bb) * BM) :=
          mul_le_mul (χ.bound y) (bΦ y hy) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have bv' : ∀ y ∈ U01, |v' y| ≤ χ.C' * ((BG P 1 + Bb) * BM) + ((BG P 1 + Bb) * BD + (BG P 2 + Bb) * BM) := by
    intro y hy
    simp only [v']
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul (χ.bound' y) (bΦ y hy) (abs_nonneg _) hC'
    · rw [abs_mul]
      calc |χ.χ y| * |Φ' y| ≤ 1 * ((BG P 1 + Bb) * BD + (BG P 2 + Bb) * BM) :=
            mul_le_mul (χ.bound y) (bΦ' y hy) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
  have II : ∀ {f : ℝ → ℝ}, Measurable f → (∃ B, ∀ y ∈ U01, |f y| ≤ B) → IntervalIntegrable f volume a c :=
    fun {f} hf ⟨B, hB⟩ => intervalIntegrable_of_bdd hf (fun y hy => hB y (hsub hy)) hac
  have iu' : IntervalIntegrable u' volume a c := by
    refine II hu'm ⟨BK * BL, fun y hy => ?_⟩
    simp only [u']
    rw [abs_mul]
    exact mul_le_mul (bK y hy) (bL y hy) (abs_nonneg _) hBK
  have iv' : IntervalIntegrable v' volume a c := II hv'm ⟨_, bv'⟩
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv iu' iv'
  have hva : v a = 0 := by
    simp only [v, (χ.zero a (fun h => by simp only [a] at h; linarith [h.1])).1, zero_mul]
  have hvc : v c = 0 := by
    simp only [v, (χ.zero c (fun h => by simp only [c] at h; linarith [h.2])).1, zero_mul]
  rw [hva, hvc, mul_zero, mul_zero, sub_zero, zero_sub] at h
  -- reduce the set integrals to `[a, c]`
  have hzero : ∀ y, y ∉ Ioc a c → χ.χ y = 0 ∧ χ.χ' y = 0 := fun y hy => χ.zero y fun h => hy
    ⟨by simp only [a]; linarith [h.1], by simp only [c]; linarith [h.2]⟩
  have hIoc : Ioc a c ⊆ U01 := fun y hy => hsub ⟨hy.1.le, hy.2⟩
  have red : ∀ f : ℝ → ℝ, (∀ y, χ.χ y = 0 → χ.χ' y = 0 → f y = 0) →
      ∫ y in U01, f y = ∫ y in a..c, f y := fun f hf => by
    rw [intervalIntegral.integral_of_le hac, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      measurableSet_U01 hIoc fun y hy => hf y (hzero y hy.2).1 (hzero y hy.2).2]
  rw [red _ (fun y h0 _ => by simp [h0]), red _ (fun y h0 h1 => by simp [h0, h1])]
  -- pointwise identities
  have eL : ∀ y, Kn P k r y x z * (χ.χ y * (⟪fG P 1 k y x - b y z, Mn P k r y z⟫ *
      (⟪z - Vf P k y x, fG P 1 k y x⟫ / r) + ⟪fG P 1 k y x - b y z, Drn P k r y z⟫)) =
      r * (u' y * v y) - r * (bet x y * (u y * v y)) + r * (u y * (χ.χ y * I y)) := by
    intro y
    simp only [u, u', v, I, Φ, Ln, Drn, inner_smul_right]
    field_simp
    ring
  have eR : ∀ y, Kn P k r y x z * ((χ.χ' y + bet x y * χ.χ y) * ⟪fG P 1 k y x - b y z, Mn P k r y z⟫ +
      χ.χ y * ⟪fG P 2 k y x - bD y z, Mn P k r y z⟫) =
      u y * v' y - u y * (χ.χ y * I y) + bet x y * (u y * v y) := by
    intro y
    simp only [u, v, v', Φ, Φ']
    ring
  simp only [eL, eR]
  -- integrability of the four pieces
  have i1 : IntervalIntegrable (fun y => u' y * v y) volume a c := by
    refine II (hu'm.mul hvm) ⟨BK * BL * ((BG P 1 + Bb) * BM), fun y hy => ?_⟩
    simp only [u']
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (bK y hy) (bL y hy) (abs_nonneg _) hBK) (bv y hy) (abs_nonneg _)
      (mul_nonneg hBK (le_trans (abs_nonneg _) (bL y hy)))
  have i2 : IntervalIntegrable (fun y => bet x y * (u y * v y)) volume a c := II (hbetm.mul (hum.mul hvm))
    ⟨2 * (BK * ((BG P 1 + Bb) * BM)), fun y hy => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (abs_bet_le hxI hy.1.le) (mul_le_mul (bK y hy) (bv y hy) (abs_nonneg _) hBK)
        (by positivity) zero_le_two⟩
  have i3 : IntervalIntegrable (fun y => u y * (χ.χ y * I y)) volume a c := II (hum.mul (hχm.mul hIm))
    ⟨BK * (1 * ((BG P 1 + Bb) * BD)), fun y hy => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (bK y hy) (mul_le_mul (χ.bound y) (bI y hy) (abs_nonneg _) zero_le_one)
        (by positivity) hBK⟩
  have i4 : IntervalIntegrable (fun y => u y * v' y) volume a c := II (hum.mul hv'm)
    ⟨BK * (χ.C' * ((BG P 1 + Bb) * BM) + ((BG P 1 + Bb) * BD + (BG P 2 + Bb) * BM)), fun y hy => by
      rw [abs_mul]; exact mul_le_mul (bK y hy) (bv' y hy) (abs_nonneg _) hBK⟩
  rw [intervalIntegral.integral_add ((i1.const_mul r).sub (i2.const_mul r)) (i3.const_mul r),
    intervalIntegral.integral_sub (i1.const_mul r) (i2.const_mul r),
    intervalIntegral.integral_add (i4.sub i3) i2, intervalIntegral.integral_sub i4 i3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h]
  ring

/-! ### The integrated identity -/

/-- Left side integrand: `χ ⟪G - b, M⟫ ⟪Z, G⟫ + χ ⟪G - b, D⟫`. -/
def Lf (P : ℂ →L[ℝ] E) (r : ℝ) {α : ℝ} (χ : Cutoff α) (b : St → ℝ → E → E) (ω : Om) (z : E) : ℝ :=
  χ.χ ω.2.2 * (⟪obsG P ω - b ω.1 ω.2.2 z, Mn P ω.1 r ω.2.2 z⟫ * (⟪z - obsV P ω, obsG P ω⟫ / r) +
    ⟪obsG P ω - b ω.1 ω.2.2 z, Drn P ω.1 r ω.2.2 z⟫)

/-- Right side integrand: `(χ' + βχ) ⟪G - b, M⟫ + χ ⟪∂_y G - ∂_y b, M⟫`. -/
def Rf (P : ℂ →L[ℝ] E) (r : ℝ) {α : ℝ} (χ : Cutoff α) (b bD : St → ℝ → E → E) (ω : Om) (z : E) : ℝ :=
  (χ.χ' ω.2.2 + bet ω.2.1 ω.2.2 * χ.χ ω.2.2) * ⟪obsG P ω - b ω.1 ω.2.2 z, Mn P ω.1 r ω.2.2 z⟫ +
    χ.χ ω.2.2 * ⟪fG P 2 ω.1 ω.2.2 ω.2.1 - bD ω.1 ω.2.2 z, Mn P ω.1 r ω.2.2 z⟫

theorem measurable_stateE {G : St → ℝ → E → E} (hG : ∀ k, Measurable (Function.uncurry (G k))) :
    Measurable fun q : Om × E => G q.1.1 q.1.2.2 q.2 :=
  measurable_state_fun (G := fun k p => G k p.1 p.2) hG

theorem measurable_Lf (P : ℂ →L[ℝ] E) (r : ℝ) {α : ℝ} (χ : Cutoff α) {b : St → ℝ → E → E}
    (hbm : ∀ k, Measurable (Function.uncurry (b k))) : Measurable (Function.uncurry (Lf P r χ b)) := by
  have hχm : Measurable χ.χ := (continuous_iff_continuousAt.2 fun y => (χ.deriv y).continuousAt).measurable
  have hy : Measurable fun q : Om × E => q.1.2.2 := measurable_fst.snd.snd
  have hG : Measurable fun q : Om × E => obsG P q.1 := (measurable_obsG P).comp measurable_fst
  have hV : Measurable fun q : Om × E => obsV P q.1 := (measurable_obsV P).comp measurable_fst
  have hb := measurable_stateE hbm
  have hM := measurable_stateE (G := fun k y z => Mn P k r y z) fun k => measurable_Mn2 P k r
  have hD := measurable_stateE (G := fun k y z => Drn P k r y z) fun k => measurable_Drn2 P k r
  have h := (hχm.comp hy).mul (((Measurable.inner (𝕜 := ℝ) (hG.sub hb) hM).mul
    ((Measurable.inner (𝕜 := ℝ) (measurable_snd.sub hV) hG).div_const r)).add
    (Measurable.inner (𝕜 := ℝ) (hG.sub hb) hD))
  exact h

theorem measurable_Rf (P : ℂ →L[ℝ] E) (r : ℝ) {α : ℝ} (χ : Cutoff α) {b bD : St → ℝ → E → E}
    (hbm : ∀ k, Measurable (Function.uncurry (b k))) (hbDm : ∀ k, Measurable (Function.uncurry (bD k))) :
    Measurable (Function.uncurry (Rf P r χ b bD)) := by
  have hχm : Measurable χ.χ := (continuous_iff_continuousAt.2 fun y => (χ.deriv y).continuousAt).measurable
  have hy : Measurable fun q : Om × E => q.1.2.2 := measurable_fst.snd.snd
  have hx : Measurable fun q : Om × E => q.1.2.1 := measurable_fst.snd.fst
  have hG : Measurable fun q : Om × E => obsG P q.1 := (measurable_obsG P).comp measurable_fst
  have hG2 : Measurable fun q : Om × E => fG P 2 q.1.1 q.1.2.2 q.1.2.1 := by
    have h := (measurable_FyΩ 2).comp (measurable_fst : Measurable fun q : Om × E => q.1)
    have := P.continuous.measurable.comp h
    exact this
  have hb := measurable_stateE hbm
  have hbD := measurable_stateE hbDm
  have hM := measurable_stateE (G := fun k y z => Mn P k r y z) fun k => measurable_Mn2 P k r
  have hbet : Measurable fun q : Om × E => bet q.1.2.1 q.1.2.2 := by unfold bet; fun_prop
  have h := (((χ.cont'.measurable.comp hy).add (hbet.mul (hχm.comp hy))).mul
    (Measurable.inner (𝕜 := ℝ) (hG.sub hb) hM)).add
    ((hχm.comp hy).mul (Measurable.inner (𝕜 := ℝ) (hG2.sub hbD) hM))
  exact h

theorem norm_add_le_poly (R : ℝ) (hR : 0 ≤ R) (z : E) : ‖z‖ + R ≤ (1 + R) * (1 + ‖z‖) := by
  nlinarith [norm_nonneg z, mul_nonneg hR (norm_nonneg z)]

theorem Cutoff.zero_of_not_mem {α : ℝ} (χ : Cutoff α) {y : ℝ} (hy : y ∉ U01) : χ.χ y = 0 ∧ χ.χ' y = 0 :=
  χ.zero y fun h => hy ⟨by linarith [h.1, χ.hα0], by linarith [h.2, χ.hα0]⟩

theorem abs_Lf_le (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {α : ℝ} (χ : Cutoff α)
    {b : St → ℝ → E → E} {Bb : ℝ} (hBb : ∀ k y z, ‖b k y z‖ ≤ Bb) (ω : Om) (z : E) :
    |Lf P r χ b ω z| ≤ (((BG P 1 + Bb) * BG P 1 / r ^ 2 + (BG P 1 + Bb) * (2 + 3 * BG P 1) * (1 + 1 / r ^ 2)) *
      (1 + Rb P) ^ 2) * (1 + ‖z‖) ^ 2 := by
  have hRb : 0 ≤ Rb P := (norm_nonneg _).trans (norm_Vf_le P ω.1 0 0)
  have hB1 := BG_nonneg P 1
  have hBb0 : 0 ≤ Bb := (norm_nonneg _).trans (hBb ω.1 0 0)
  have hC0 : 0 ≤ 2 + 3 * BG P 1 := by positivity
  have hZ := norm_add_le_poly (Rb P) hRb z
  have hZ2 : (‖z‖ + Rb P) ^ 2 ≤ (1 + Rb P) ^ 2 * (1 + ‖z‖) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hZ 2
  have hone : 1 ≤ (1 + Rb P) ^ 2 * (1 + ‖z‖) ^ 2 := by
    have h1 : 1 ≤ (1 + Rb P) ^ 2 := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ (1 + ‖z‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg z])
    nlinarith
  by_cases hy : ω.2.2 ∈ U01
  · unfold Lf
    have hGb : ‖obsG P ω - b ω.1 ω.2.2 z‖ ≤ BG P 1 + Bb :=
      (norm_sub_le _ _).trans (add_le_add (norm_fG_le P 1 ω.1 ω.2.2 ω.2.1) (hBb _ _ _))
    have hG : ‖obsG P ω‖ ≤ BG P 1 := norm_fG_le P 1 ω.1 ω.2.2 ω.2.1
    have hM := norm_Mn_le_crude P ω.1 hr hy z
    have hD := norm_Drn_le_crude P ω.1 hr hr1 hy z
    have hw : ‖z - obsV P ω‖ ≤ ‖z‖ + Rb P := norm_sub_Vf_le P ω.1 ω.2.2 ω.2.1 z
    have t1 : |⟪obsG P ω - b ω.1 ω.2.2 z, Mn P ω.1 r ω.2.2 z⟫| ≤ (BG P 1 + Bb) * ((‖z‖ + Rb P) / r) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hGb hM (norm_nonneg _) (by positivity))
    have t2 : |⟪z - obsV P ω, obsG P ω⟫ / r| ≤ (‖z‖ + Rb P) * BG P 1 / r := by
      rw [abs_div, abs_of_pos hr]
      exact div_le_div_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul hw hG (norm_nonneg _) (by positivity))) hr.le
    have t3 : |⟪obsG P ω - b ω.1 ω.2.2 z, Drn P ω.1 r ω.2.2 z⟫| ≤
        (BG P 1 + Bb) * ((2 + 3 * BG P 1) * (1 + (‖z‖ + Rb P) ^ 2 / r ^ 2)) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hGb hD (norm_nonneg _) (by positivity))
    rw [abs_mul]
    have hχ := χ.bound ω.2.2
    have hprod : |⟪obsG P ω - b ω.1 ω.2.2 z, Mn P ω.1 r ω.2.2 z⟫ * (⟪z - obsV P ω, obsG P ω⟫ / r)| ≤
        (BG P 1 + Bb) * BG P 1 / r ^ 2 * (‖z‖ + Rb P) ^ 2 := by
      rw [abs_mul]
      calc _ ≤ (BG P 1 + Bb) * ((‖z‖ + Rb P) / r) * ((‖z‖ + Rb P) * BG P 1 / r) :=
            mul_le_mul t1 t2 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hsum := (abs_add_le _ _).trans (add_le_add hprod t3)
    have hR2 : 0 ≤ (‖z‖ + Rb P) ^ 2 := sq_nonneg _
    calc |χ.χ ω.2.2| * |⟪obsG P ω - b ω.1 ω.2.2 z, Mn P ω.1 r ω.2.2 z⟫ * (⟪z - obsV P ω, obsG P ω⟫ / r) +
          ⟪obsG P ω - b ω.1 ω.2.2 z, Drn P ω.1 r ω.2.2 z⟫|
        ≤ 1 * ((BG P 1 + Bb) * BG P 1 / r ^ 2 * (‖z‖ + Rb P) ^ 2 +
          (BG P 1 + Bb) * ((2 + 3 * BG P 1) * (1 + (‖z‖ + Rb P) ^ 2 / r ^ 2))) :=
          mul_le_mul hχ hsum (abs_nonneg _) zero_le_one
      _ = (BG P 1 + Bb) * BG P 1 / r ^ 2 * (‖z‖ + Rb P) ^ 2 +
          (BG P 1 + Bb) * (2 + 3 * BG P 1) * (1 + (‖z‖ + Rb P) ^ 2 / r ^ 2) := by ring
      _ ≤ (BG P 1 + Bb) * BG P 1 / r ^ 2 * ((1 + Rb P) ^ 2 * (1 + ‖z‖) ^ 2) +
          (BG P 1 + Bb) * (2 + 3 * BG P 1) * ((1 + Rb P) ^ 2 * (1 + ‖z‖) ^ 2 +
            (1 + Rb P) ^ 2 * (1 + ‖z‖) ^ 2 / r ^ 2) := by
          gcongr
      _ = _ := by ring
  · have h0 := (χ.zero_of_not_mem hy).1
    simp only [Lf, h0, zero_mul, abs_zero]
    positivity

theorem abs_Rf_le (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) {α : ℝ} (χ : Cutoff α)
    {b bD : St → ℝ → E → E} {Bb : ℝ} (hBb : ∀ k y z, ‖b k y z‖ ≤ Bb ∧ ‖bD k y z‖ ≤ Bb) (ω : Om)
    (hx : ω.2.1 ∈ U01) (hy : ω.2.2 ∈ U01) (z : E) :
    |Rf P r χ b bD ω z| ≤ (((χ.C' + 2) * (BG P 1 + Bb) + (BG P 2 + Bb)) / r * (1 + Rb P)) * (1 + ‖z‖) ^ 1 := by
  have hRb : 0 ≤ Rb P := (norm_nonneg _).trans (norm_Vf_le P ω.1 0 0)
  have hB1 := BG_nonneg P 1; have hB2 := BG_nonneg P 2
  have hBb0 : 0 ≤ Bb := (norm_nonneg _).trans (hBb ω.1 0 0).1
  have hC' : 0 ≤ χ.C' := (abs_nonneg _).trans (χ.bound' 0)
  have hZ := norm_add_le_poly (Rb P) hRb z
  unfold Rf
  have hGb : ‖obsG P ω - b ω.1 ω.2.2 z‖ ≤ BG P 1 + Bb :=
    (norm_sub_le _ _).trans (add_le_add (norm_fG_le P 1 ω.1 ω.2.2 ω.2.1) (hBb _ _ _).1)
  have hGb2 : ‖fG P 2 ω.1 ω.2.2 ω.2.1 - bD ω.1 ω.2.2 z‖ ≤ BG P 2 + Bb :=
    (norm_sub_le _ _).trans (add_le_add (norm_fG_le P 2 ω.1 ω.2.2 ω.2.1) (hBb _ _ _).2)
  have hM := norm_Mn_le_crude P ω.1 hr hy z
  have hχ := χ.bound ω.2.2
  have hχ' := χ.bound' ω.2.2
  have hbet := abs_bet_le ⟨hx.1.le, hx.2.le⟩ hy.1.le
  have t1 : |⟪obsG P ω - b ω.1 ω.2.2 z, Mn P ω.1 r ω.2.2 z⟫| ≤ (BG P 1 + Bb) * ((‖z‖ + Rb P) / r) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hGb hM (norm_nonneg _) (by positivity))
  have t2 : |⟪fG P 2 ω.1 ω.2.2 ω.2.1 - bD ω.1 ω.2.2 z, Mn P ω.1 r ω.2.2 z⟫| ≤
      (BG P 2 + Bb) * ((‖z‖ + Rb P) / r) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hGb2 hM (norm_nonneg _) (by positivity))
  have hc : |χ.χ' ω.2.2 + bet ω.2.1 ω.2.2 * χ.χ ω.2.2| ≤ χ.C' + 2 := by
    refine (abs_add_le _ _).trans (add_le_add hχ' ?_)
    rw [abs_mul]
    calc |bet ω.2.1 ω.2.2| * |χ.χ ω.2.2| ≤ 2 * 1 := mul_le_mul hbet hχ (abs_nonneg _) zero_le_two
      _ = 2 := mul_one _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hzr : 0 ≤ (‖z‖ + Rb P) / r := by positivity
  calc |χ.χ' ω.2.2 + bet ω.2.1 ω.2.2 * χ.χ ω.2.2| * |⟪obsG P ω - b ω.1 ω.2.2 z, Mn P ω.1 r ω.2.2 z⟫| +
        |χ.χ ω.2.2| * |⟪fG P 2 ω.1 ω.2.2 ω.2.1 - bD ω.1 ω.2.2 z, Mn P ω.1 r ω.2.2 z⟫|
      ≤ (χ.C' + 2) * ((BG P 1 + Bb) * ((‖z‖ + Rb P) / r)) + 1 * ((BG P 2 + Bb) * ((‖z‖ + Rb P) / r)) :=
        add_le_add (mul_le_mul hc t1 (abs_nonneg _) (by positivity))
          (mul_le_mul hχ t2 (abs_nonneg _) zero_le_one)
    _ = ((χ.C' + 2) * (BG P 1 + Bb) + (BG P 2 + Bb)) / r * (‖z‖ + Rb P) := by ring
    _ ≤ ((χ.C' + 2) * (BG P 1 + Bb) + (BG P 2 + Bb)) / r * ((1 + Rb P) * (1 + ‖z‖)) := by gcongr
    _ = _ := by ring

/-- **Integration by parts in `y`, averaged over the noisy law.** -/
theorem ibp_nuR (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {α : ℝ} (χ : Cutoff α)
    {b bD : St → ℝ → E → E} (hb : ∀ k, SmoothB (b k) (bD k)) {Bb : ℝ}
    (hBb : ∀ k y z, ‖b k y z‖ ≤ Bb ∧ ‖bD k y z‖ ≤ Bb) :
    ∫ q, Lf P r χ b q.1 (Qn P q) ∂(nuR E r) = -r * ∫ q, Rf P r χ b bD q.1 (Qn P q) ∂(nuR E r) := by
  have hbm : ∀ k, Measurable (Function.uncurry (b k)) := fun k => (hb k).meas
  have hbDm : ∀ k, Measurable (Function.uncurry (bD k)) := fun k => (hb k).measD
  have hLb : ∀ ω : Om, ω.2.1 ∈ U01 → ω.2.2 ∈ U01 → ∀ z, |Lf P r χ b ω z| ≤
      (((BG P 1 + Bb) * BG P 1 / r ^ 2 + (BG P 1 + Bb) * (2 + 3 * BG P 1) * (1 + 1 / r ^ 2)) *
        (1 + Rb P) ^ 2) * (1 + ‖z‖) ^ 2 :=
    fun ω _ _ z => abs_Lf_le P hr hr1 χ (fun k y z => (hBb k y z).1) ω z
  have hRb := fun ω hx hy z => abs_Rf_le P hr χ hBb ω hx hy z
  rw [integral_nuR_explicit P hr (measurable_Lf P r χ hbm) hLb,
    integral_nuR_explicit P hr (measurable_Rf P r χ hbm hbDm) hRb, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mu3_swap P k hr (measurable_kernelF P k r (measurable_Lf P r χ hbm)) (kernel_bound_of hr hLb),
    integral_mu3_swap P k hr (measurable_kernelF P k r (measurable_Rf P r χ hbm hbDm)) (kernel_bound_of hr hRb)]
  rw [show -r * ((Fintype.card St : ℝ)⁻¹ * ∫ x in U01, ∫ z, ∫ y in U01,
      Kn P k r y x z * Rf P r χ b bD (k, (x, y)) z) = (Fintype.card St : ℝ)⁻¹ * ∫ x in U01, ∫ z,
      -r * ∫ y in U01, Kn P k r y x z * Rf P r χ b bD (k, (x, y)) z by
    rw [← integral_const_mul]
    simp only [← integral_const_mul]
    ring_nf]
  congr 1
  refine setIntegral_congr_fun measurableSet_U01 fun x hx => ?_
  congr 1; funext z
  exact ibp_y P k hr hr1 χ (hb k) hx z

end RiemannCurve
