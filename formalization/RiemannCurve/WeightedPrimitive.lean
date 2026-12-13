import RiemannCurve.ThetaPrimitive
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Weighted primitives `F_{i,y}(z) = ∫₀^z (1 + y ζ)^{-3/2} dFᵢ(ζ)` (eq. (2.2))

They are defined on the disc `|z - 1/2| < 3/4` by integration by parts,
`F_{i,y} = w_y Fᵢ - ∫₀^z w_y' Fᵢ`, the last primitive being taken term by term. -/
noncomputable section
namespace RiemannCurve
open Complex Set Metric
open scoped ComplexConjugate Real

/-- The disc carrying the weights. -/
def wdisc : Set ℂ := ball (1 / 2 : ℂ) (3 / 4)

theorem isOpen_wdisc : IsOpen wdisc := isOpen_ball

theorem re_gt_of_mem_wdisc {z : ℂ} (hz : z ∈ wdisc) : -1 / 4 < z.re := by
  have h := (abs_re_le_norm (z - 1 / 2)).trans_lt (mem_ball_iff_norm.mp hz)
  simp only [sub_re, div_ofNat_re, one_re] at h
  linarith [(abs_lt.mp h).1]

theorem norm_lt_of_mem_wdisc {z : ℂ} (hz : z ∈ wdisc) : ‖z‖ < 5 / 4 := by
  have h := mem_ball_iff_norm.mp hz
  calc ‖z‖ = ‖(z - 1 / 2) + 1 / 2‖ := by ring_nf
    _ ≤ ‖z - 1 / 2‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
    _ < 3 / 4 + 1 / 2 := by
        have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [this]; linarith
    _ = 5 / 4 := by norm_num

/-- A parameter in `[0, 1]`. -/
def Par (y : ℝ) : Prop := 0 ≤ y ∧ y ≤ 1

theorem re_base_ge {y : ℝ} (hy : Par y) {z : ℂ} (hz : z ∈ wdisc) : 3 / 4 ≤ (1 + y * z).re := by
  have := re_gt_of_mem_wdisc hz
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  nlinarith [hy.1, hy.2]

theorem base_mem_slitPlane {y : ℝ} (hy : Par y) {z : ℂ} (hz : z ∈ wdisc) :
    1 + y * z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (by linarith [re_base_ge hy hz]))

theorem norm_base_ge {y : ℝ} (hy : Par y) {z : ℂ} (hz : z ∈ wdisc) : 3 / 4 ≤ ‖1 + y * z‖ :=
  (re_base_ge hy hz).trans (re_le_norm _)

/-- The weight `w_y(z) = (1 + y z)^{-3/2}`. -/
def wt (y : ℝ) (z : ℂ) : ℂ := (1 + y * z) ^ (-(3 / 2 : ℂ))

/-- Its derivative. -/
def wt' (y : ℝ) (z : ℂ) : ℂ := -(3 / 2) * (1 + y * z) ^ (-(5 / 2 : ℂ)) * y

theorem hasDerivAt_wt {y : ℝ} (hy : Par y) {z : ℂ} (hz : z ∈ wdisc) :
    HasDerivAt (wt y) (wt' y z) z := by
  have h1 : HasDerivAt (fun w : ℂ => 1 + y * w) y z :=
    (((hasDerivAt_id' z).const_mul (y : ℂ)).const_add 1).congr_deriv (mul_one _)
  have := h1.cpow_const (c := -(3 / 2 : ℂ)) (base_mem_slitPlane hy hz)
  rw [show (-(3 / 2 : ℂ)) - 1 = -(5 / 2) by norm_num] at this
  exact this

theorem continuousOn_wt {y : ℝ} (hy : Par y) : ContinuousOn (wt y) wdisc :=
  fun _ hz => (hasDerivAt_wt hy hz).continuousAt.continuousWithinAt

theorem differentiableOn_wt' {y : ℝ} (hy : Par y) : DifferentiableOn ℂ (wt' y) wdisc := by
  intro z hz
  have h1 : HasDerivAt (fun w : ℂ => 1 + y * w) y z :=
    (((hasDerivAt_id' z).const_mul (y : ℂ)).const_add 1).congr_deriv (mul_one _)
  exact (((h1.cpow_const (c := -(5 / 2 : ℂ)) (base_mem_slitPlane hy hz)).const_mul
    (-(3 / 2 : ℂ))).mul_const (y : ℂ)).differentiableAt.differentiableWithinAt

/-- The bound for the weight derivative. -/
def Cw : ℝ := 3 / 2 * (3 / 4 : ℝ) ^ (-(5 / 2 : ℝ))

theorem Cw_nonneg : 0 ≤ Cw := by unfold Cw; positivity

theorem norm_wt'_le {y : ℝ} (hy : Par y) {z : ℂ} (hz : z ∈ wdisc) : ‖wt' y z‖ ≤ Cw := by
  have hb := norm_base_ge hy hz
  rw [wt', norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hy.1,
    show (-(5 / 2 : ℂ)) = ((-(5 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
  have h1 : ‖1 + (y : ℂ) * z‖ ^ (-(5 / 2 : ℝ)) ≤ (3 / 4 : ℝ) ^ (-(5 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hb (by norm_num)
  have h2 : ‖(-(3 / 2 : ℂ))‖ = 3 / 2 := by norm_num
  rw [h2, Cw]
  calc 3 / 2 * ‖1 + (y : ℂ) * z‖ ^ (-(5 / 2 : ℝ)) * y
      ≤ 3 / 2 * (3 / 4 : ℝ) ^ (-(5 / 2 : ℝ)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hy.2 hy.1 (by positivity)
    _ = _ := mul_one _

/-! ## Term primitives -/

/-- The integrand of the correction term. -/
def corrIntegrand (y μ : ℝ) (ζ : ℂ) : ℂ := wt' y ζ * expPrim μ ζ

/-- `∫₀^z w_y'(ζ) E_μ(ζ) dζ` via wedge integrals from the centre `1/2`. -/
def termQ (y μ : ℝ) (z : ℂ) : ℂ :=
  wedgeIntegral (1 / 2) z (corrIntegrand y μ) - wedgeIntegral (1 / 2) 0 (corrIntegrand y μ)

theorem termQ_zero (y μ : ℝ) : termQ y μ 0 = 0 := sub_self _

theorem differentiableOn_corrIntegrand {y : ℝ} (hy : Par y) (μ : ℝ) :
    DifferentiableOn ℂ (corrIntegrand y μ) wdisc :=
  (differentiableOn_wt' hy).mul (fun z _ => (hasDerivAt_expPrim μ z).differentiableAt.differentiableWithinAt)

theorem hasDerivAt_termQ {y : ℝ} (hy : Par y) (μ : ℝ) {z : ℂ} (hz : z ∈ wdisc) :
    HasDerivAt (termQ y μ) (corrIntegrand y μ z) z := by
  have hd := differentiableOn_corrIntegrand hy μ
  have := IsConservativeOn.hasDerivAt_wedgeIntegral (c := 1 / 2) (r := 3 / 4)
    (f_cont := hd.continuousOn) (hz := hz) hd.isConservativeOn
  exact this.sub_const _

theorem continuousOn_termQ {y : ℝ} (hy : Par y) (μ : ℝ) : ContinuousOn (termQ y μ) wdisc :=
  fun _ hz => (hasDerivAt_termQ hy μ hz).continuousAt.continuousWithinAt

/-- The wedge path from `1/2` to `z ∈ wdisc ∩ closedUHP` stays there. -/
theorem wedge_horiz_mem {z : ℂ} (hz : z ∈ wdisc) {x : ℝ} (hx : x ∈ Set.uIoc (1 / 2 : ℝ) z.re) :
    ((x : ℂ) + (1 / 2 : ℂ).im * I) ∈ wdisc ∩ closedUHP := by
  have hre : |z.re - 1 / 2| < 3 / 4 := by
    have h := (abs_re_le_norm (z - 1 / 2)).trans_lt (mem_ball_iff_norm.mp hz)
    simpa using h
  have hx' : |x - 1 / 2| ≤ |z.re - 1 / 2| := by
    rcases le_total (1 / 2 : ℝ) z.re with h | h
    · rw [Set.uIoc_of_le h] at hx
      rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]; linarith [hx.2]
    · rw [Set.uIoc_of_ge h] at hx
      rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]; linarith [hx.1]
  refine ⟨?_, ?_⟩
  · rw [wdisc, mem_ball_iff_norm]
    have : (x : ℂ) + (1 / 2 : ℂ).im * I - 1 / 2 = ((x - 1 / 2 : ℝ) : ℂ) := by
      simp
    rw [this, norm_real, Real.norm_eq_abs]; linarith
  · simp [closedUHP]

theorem wedge_vert_mem {z : ℂ} (hz : z ∈ wdisc) (hz' : 0 ≤ z.im) {t : ℝ}
    (ht : t ∈ Set.uIoc (1 / 2 : ℂ).im z.im) : ((z.re : ℂ) + t * I) ∈ wdisc ∩ closedUHP := by
  have h0 : (1 / 2 : ℂ).im = 0 := by simp
  rw [h0] at ht
  rcases hz'.eq_or_lt with h | h
  · rw [← h, Set.uIoc_of_le le_rfl, Set.Ioc_self] at ht; exact absurd ht (Set.notMem_empty t)
  rw [Set.uIoc_of_le h.le] at ht
  refine ⟨?_, ?_⟩
  · rw [wdisc, mem_ball_iff_norm] at hz ⊢
    have e1 : ‖(z.re : ℂ) + t * I - 1 / 2‖ ^ 2 = (z.re - 1 / 2) ^ 2 + t ^ 2 := by
      rw [← normSq_eq_norm_sq]; simp [normSq_apply]; ring
    have e2 : ‖z - 1 / 2‖ ^ 2 = (z.re - 1 / 2) ^ 2 + z.im ^ 2 := by
      rw [← normSq_eq_norm_sq]; simp [normSq_apply]; ring
    have ht2 : t ^ 2 ≤ z.im ^ 2 := by nlinarith [ht.1, ht.2]
    have hlt : ‖(z.re : ℂ) + t * I - 1 / 2‖ ^ 2 < (3 / 4) ^ 2 := by
      rw [e1]; nlinarith [norm_nonneg (z - 1 / 2)]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlt
  · simp [closedUHP]; linarith [ht.1]

theorem norm_wedge_le {f : ℂ → ℂ} {B : ℝ} (hB : ∀ ζ ∈ wdisc ∩ closedUHP, ‖f ζ‖ ≤ B)
    {z : ℂ} (hz : z ∈ wdisc) (hz' : 0 ≤ z.im) : ‖wedgeIntegral (1 / 2) z f‖ ≤ 2 * B := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB (1 / 2) ⟨mem_ball_self (by norm_num), by simp [closedUHP]⟩)
  have hre : |z.re - 1 / 2| < 3 / 4 := by
    have h := (abs_re_le_norm (z - 1 / 2)).trans_lt (mem_ball_iff_norm.mp hz)
    simpa using h
  have him : |z.im| < 3 / 4 := by
    have h := (abs_im_le_norm (z - 1 / 2)).trans_lt (mem_ball_iff_norm.mp hz)
    simpa using h
  rw [wedgeIntegral]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖∫ x : ℝ in (1 / 2 : ℂ).re..z.re, f (x + (1 / 2 : ℂ).im * I)‖ ≤ B * |z.re - (1 / 2 : ℂ).re| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => hB _ (wedge_horiz_mem hz (by simpa using hx)))
  have h2 : ‖∫ t : ℝ in (1 / 2 : ℂ).im..z.im, f (z.re + t * I)‖ ≤ B * |z.im - (1 / 2 : ℂ).im| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => hB _ (wedge_vert_mem hz hz' ht))
  rw [norm_smul, norm_I, one_mul]
  have e1 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have e2 : (1 / 2 : ℂ).im = 0 := by simp
  have hre' : |z.re - (1 / 2 : ℂ).re| < 3 / 4 := by rw [e1]; exact hre
  have him' : |z.im - (1 / 2 : ℂ).im| < 3 / 4 := by rw [e2, sub_zero]; exact him
  nlinarith [mul_le_mul_of_nonneg_left hre'.le B0, mul_le_mul_of_nonneg_left him'.le B0]

theorem norm_termQ_le {y : ℝ} (hy : Par y) (i : Ix) (n : ℤ) {z : ℂ} (hz : z ∈ wdisc)
    (hz' : 0 ≤ z.im) : ‖sgn i n * termQ y (mu i n) z‖ ≤ 4 * Cw * maj (5 / 4) n := by
  rw [norm_mul, norm_sgn, one_mul]
  have hB : ∀ ζ ∈ wdisc ∩ closedUHP, ‖corrIntegrand y (mu i n) ζ‖ ≤ Cw * maj (5 / 4) n := by
    intro ζ hζ
    rw [corrIntegrand, norm_mul]
    have h := norm_term_le_maj i n (R := 5 / 4) (norm_lt_of_mem_wdisc hζ.1).le hζ.2
    rw [norm_mul, norm_sgn, one_mul] at h
    exact mul_le_mul (norm_wt'_le hy hζ.1) h (norm_nonneg _) Cw_nonneg
  have h0 : (0 : ℂ) ∈ wdisc := by simp [wdisc]; norm_num
  calc ‖termQ y (mu i n) z‖ ≤ ‖wedgeIntegral (1 / 2) z (corrIntegrand y (mu i n))‖
        + ‖wedgeIntegral (1 / 2) 0 (corrIntegrand y (mu i n))‖ := norm_sub_le _ _
    _ ≤ 2 * (Cw * maj (5 / 4) n) + 2 * (Cw * maj (5 / 4) n) :=
        add_le_add (norm_wedge_le hB hz hz') (norm_wedge_le hB h0 (by simp))
    _ = 4 * Cw * maj (5 / 4) n := by ring

/-! ## The weighted primitive -/

/-- `F_{i,y}`. -/
def wPrim (i : Ix) (y : ℝ) (z : ℂ) : ℂ :=
  wt y z * thetaPrim i z - ∑' n : ℤ, sgn i n * termQ y (mu i n) z

theorem wPrim_zero (i : Ix) (y : ℝ) : wPrim i y 0 = 0 := by
  simp [wPrim, thetaPrim_zero, termQ_zero]

theorem summable_maj' (C : ℝ) : Summable (fun n => C * maj (5 / 4) n) :=
  (summable_maj _).mul_left C

theorem continuousOn_wPrim (i : Ix) {y : ℝ} (hy : Par y) :
    ContinuousOn (wPrim i y) (wdisc ∩ closedUHP) := by
  refine ((continuousOn_wt hy).mono inter_subset_left).mul
    ((continuousOn_thetaPrim i).mono inter_subset_right) |>.sub ?_
  refine continuousOn_tsum (fun n => ((continuousOn_termQ hy _).mono inter_subset_left).const_smul
    (sgn i n)) (summable_maj' (4 * Cw)) (fun n z hz => ?_)
  simpa using norm_termQ_le hy i n hz.1 hz.2

theorem hasDerivAt_wPrim (i : Ix) {y : ℝ} (hy : Par y) {z : ℂ} (hz : z ∈ wdisc) (him : 0 < z.im) :
    HasDerivAt (wPrim i y) (wt y z * theta i z) z := by
  set U : Set ℂ := wdisc ∩ {w | 0 < w.im} with hU
  have hUo : IsOpen U := isOpen_wdisc.inter (isOpen_lt continuous_const continuous_im)
  have hzU : z ∈ U := ⟨hz, him⟩
  have hd : ∀ n : ℤ, DifferentiableOn ℂ (fun w => sgn i n * termQ y (mu i n) w) U :=
    fun n w hw => ((hasDerivAt_termQ hy _ hw.1).differentiableAt.const_mul _).differentiableWithinAt
  have hb : ∀ (n : ℤ) (w : ℂ), w ∈ U → ‖sgn i n * termQ y (mu i n) w‖ ≤ 4 * Cw * maj (5 / 4) n :=
    fun n w hw => norm_termQ_le hy i n hw.1 hw.2.le
  have hdiff := differentiableOn_tsum_of_summable_norm (summable_maj' _) hd hUo hb
  have hsum := hasSum_deriv_of_summable_norm (summable_maj' _) hd hUo hb hzU
  have hderiv : ∀ n : ℤ, deriv (fun w => sgn i n * termQ y (mu i n) w) z
      = wt' y z * (sgn i n * expPrim (mu i n) z) := by
    intro n; rw [((hasDerivAt_termQ hy _ hz).const_mul _).deriv, corrIntegrand]; ring
  simp only [hderiv] at hsum
  have hF : HasSum (fun n => sgn i n * expPrim (mu i n) z) (thetaPrim i z) := by
    refine (Summable.of_norm_bounded (summable_maj (‖z‖)) (fun n => ?_)).hasSum
    exact norm_term_le_maj i n le_rfl him.le
  have heq := hsum.unique (hF.mul_left (wt' y z))
  have hT : HasDerivAt (fun w => ∑' n : ℤ, sgn i n * termQ y (mu i n) w) (wt' y z * thetaPrim i z) z := by
    rw [← heq]
    exact ((hdiff z hzU).differentiableAt (hUo.mem_nhds hzU)).hasDerivAt
  have hP := ((hasDerivAt_wt hy hz).mul (hasDerivAt_thetaPrim i him)).sub hT
  rw [show wt' y z * thetaPrim i z + wt y z * theta i z - wt' y z * thetaPrim i z
    = wt y z * theta i z by ring] at hP
  exact hP

end RiemannCurve
