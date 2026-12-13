import RiemannCurve.LemmaTheta

/-! # The cusp estimate (eq. (8.1)): `|F_{4,y}(t)| ≤ C t^{3/2}`

We use Lemma 2.1 with `i = 4`: the increments of `F_{4,y}` over `[1/(a+1), 1/a]` carry the
phases `e^{π i a/4}` of period `8`, and their amplitudes vary like `a^{-5/2}`. -/
noncomputable section
namespace RiemannCurve
open Complex Set Metric Filter Topology
open scoped ComplexConjugate Real

/-! ## Uniform bounds -/

/-- The sum of the majorant. -/
def Smaj : ℝ := ∑' n, maj (5 / 4) n

theorem Smaj_nonneg : 0 ≤ Smaj :=
  tsum_nonneg (fun n => by unfold maj; positivity)

theorem norm_thetaPrim_le (i : Ix) {z : ℂ} (hz : z ∈ wdisc) (hz' : 0 ≤ z.im) :
    ‖thetaPrim i z‖ ≤ Smaj :=
  tsum_of_norm_bounded (summable_maj _).hasSum
    (fun n => norm_term_le_maj i n (norm_lt_of_mem_wdisc hz).le hz')

theorem norm_base_cpow_le {y : ℝ} (hy : Par y) {z : ℂ} (hz : z ∈ wdisc) {r : ℝ} (hr : r ≤ 0) :
    ‖(1 + (y : ℂ) * z) ^ ((r : ℝ) : ℂ)‖ ≤ (3 / 4 : ℝ) ^ r := by
  rw [norm_cpow_real]
  exact Real.rpow_le_rpow_of_nonpos (by norm_num) (norm_base_ge hy hz) hr

theorem norm_wt_le {y : ℝ} (hy : Par y) {z : ℂ} (hz : z ∈ wdisc) :
    ‖wt y z‖ ≤ (3 / 4 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have := norm_base_cpow_le hy hz (r := -(3 / 2)) (by norm_num)
  simpa [wt] using this

/-- A uniform bound for all weighted primitives. -/
def Mw : ℝ := (3 / 4 : ℝ) ^ (-(3 / 2 : ℝ)) * Smaj + 4 * Cw * Smaj

theorem norm_wPrim_le (i : Ix) {y : ℝ} (hy : Par y) {z : ℂ} (hz : z ∈ wdisc) (hz' : 0 ≤ z.im) :
    ‖wPrim i y z‖ ≤ Mw := by
  unfold wPrim Mw
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (norm_wt_le hy hz) (norm_thetaPrim_le i hz hz') (norm_nonneg _) (by positivity)
  · refine tsum_of_norm_bounded (((summable_maj _).hasSum).mul_left (4 * Cw)) (fun n => ?_)
    exact norm_termQ_le hy i n hz hz'

/-! ## Lipschitz dependence on the parameter -/

theorem hasDerivAt_base_cpow (c : ℂ) {ζ : ℂ} (hζ : ζ ∈ wdisc) {s : ℝ} (hs : Par s) :
    HasDerivAt (fun x : ℝ => (1 + (x : ℂ) * ζ) ^ c) (c * (1 + (s : ℂ) * ζ) ^ (c - 1) * ζ) s := by
  have h1 : HasDerivAt (fun w : ℂ => 1 + w * ζ) ζ (s : ℂ) :=
    (((hasDerivAt_id' (s : ℂ)).mul_const ζ).const_add 1).congr_deriv (one_mul _)
  exact (h1.cpow_const (base_mem_slitPlane hs hζ)).comp_ofReal

/-- Lipschitz constant of `y ↦ w_y`. -/
def L1 : ℝ := 3 / 2 * (3 / 4 : ℝ) ^ (-(5 / 2 : ℝ)) * (5 / 4)
/-- Lipschitz constant of `y ↦ w_y'`. -/
def L2 : ℝ := 3 / 2 * (5 / 2 * (3 / 4 : ℝ) ^ (-(7 / 2 : ℝ)) * (5 / 4) + (3 / 4 : ℝ) ^ (-(5 / 2 : ℝ)))

theorem wt_lip {y y' : ℝ} (hy : Par y) (hy' : Par y') {ζ : ℂ} (hζ : ζ ∈ wdisc) :
    ‖wt y' ζ - wt y ζ‖ ≤ L1 * |y' - y| := by
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ => wt x ζ)
      (-(3 / 2 : ℂ) * (1 + (x : ℂ) * ζ) ^ (-(3 / 2 : ℂ) - 1) * ζ) (Icc 0 1) x :=
    fun x hx => (hasDerivAt_base_cpow _ hζ hx).hasDerivWithinAt
  have hb : ∀ x ∈ Icc (0 : ℝ) 1, ‖-(3 / 2 : ℂ) * (1 + (x : ℂ) * ζ) ^ (-(3 / 2 : ℂ) - 1) * ζ‖ ≤ L1 := by
    intro x hx
    rw [show (-(3 / 2 : ℂ) - 1) = ((-(5 / 2) : ℝ) : ℂ) by push_cast; ring, norm_mul, norm_mul]
    have h1 := norm_base_cpow_le hx hζ (r := -(5 / 2)) (by norm_num)
    have h2 := (norm_lt_of_mem_wdisc hζ).le
    have h3 : ‖(-(3 / 2 : ℂ))‖ = 3 / 2 := by norm_num
    rw [h3, L1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (norm_nonneg _) (by positivity)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc 0 1) hy hy'
  simpa [Real.norm_eq_abs] using this

theorem wt'_lip {y y' : ℝ} (hy : Par y) (hy' : Par y') {ζ : ℂ} (hζ : ζ ∈ wdisc) :
    ‖wt' y' ζ - wt' y ζ‖ ≤ L2 * |y' - y| := by
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ => wt' x ζ)
      (-(3 / 2 : ℂ) * ((-(5 / 2 : ℂ)) * (1 + (x : ℂ) * ζ) ^ (-(5 / 2 : ℂ) - 1) * ζ * x
        + (1 + (x : ℂ) * ζ) ^ (-(5 / 2 : ℂ)) * 1)) (Icc 0 1) x := by
    intro x hx
    have h1 := hasDerivAt_base_cpow (-(5 / 2 : ℂ)) hζ hx
    have h2 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := hasDerivAt_id _ |>.ofReal_comp
    have := (h1.mul h2).const_mul (-(3 / 2 : ℂ))
    have e : (fun x : ℝ => wt' x ζ) = fun x : ℝ => -(3 / 2 : ℂ) * ((1 + (x : ℂ) * ζ) ^ (-(5 / 2 : ℂ)) * (x : ℂ)) := by
      funext x; simp only [wt']; ring
    rw [e]; exact this.hasDerivWithinAt
  have hb : ∀ x ∈ Icc (0 : ℝ) 1, ‖-(3 / 2 : ℂ) * ((-(5 / 2 : ℂ)) * (1 + (x : ℂ) * ζ) ^ (-(5 / 2 : ℂ) - 1)
      * ζ * x + (1 + (x : ℂ) * ζ) ^ (-(5 / 2 : ℂ)) * 1)‖ ≤ L2 := by
    intro x hx
    rw [show (-(5 / 2 : ℂ) - 1) = ((-(7 / 2) : ℝ) : ℂ) by push_cast; ring,
      show (-(5 / 2 : ℂ)) = ((-(5 / 2) : ℝ) : ℂ) by push_cast; ring]
    have h1 := norm_base_cpow_le hx hζ (r := -(7 / 2)) (by norm_num)
    have h1' := norm_base_cpow_le hx hζ (r := -(5 / 2)) (by norm_num)
    have h2 := (norm_lt_of_mem_wdisc hζ).le
    have hx1 : ‖((x : ℝ) : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg hx.1]; exact hx.2
    rw [L2, norm_mul, mul_one]
    have h3 : ‖(-(3 / 2 : ℂ))‖ = 3 / 2 := by norm_num
    rw [h3]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (norm_add_le _ _).trans (add_le_add ?_ h1')
    rw [norm_mul, norm_mul, norm_mul]
    have h4 : ‖(((-(5 / 2) : ℝ)) : ℂ)‖ = 5 / 2 := by rw [norm_real]; norm_num
    rw [h4]
    calc 5 / 2 * ‖(1 + (x : ℂ) * ζ) ^ (((-(7 / 2) : ℝ)) : ℂ)‖ * ‖ζ‖ * ‖((x : ℝ) : ℂ)‖
        ≤ 5 / 2 * (3 / 4 : ℝ) ^ (-(7 / 2) : ℝ) * (5 / 4) * 1 := by
          gcongr
    _ = _ := by ring
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc 0 1) hy hy'
  simpa [Real.norm_eq_abs, wt'] using this

/-- The wedge path from `1/2` stays in the disc (closed intervals). -/
theorem horiz_mem {z : ℂ} (hz : z ∈ wdisc) {x : ℝ} (hx : x ∈ Set.uIcc (1 / 2 : ℝ) z.re) :
    ((x : ℂ) + (1 / 2 : ℂ).im * I) ∈ wdisc := by
  have hre : |z.re - 1 / 2| < 3 / 4 := by
    have h := (abs_re_le_norm (z - 1 / 2)).trans_lt (mem_ball_iff_norm.mp hz)
    simpa using h
  have hx' : |x - 1 / 2| ≤ |z.re - 1 / 2| := by
    rcases le_total (1 / 2 : ℝ) z.re with h | h
    · rw [Set.uIcc_of_le h] at hx
      rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]; linarith [hx.2]
    · rw [Set.uIcc_of_ge h] at hx
      rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]; linarith [hx.1]
  rw [wdisc, mem_ball_iff_norm]
  have : (x : ℂ) + (1 / 2 : ℂ).im * I - 1 / 2 = ((x - 1 / 2 : ℝ) : ℂ) := by simp
  rw [this, norm_real, Real.norm_eq_abs]; linarith

theorem vert_mem {z : ℂ} (hz : z ∈ wdisc) {t : ℝ} (ht : t ∈ Set.uIcc (1 / 2 : ℂ).im z.im) :
    ((z.re : ℂ) + t * I) ∈ wdisc := by
  have h0 : (1 / 2 : ℂ).im = 0 := by simp
  rw [h0] at ht
  have ht2 : t ^ 2 ≤ z.im ^ 2 := by
    rcases le_total 0 z.im with h | h
    · rw [Set.uIcc_of_le h] at ht; nlinarith [ht.1, ht.2]
    · rw [Set.uIcc_of_ge h] at ht; nlinarith [ht.1, ht.2]
  rw [wdisc, mem_ball_iff_norm] at hz ⊢
  have e1 : ‖(z.re : ℂ) + t * I - 1 / 2‖ ^ 2 = (z.re - 1 / 2) ^ 2 + t ^ 2 := by
    rw [← normSq_eq_norm_sq]; simp [normSq_apply]; ring
  have e2 : ‖z - 1 / 2‖ ^ 2 = (z.re - 1 / 2) ^ 2 + z.im ^ 2 := by
    rw [← normSq_eq_norm_sq]; simp [normSq_apply]; ring
  have hlt : ‖(z.re : ℂ) + t * I - 1 / 2‖ ^ 2 < (3 / 4) ^ 2 := by
    rw [e1]; nlinarith [norm_nonneg (z - 1 / 2)]
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlt

theorem wedge_sub {f g : ℂ → ℂ} (hf : ContinuousOn f wdisc) (hg : ContinuousOn g wdisc) {z : ℂ}
    (hz : z ∈ wdisc) : wedgeIntegral (1 / 2) z f - wedgeIntegral (1 / 2) z g
      = wedgeIntegral (1 / 2) z (fun ζ => f ζ - g ζ) := by
  have hpath1 : ContinuousOn (fun x : ℝ => (x : ℂ) + (1 / 2 : ℂ).im * I) (Set.uIcc (1 / 2 : ℂ).re z.re) :=
    (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + (1 / 2 : ℂ).im * I)).continuousOn
  have hpath2 : ContinuousOn (fun t : ℝ => (z.re : ℂ) + t * I) (Set.uIcc (1 / 2 : ℂ).im z.im) :=
    (by fun_prop : Continuous (fun t : ℝ => (z.re : ℂ) + t * I)).continuousOn
  have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have m1 : MapsTo (fun x : ℝ => (x : ℂ) + (1 / 2 : ℂ).im * I) (Set.uIcc (1 / 2 : ℂ).re z.re) wdisc :=
    fun x hx => horiz_mem hz (by rwa [hre] at hx)
  have m2 : MapsTo (fun t : ℝ => (z.re : ℂ) + t * I) (Set.uIcc (1 / 2 : ℂ).im z.im) wdisc :=
    fun t ht => vert_mem hz ht
  have i1 := (hf.comp hpath1 m1).intervalIntegrable (μ := MeasureTheory.volume)
  have i2 := (hg.comp hpath1 m1).intervalIntegrable (μ := MeasureTheory.volume)
  have i3 := (hf.comp hpath2 m2).intervalIntegrable (μ := MeasureTheory.volume)
  have i4 := (hg.comp hpath2 m2).intervalIntegrable (μ := MeasureTheory.volume)
  have e1 : (∫ x : ℝ in (1 / 2 : ℂ).re..z.re, (f (x + (1 / 2 : ℂ).im * I) - g (x + (1 / 2 : ℂ).im * I)))
      = (∫ x : ℝ in (1 / 2 : ℂ).re..z.re, f (x + (1 / 2 : ℂ).im * I))
        - ∫ x : ℝ in (1 / 2 : ℂ).re..z.re, g (x + (1 / 2 : ℂ).im * I) :=
    intervalIntegral.integral_sub i1 i2
  have e2 : (∫ t : ℝ in (1 / 2 : ℂ).im..z.im, (f (z.re + t * I) - g (z.re + t * I)))
      = (∫ t : ℝ in (1 / 2 : ℂ).im..z.im, f (z.re + t * I))
        - ∫ t : ℝ in (1 / 2 : ℂ).im..z.im, g (z.re + t * I) :=
    intervalIntegral.integral_sub i3 i4
  simp only [wedgeIntegral]
  rw [e1, e2, smul_sub]
  abel

theorem termQ_lip {y y' : ℝ} (hy : Par y) (hy' : Par y') (i : Ix) (n : ℤ) {z : ℂ} (hz : z ∈ wdisc)
    (hz' : 0 ≤ z.im) :
    ‖sgn i n * termQ y' (mu i n) z - sgn i n * termQ y (mu i n) z‖ ≤ 4 * (L2 * |y' - y|) * maj (5 / 4) n := by
  rw [← mul_sub, norm_mul, norm_sgn, one_mul]
  have hc' := (differentiableOn_corrIntegrand hy' (mu i n)).continuousOn
  have hc := (differentiableOn_corrIntegrand hy (mu i n)).continuousOn
  have h0 : (0 : ℂ) ∈ wdisc := by simp [wdisc]; norm_num
  have e : termQ y' (mu i n) z - termQ y (mu i n) z
      = wedgeIntegral (1 / 2) z (fun ζ => corrIntegrand y' (mu i n) ζ - corrIntegrand y (mu i n) ζ)
        - wedgeIntegral (1 / 2) 0 (fun ζ => corrIntegrand y' (mu i n) ζ - corrIntegrand y (mu i n) ζ) := by
    rw [← wedge_sub hc' hc hz, ← wedge_sub hc' hc h0]; unfold termQ; ring
  rw [e]
  have hB : ∀ ζ ∈ wdisc ∩ closedUHP, ‖corrIntegrand y' (mu i n) ζ - corrIntegrand y (mu i n) ζ‖
      ≤ L2 * |y' - y| * maj (5 / 4) n := by
    intro ζ hζ
    rw [corrIntegrand, corrIntegrand, ← sub_mul, norm_mul]
    have h := norm_term_le_maj i n (R := 5 / 4) (norm_lt_of_mem_wdisc hζ.1).le hζ.2
    rw [norm_mul, norm_sgn, one_mul] at h
    exact mul_le_mul (wt'_lip hy hy' hζ.1) h (norm_nonneg _) (by unfold L2; positivity)
  calc _ ≤ ‖wedgeIntegral (1 / 2) z _‖ + ‖wedgeIntegral (1 / 2) 0 _‖ := norm_sub_le _ _
    _ ≤ 2 * (L2 * |y' - y| * maj (5 / 4) n) + 2 * (L2 * |y' - y| * maj (5 / 4) n) :=
        add_le_add (norm_wedge_le hB hz hz') (norm_wedge_le hB h0 (by simp))
    _ = 4 * (L2 * |y' - y|) * maj (5 / 4) n := by ring

/-- Lipschitz constant of `y ↦ F_{i,y}(z)`. -/
def Lp : ℝ := L1 * Smaj + 4 * L2 * Smaj

theorem wPrim_lip (i : Ix) {y y' : ℝ} (hy : Par y) (hy' : Par y') {z : ℂ} (hz : z ∈ wdisc)
    (hz' : 0 ≤ z.im) : ‖wPrim i y' z - wPrim i y z‖ ≤ Lp * |y' - y| := by
  have s1 : Summable (fun n => sgn i n * termQ y' (mu i n) z) :=
    Summable.of_norm_bounded (summable_maj' (4 * Cw)) (fun n => norm_termQ_le hy' i n hz hz')
  have s2 : Summable (fun n => sgn i n * termQ y (mu i n) z) :=
    Summable.of_norm_bounded (summable_maj' (4 * Cw)) (fun n => norm_termQ_le hy i n hz hz')
  have e : wPrim i y' z - wPrim i y z = (wt y' z - wt y z) * thetaPrim i z
      - ∑' n, (sgn i n * termQ y' (mu i n) z - sgn i n * termQ y (mu i n) z) := by
    unfold wPrim; rw [s1.tsum_sub s2]; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have hA : ‖(wt y' z - wt y z) * thetaPrim i z‖ ≤ L1 * |y' - y| * Smaj := by
    rw [norm_mul]
    exact mul_le_mul (wt_lip hy hy' hz) (norm_thetaPrim_le i hz hz') (norm_nonneg _)
      (by unfold L1; positivity)
  have hB : ‖∑' n, (sgn i n * termQ y' (mu i n) z - sgn i n * termQ y (mu i n) z)‖
      ≤ 4 * (L2 * |y' - y|) * Smaj :=
    tsum_of_norm_bounded (((summable_maj _).hasSum).mul_left (4 * (L2 * |y' - y|)))
      (fun n => termQ_lip hy hy' i n hz hz')
  calc _ ≤ L1 * |y' - y| * Smaj + 4 * (L2 * |y' - y|) * Smaj := add_le_add hA hB
    _ = Lp * |y' - y| := by unfold Lp; ring

end RiemannCurve
