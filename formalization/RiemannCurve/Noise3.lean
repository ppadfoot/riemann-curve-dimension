import RiemannCurve.Noise2

/-! # The noise estimate, part 3: the noisy probability space and moment bounds

`nuR r = mS ⊗ N(0, r² I)` is the law of `(ω, ζ)`, where `ζ = r Z` is the noise.  The noisy
observation is `Q = V(ω) + ζ`. -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian law `N(0, r² I)` on `E`. -/
def gaussM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (r : ℝ) : Measure E :=
  volume.withDensity fun ζ => ENNReal.ofReal (gk r ζ)

theorem measurable_gk (r : ℝ) : Measurable fun ζ : E => gk r ζ := by
  have : Continuous fun ζ : E => gk r ζ := by unfold gk; fun_prop
  exact this.measurable

theorem lintegral_gaussM (r : ℝ) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ζ, f ζ ∂(gaussM E r) = ∫⁻ ζ, ENNReal.ofReal (gk r ζ) * f ζ := by
  unfold gaussM
  exact lintegral_withDensity_eq_lintegral_mul _ (ENNReal.measurable_ofReal.comp (measurable_gk r)) hf

instance (r : ℝ) : SFinite (gaussM E r) := by unfold gaussM; infer_instance

theorem gaussM_prob {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (gaussM E r) := by
  constructor
  unfold gaussM
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gk hr)
      (Eventually.of_forall fun ζ => (gk_pos hr.ne' ζ).le), integral_gk hr, ENNReal.ofReal_one]

theorem integral_gaussM {r : ℝ} (f : E → ℝ) :
    ∫ ζ, f ζ ∂(gaussM E r) = ∫ ζ, gk r ζ * f ζ := by
  have hm : Measurable fun ζ : E => ENNReal.ofReal (gk r ζ) :=
    ENNReal.measurable_ofReal.comp (measurable_gk r)
  unfold gaussM
  rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext ζ
  rw [smul_eq_mul, ENNReal.toReal_ofReal]
  unfold gk; exact mul_nonneg (rpow_nonneg (by positivity) _) (exp_pos _).le

/-- The law of `(ω, ζ)`. -/
def nuR (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (r : ℝ) : Measure (Om × E) := mS.prod (gaussM E r)

theorem nuR_prob {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (nuR E r) := by
  have := gaussM_prob (E := E) hr
  unfold nuR; infer_instance

/-- The noisy observation. -/
def Qn (P : ℂ →L[ℝ] E) (q : Om × E) : E := obsV P q.1 + q.2

theorem measurable_Qn (P : ℂ →L[ℝ] E) : Measurable (Qn P) :=
  ((measurable_obsV P).comp measurable_fst).add measurable_snd

/-! ### Joint measurability of the posterior quantities -/

theorem measurable_Kn4 (P : ℂ →L[ℝ] E) (k : St) (r : ℝ) :
    Measurable fun q : (ℝ × E) × ℝ => Kn P k r q.1.1 q.2 q.1.2 := by
  have hc : Measurable fun q : (ℝ × E) × ℝ => ((q.1.1, q.2, q.1.2) : ℝ × ℝ × E) :=
    measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)
  have := (measurable_Kn3 P k r).comp hc
  exact this

theorem measurable_Ln4 (P : ℂ →L[ℝ] E) (k : St) (r : ℝ) :
    Measurable fun q : (ℝ × E) × ℝ => Ln P k r q.1.1 q.2 q.1.2 := by
  have h1 : Measurable fun q : (ℝ × E) × ℝ => fG P 1 k q.1.1 q.2 := by
    have hc : Measurable fun q : (ℝ × E) × ℝ => ((q.1.1, q.2) : ℝ × ℝ) :=
      measurable_fst.fst.prodMk measurable_snd
    have := (continuous_fG P 1 k).measurable.comp hc
    exact this
  have h2 : Measurable fun q : (ℝ × E) × ℝ => Vf P k q.1.1 q.2 := by
    have hc : Measurable fun q : (ℝ × E) × ℝ => ((q.1.1, q.2) : ℝ × ℝ) :=
      measurable_fst.fst.prodMk measurable_snd
    have := (measurable_Vf3 P k).comp hc
    exact this
  have h3 : Measurable fun q : (ℝ × E) × ℝ => bet q.2 q.1.1 := by unfold bet; fun_prop
  have h5 : Measurable fun q : (ℝ × E) × ℝ => q.1.2 - Vf P k q.1.1 q.2 := measurable_fst.snd.sub h2
  have h4 := Measurable.inner (𝕜 := ℝ) h5 h1
  unfold Ln
  exact h3.add (h4.div_const _)

theorem measurable_Hn2 (P : ℂ →L[ℝ] E) (k : St) (r : ℝ) :
    Measurable fun p : ℝ × E => Hn P k r p.1 p.2 :=
  ((measurable_Kn4 P k r).stronglyMeasurable.integral_prod_right' (ν := volume.restrict U01)).measurable

theorem measurable_HnD2 (P : ℂ →L[ℝ] E) (k : St) (r : ℝ) :
    Measurable fun p : ℝ × E => HnD P k r p.1 p.2 :=
  (((measurable_Kn4 P k r).mul (measurable_Ln4 P k r)).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict U01)).measurable

theorem measurable_Nn2 (P : ℂ →L[ℝ] E) (k : St) (r : ℝ) :
    Measurable fun p : ℝ × E => Nn P k r p.1 p.2 := by
  have h2 : Measurable fun q : (ℝ × E) × ℝ => Vf P k q.1.1 q.2 := by
    have hc : Measurable fun q : (ℝ × E) × ℝ => ((q.1.1, q.2) : ℝ × ℝ) :=
      measurable_fst.fst.prodMk measurable_snd
    have := (measurable_Vf3 P k).comp hc
    exact this
  exact (((measurable_Kn4 P k r).smul (measurable_fst.snd.sub h2)).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict U01)).measurable

theorem measurable_NnD2 (P : ℂ →L[ℝ] E) (k : St) (r : ℝ) :
    Measurable fun p : ℝ × E => NnD P k r p.1 p.2 := by
  have h1 : Measurable fun q : (ℝ × E) × ℝ => fG P 1 k q.1.1 q.2 := by
    have hc : Measurable fun q : (ℝ × E) × ℝ => ((q.1.1, q.2) : ℝ × ℝ) :=
      measurable_fst.fst.prodMk measurable_snd
    have := (continuous_fG P 1 k).measurable.comp hc
    exact this
  have h2 : Measurable fun q : (ℝ × E) × ℝ => Vf P k q.1.1 q.2 := by
    have hc : Measurable fun q : (ℝ × E) × ℝ => ((q.1.1, q.2) : ℝ × ℝ) :=
      measurable_fst.fst.prodMk measurable_snd
    have := (measurable_Vf3 P k).comp hc
    exact this
  have h := ((((measurable_Kn4 P k r).mul (measurable_Ln4 P k r)).smul (measurable_fst.snd.sub h2)).sub
    ((measurable_Kn4 P k r).smul h1)).stronglyMeasurable.integral_prod_right' (ν := volume.restrict U01)
  exact h.measurable

theorem measurable_Mn2 (P : ℂ →L[ℝ] E) (k : St) (r : ℝ) :
    Measurable fun p : ℝ × E => Mn P k r p.1 p.2 := by
  have h := (((measurable_const (a := r)).mul (measurable_Hn2 P k r)).inv).smul (measurable_Nn2 P k r)
  unfold Mn; exact h

theorem measurable_Drn2 (P : ℂ →L[ℝ] E) (k : St) (r : ℝ) :
    Measurable fun p : ℝ × E => Drn P k r p.1 p.2 := by
  have hH := measurable_Hn2 P k r
  have hrH := (measurable_const (a := r)).mul hH
  have hrHD := (measurable_const (a := r)).mul (measurable_HnD2 P k r)
  have h := ((hrH.inv.smul (measurable_NnD2 P k r)).add
    ((hrHD.neg.div (hrH.pow_const 2)).smul (measurable_Nn2 P k r))).const_smul r
  unfold Drn MnD; exact h

/-- A function of the state, the parameter `y` and the noisy observation, lifted to `Om × E`. -/
theorem measurable_lift {F : St → ℝ × E → ℝ} (hF : ∀ k, Measurable (F k)) (P : ℂ →L[ℝ] E) :
    Measurable fun q : Om × E => F q.1.1 (q.1.2.2, Qn P q) := by
  have h : Measurable fun p : St × (ℝ × E) => F p.1 p.2 := measurable_from_prod_countable_right hF
  exact h.comp (measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk (measurable_Qn P)))

theorem measurable_liftE {F : St → ℝ × E → E} (hF : ∀ k, Measurable (F k)) (P : ℂ →L[ℝ] E) :
    Measurable fun q : Om × E => F q.1.1 (q.1.2.2, Qn P q) := by
  have h : Measurable fun p : St × (ℝ × E) => F p.1 p.2 := measurable_from_prod_countable_right hF
  exact h.comp (measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk (measurable_Qn P)))

/-! ### Converting expectations to kernel integrals -/

theorem lintegral_translate (r : ℝ) (v : E) {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ζ, ENNReal.ofReal (gk r ζ) * F (v + ζ) = ∫⁻ z, ENNReal.ofReal (gk r (z - v)) * F z := by
  rw [← lintegral_sub_right_eq_self (fun ζ => ENNReal.ofReal (gk r ζ) * F (v + ζ)) v]
  simp only [add_sub_cancel]

theorem lintegral_nuR_explicit (P : ℂ →L[ℝ] E) (r : ℝ) {F : Om → E → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ q, F q.1 (Qn P q) ∂(nuR E r) = (Fintype.card St : ℝ≥0∞)⁻¹ * ∑ k,
      ∫⁻ x in U01, ∫⁻ y in U01, ∫⁻ z, ENNReal.ofReal (Kn P k r y x z) * F (k, (x, y)) z := by
  have hFQ : Measurable fun q : Om × E => F q.1 (Qn P q) := hF.comp (measurable_fst.prodMk (measurable_Qn P))
  rw [nuR, lintegral_prod _ hFQ.aemeasurable]
  have hin : ∀ ω : Om, ∫⁻ ζ, F ω (Qn P (ω, ζ)) ∂(gaussM E r) =
      ∫⁻ z, ENNReal.ofReal (gk r (z - obsV P ω)) * F ω z := fun ω => by
    have hm : Measurable fun ζ : E => F ω (obsV P ω + ζ) :=
      hF.comp (measurable_const.prodMk (measurable_const.add measurable_id))
    show ∫⁻ ζ, F ω (obsV P ω + ζ) ∂(gaussM E r) = _
    rw [lintegral_gaussM r hm]
    exact lintegral_translate r (obsV P ω) (hF.comp measurable_prodMk_left)
  simp only [hin]
  have hGm : Measurable fun ω : Om => ∫⁻ z, ENNReal.ofReal (gk r (z - obsV P ω)) * F ω z := by
    have h : Measurable fun q : Om × E => ENNReal.ofReal (gk r (q.2 - obsV P q.1)) * F q.1 q.2 :=
      (ENNReal.measurable_ofReal.comp ((measurable_gk r).comp (measurable_snd.sub
        ((measurable_obsV P).comp measurable_fst)))).mul hF
    exact h.lintegral_prod_right'
  rw [lintegral_mS hGm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hGk : Measurable fun q : ℝ × ℝ => ∫⁻ z, ENNReal.ofReal (gk r (z - obsV P (k, q))) * F (k, q) z :=
    hGm.comp measurable_prodMk_left
  rw [lintegral_nu hGk]
  refine setLIntegral_congr_fun measurableSet_U01 fun x hx => ?_
  refine setLIntegral_congr_fun measurableSet_U01 fun y hy => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (dens_pos hx.1.le hy.1.le).le]
  rfl

theorem lintegral_nuR_le (P : ℂ →L[ℝ] E) (r : ℝ) {F : Om → E → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (c : ℝ≥0∞)
    (h : ∀ k, ∀ y ∈ U01, ∫⁻ x in U01, ∫⁻ z, ENNReal.ofReal (Kn P k r y x z) * F (k, (x, y)) z ≤
      ∫⁻ x in U01, ENNReal.ofReal (dens x y) * c) :
    ∫⁻ q, F q.1 (Qn P q) ∂(nuR E r) ≤ c := by
  rw [lintegral_nuR_explicit P r hF]
  have hd : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (dens q.1 q.2) := measurable_dens
  have hk : ∀ k, ∫⁻ x in U01, ∫⁻ y in U01, ∫⁻ z, ENNReal.ofReal (Kn P k r y x z) * F (k, (x, y)) z ≤ c := by
    intro k
    have hm : Measurable fun q : ℝ × ℝ => ∫⁻ z, ENNReal.ofReal (Kn P k r q.2 q.1 z) * F (k, (q.1, q.2)) z := by
      have h3 : Measurable fun p : (ℝ × ℝ) × E => ENNReal.ofReal (Kn P k r p.1.2 p.1.1 p.2) *
          F (k, (p.1.1, p.1.2)) p.2 := by
        have hK := (measurable_Kn3 P k r).comp (measurable_fst.snd.prodMk
          (measurable_fst.fst.prodMk measurable_snd) : Measurable fun p : (ℝ × ℝ) × E =>
            ((p.1.2, p.1.1, p.2) : ℝ × ℝ × E))
        have hFF := hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd :
          Measurable fun p : (ℝ × ℝ) × E => (((k, p.1) : Om), p.2))
        exact (ENNReal.measurable_ofReal.comp hK).mul hFF
      exact h3.lintegral_prod_right'
    rw [lintegral_lintegral_swap hm.aemeasurable]
    calc ∫⁻ y in U01, ∫⁻ x in U01, ∫⁻ z, ENNReal.ofReal (Kn P k r y x z) * F (k, (x, y)) z
        ≤ ∫⁻ y in U01, ∫⁻ x in U01, ENNReal.ofReal (dens x y) * c := setLIntegral_mono' measurableSet_U01 (h k)
      _ = ∫⁻ x in U01, ∫⁻ y in U01, ENNReal.ofReal (dens x y) * c :=
          (lintegral_lintegral_swap ((hd.mul measurable_const).aemeasurable)).symm
      _ = ∫⁻ q, c ∂nu := (lintegral_nu measurable_const).symm
      _ = c := by rw [lintegral_const, nu_univ, mul_one]
  calc (Fintype.card St : ℝ≥0∞)⁻¹ * ∑ k, ∫⁻ x in U01, ∫⁻ y in U01, ∫⁻ z,
        ENNReal.ofReal (Kn P k r y x z) * F (k, (x, y)) z
      ≤ (Fintype.card St : ℝ≥0∞)⁻¹ * ∑ _k : St, c := by gcongr with k; exact hk k
    _ = c := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-! ### Gaussian moments -/

/-- The `j`-th absolute moment of the standard Gaussian. -/
def gmom (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (j : ℕ) : ℝ := ∫ w : E, gk 1 w * ‖w‖ ^ j

theorem integrable_gk_pow {r : ℝ} (hr : 0 < r) (j : ℕ) :
    Integrable fun w : E => gk r w * ‖w‖ ^ j := by
  refine integrable_of_env ((measurable_gk r).mul (measurable_norm.pow_const j)).aestronglyMeasurable
    (C := gc E r) (b := 1 / (2 * r ^ 2)) (by positivity) j fun w => ?_
  rw [abs_mul, abs_of_pos (gk_pos hr.ne' w), abs_pow, abs_norm]
  have h1 : ‖w‖ ^ j ≤ (1 + ‖w‖ ^ 2) ^ j := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ j
    nlinarith [sq_nonneg (‖w‖ - 1), norm_nonneg w]
  have h2 : gk r w = gc E r * exp (-(1 / (2 * r ^ 2)) * ‖w‖ ^ 2) := by
    unfold gk; congr 2; ring
  rw [h2]
  have := gc_pos (E := E) hr.ne'
  calc gc E r * exp (-(1 / (2 * r ^ 2)) * ‖w‖ ^ 2) * ‖w‖ ^ j
      ≤ gc E r * exp (-(1 / (2 * r ^ 2)) * ‖w‖ ^ 2) * (1 + ‖w‖ ^ 2) ^ j := by gcongr
    _ = gc E r * (1 + ‖w‖ ^ 2) ^ j * exp (-(1 / (2 * r ^ 2)) * ‖w‖ ^ 2) := by ring

theorem integral_gk_pow {r : ℝ} (hr : 0 < r) (j : ℕ) :
    ∫ w : E, gk r w * ‖w‖ ^ j = r ^ j * gmom E j := by
  have h := integral_gk_smul_arg (E := E) one_pos (inv_pos.2 hr) (fun u => ‖u‖ ^ j)
  simp only [inv_inv, one_div] at h
  rw [← h, gmom, ← integral_const_mul]
  congr 1; funext w
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]; ring

theorem gmom_nonneg (j : ℕ) : 0 ≤ gmom E j :=
  integral_nonneg fun w => mul_nonneg (gk_pos one_ne_zero w).le (by positivity)

theorem lintegral_gk_pow_shift {r : ℝ} (hr : 0 < r) (j : ℕ) (v : E) :
    ∫⁻ z, ENNReal.ofReal (gk r (z - v) * ‖z - v‖ ^ j) = ENNReal.ofReal (r ^ j * gmom E j) := by
  have h := lintegral_sub_right_eq_self (μ := (volume : Measure E))
    (fun w => ENNReal.ofReal (gk r w * ‖w‖ ^ j)) v
  rw [h, ← ofReal_integral_eq_lintegral_ofReal (integrable_gk_pow hr j)
    (Eventually.of_forall fun w => mul_nonneg (gk_pos hr.ne' w).le (by positivity)), integral_gk_pow hr j]

theorem lintegral_x_Kn_pow (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : 0 ≤ y)
    (z : E) (j : ℕ) :
    ∫⁻ x in U01, ENNReal.ofReal (Kn P k r y x z * ‖z - Vf P k y x‖ ^ j) = ENNReal.ofReal (Wpm P k r y z j) := by
  rw [Wpm, ofReal_integral_eq_lintegral_ofReal (integrableOn_Kn_pow P k hr hy z j)]
  filter_upwards [ae_restrict_mem measurableSet_U01] with x hx
  exact mul_nonneg (Kn_pos P k hr hx.1.le hy z).le (by positivity)

theorem lintegral_z_Kn_pow (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y x : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (j : ℕ) :
    ∫⁻ z, ENNReal.ofReal (Kn P k r y x z * ‖z - Vf P k y x‖ ^ j) =
      ENNReal.ofReal (dens x y) * ENNReal.ofReal (r ^ j * gmom E j) := by
  rw [← lintegral_gk_pow_shift hr j (Vf P k y x), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.ofReal_mul (dens_pos hx hy).le, Kn, mul_assoc]

theorem measurable_Kn_z (P : ℂ →L[ℝ] E) (k : St) (r y x : ℝ) :
    Measurable fun z : E => Kn P k r y x z := by
  have hc : Measurable fun z : E => ((y, x, z) : ℝ × ℝ × E) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have := (measurable_Kn3 P k r).comp hc
  exact this

theorem measurable_Mn_z (P : ℂ →L[ℝ] E) (k : St) (r y : ℝ) : Measurable fun z : E => Mn P k r y z := by
  have hc : Measurable fun z : E => ((y, z) : ℝ × E) := measurable_const.prodMk measurable_id
  have := (measurable_Mn2 P k r).comp hc
  exact this

theorem measurable_Hn_z (P : ℂ →L[ℝ] E) (k : St) (r y : ℝ) : Measurable fun z : E => Hn P k r y z := by
  have hc : Measurable fun z : E => ((y, z) : ℝ × E) := measurable_const.prodMk measurable_id
  have := (measurable_Hn2 P k r).comp hc
  exact this

theorem measurable_Drn_z (P : ℂ →L[ℝ] E) (k : St) (r y : ℝ) : Measurable fun z : E => Drn P k r y z := by
  have hc : Measurable fun z : E => ((y, z) : ℝ × E) := measurable_const.prodMk measurable_id
  have := (measurable_Drn2 P k r).comp hc
  exact this

theorem measurable_Kn_xz (P : ℂ →L[ℝ] E) (k : St) (r y : ℝ) :
    Measurable fun p : ℝ × E => Kn P k r y p.1 p.2 := by
  have hc : Measurable fun p : ℝ × E => ((y, p.1, p.2) : ℝ × ℝ × E) :=
    measurable_const.prodMk (measurable_fst.prodMk measurable_snd)
  have := (measurable_Kn3 P k r).comp hc
  exact this

theorem measurable_Kn_zx (P : ℂ →L[ℝ] E) (k : St) (r y : ℝ) :
    Measurable fun p : E × ℝ => Kn P k r y p.2 p.1 := by
  have hc : Measurable fun p : E × ℝ => ((y, p.2, p.1) : ℝ × ℝ × E) :=
    measurable_const.prodMk (measurable_snd.prodMk measurable_fst)
  have := (measurable_Kn3 P k r).comp hc
  exact this

/-- The conditional moment bound behind `E |M|⁴ ≤ m₄`. -/
theorem cond_Mn4_le (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : y ∈ U01) :
    ∫⁻ x in U01, ∫⁻ z, ENNReal.ofReal (Kn P k r y x z) * ENNReal.ofReal (‖Mn P k r y z‖ ^ 4) ≤
      ∫⁻ x in U01, ENNReal.ofReal (dens x y) * ENNReal.ofReal (gmom E 4) := by
  have hMm : Measurable fun z : E => ENNReal.ofReal (‖Mn P k r y z‖ ^ 4) :=
    ENNReal.measurable_ofReal.comp ((measurable_Mn_z P k r y).norm.pow_const 4)
  have hKm : Measurable fun p : ℝ × E => ENNReal.ofReal (Kn P k r y p.1 p.2) :=
    ENNReal.measurable_ofReal.comp (measurable_Kn_xz P k r y)
  rw [lintegral_lintegral_swap ((hKm.mul (hMm.comp measurable_snd)).aemeasurable)]
  have e1 : ∀ z, ∫⁻ x in U01, ENNReal.ofReal (Kn P k r y x z) * ENNReal.ofReal (‖Mn P k r y z‖ ^ 4) =
      ENNReal.ofReal (Hn P k r y z * ‖Mn P k r y z‖ ^ 4) := fun z => by
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (Hn_pos P k hr hy z).le]
    congr 1
    have := lintegral_x_Kn_pow P k hr hy.1.le z 0
    simpa [Wpm_zero] using this
  simp only [e1]
  calc ∫⁻ z, ENNReal.ofReal (Hn P k r y z * ‖Mn P k r y z‖ ^ 4)
      ≤ ∫⁻ z, ENNReal.ofReal (Wpm P k r y z 4) * ENNReal.ofReal ((r ^ 4)⁻¹) := lintegral_mono fun z => by
        rw [← ENNReal.ofReal_mul (Wpm_nonneg P k hr hy.1.le z 4), ← div_eq_mul_inv]
        exact ENNReal.ofReal_le_ofReal (Hn_Mn4_le P k hr hy z)
    _ = ∫⁻ z, ∫⁻ x in U01, ENNReal.ofReal (Kn P k r y x z * ‖z - Vf P k y x‖ ^ 4) * ENNReal.ofReal ((r ^ 4)⁻¹) := by
        refine lintegral_congr fun z => ?_
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_x_Kn_pow P k hr hy.1.le z 4]
    _ = ∫⁻ x in U01, ∫⁻ z, ENNReal.ofReal (Kn P k r y x z * ‖z - Vf P k y x‖ ^ 4) * ENNReal.ofReal ((r ^ 4)⁻¹) := by
        have hm : Measurable fun p : E × ℝ => ENNReal.ofReal (Kn P k r y p.2 p.1 * ‖p.1 - Vf P k y p.2‖ ^ 4) *
            ENNReal.ofReal ((r ^ 4)⁻¹) := by
          have hV : Measurable fun p : E × ℝ => Vf P k y p.2 := (measurable_Vf P k y).comp measurable_snd
          exact (ENNReal.measurable_ofReal.comp ((measurable_Kn_zx P k r y).mul
            ((measurable_fst.sub hV).norm.pow_const 4))).mul measurable_const
        exact lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ x in U01, ENNReal.ofReal (dens x y) * ENNReal.ofReal (gmom E 4) := by
        refine setLIntegral_congr_fun measurableSet_U01 fun x hx => ?_
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_z_Kn_pow P k hr hx.1.le hy.1.le 4, mul_assoc, ← ENNReal.ofReal_mul (by
            have := gmom_nonneg (E := E) 4; positivity)]
        congr 2
        field_simp

theorem gmom_zero : gmom E 0 = 1 := by simp [gmom, integral_gk one_pos]

theorem measurable_state_fun {β : Type*} [MeasurableSpace β] {G : St → ℝ × E → β}
    (hG : ∀ k, Measurable (G k)) : Measurable fun q : Om × E => G q.1.1 (q.1.2.2, q.2) := by
  have h : Measurable fun p : St × (ℝ × E) => G p.1 p.2 := measurable_from_prod_countable_right hG
  exact h.comp (measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd))

/-- **Fourth moment of the posterior mean**: `E |M_r|⁴ ≤ m₄`. -/
theorem lintegral_Mn4_le (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    ∫⁻ q, ENNReal.ofReal (‖Mn P q.1.1 r q.1.2.2 (Qn P q)‖ ^ 4) ∂(nuR E r) ≤ ENNReal.ofReal (gmom E 4) := by
  have hF : Measurable (Function.uncurry fun (ω : Om) (z : E) => ENNReal.ofReal (‖Mn P ω.1 r ω.2.2 z‖ ^ 4)) :=
    measurable_state_fun (G := fun k p => ENNReal.ofReal (‖Mn P k r p.1 p.2‖ ^ 4))
      fun k => ENNReal.measurable_ofReal.comp ((measurable_Mn2 P k r).norm.pow_const 4)
  exact lintegral_nuR_le P r hF _ fun k y hy => cond_Mn4_le P k hr hy

theorem lintegral_z_Wpm (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : 0 ≤ y) (j : ℕ) :
    ∫⁻ z, ENNReal.ofReal (Wpm P k r y z j) =
      ∫⁻ x in U01, ENNReal.ofReal (dens x y) * ENNReal.ofReal (r ^ j * gmom E j) := by
  have hm : Measurable fun p : E × ℝ => ENNReal.ofReal (Kn P k r y p.2 p.1 * ‖p.1 - Vf P k y p.2‖ ^ j) :=
    ENNReal.measurable_ofReal.comp ((measurable_Kn_zx P k r y).mul
      ((measurable_fst.sub ((measurable_Vf P k y).comp measurable_snd)).norm.pow_const j))
  calc ∫⁻ z, ENNReal.ofReal (Wpm P k r y z j)
      = ∫⁻ z, ∫⁻ x in U01, ENNReal.ofReal (Kn P k r y x z * ‖z - Vf P k y x‖ ^ j) :=
        lintegral_congr fun z => (lintegral_x_Kn_pow P k hr hy z j).symm
    _ = ∫⁻ x in U01, ∫⁻ z, ENNReal.ofReal (Kn P k r y x z * ‖z - Vf P k y x‖ ^ j) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = _ := setLIntegral_congr_fun measurableSet_U01 fun x hx => lintegral_z_Kn_pow P k hr hx.1.le hy j

theorem cond_Drn2_le (P : ℂ →L[ℝ] E) (k : St) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {y : ℝ} (hy : y ∈ U01) :
    ∫⁻ x in U01, ∫⁻ z, ENNReal.ofReal (Kn P k r y x z) * ENNReal.ofReal (‖Drn P k r y z‖ ^ 2) ≤
      ∫⁻ x in U01, ENNReal.ofReal (dens x y) *
        ENNReal.ofReal (2 * (2 + 3 * BG P 1) ^ 2 * (1 + gmom E 4)) := by
  set C := 2 * (2 + 3 * BG P 1) ^ 2
  have hC : 0 ≤ C := by positivity
  have hg4 := gmom_nonneg (E := E) 4
  have hDm : Measurable fun z : E => ENNReal.ofReal (‖Drn P k r y z‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_Drn_z P k r y).norm.pow_const 2)
  have hKm : Measurable fun p : ℝ × E => ENNReal.ofReal (Kn P k r y p.1 p.2) :=
    ENNReal.measurable_ofReal.comp (measurable_Kn_xz P k r y)
  rw [lintegral_lintegral_swap ((hKm.mul (hDm.comp measurable_snd)).aemeasurable)]
  have e1 : ∀ z, ∫⁻ x in U01, ENNReal.ofReal (Kn P k r y x z) * ENNReal.ofReal (‖Drn P k r y z‖ ^ 2) =
      ENNReal.ofReal (Hn P k r y z * ‖Drn P k r y z‖ ^ 2) := fun z => by
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (Hn_pos P k hr hy z).le]
    congr 1
    have := lintegral_x_Kn_pow P k hr hy.1.le z 0
    simpa [Wpm_zero] using this
  simp only [e1]
  have hW0m : Measurable fun z : E => ENNReal.ofReal C * ENNReal.ofReal (Wpm P k r y z 0) := by
    simp only [Wpm_zero]
    exact measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_Hn_z P k r y))
  calc ∫⁻ z, ENNReal.ofReal (Hn P k r y z * ‖Drn P k r y z‖ ^ 2)
      ≤ ∫⁻ z, (ENNReal.ofReal C * ENNReal.ofReal (Wpm P k r y z 0) +
          ENNReal.ofReal (C / r ^ 4) * ENNReal.ofReal (Wpm P k r y z 4)) := lintegral_mono fun z => by
        rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (mul_nonneg hC (Wpm_nonneg P k hr hy.1.le z 0))
            (mul_nonneg (by positivity) (Wpm_nonneg P k hr hy.1.le z 4)), Wpm_zero]
        refine ENNReal.ofReal_le_ofReal ((Hn_Drn_sq_le P k hr hr1 hy z).trans (le_of_eq ?_))
        ring
    _ = ENNReal.ofReal C * (∫⁻ z, ENNReal.ofReal (Wpm P k r y z 0)) +
          ENNReal.ofReal (C / r ^ 4) * (∫⁻ z, ENNReal.ofReal (Wpm P k r y z 4)) := by
        rw [lintegral_add_left hW0m, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ x in U01, ENNReal.ofReal (dens x y) * ENNReal.ofReal (C * (1 + gmom E 4)) := by
        rw [lintegral_z_Wpm P k hr hy.1.le 0, lintegral_z_Wpm P k hr hy.1.le 4, gmom_zero, pow_zero,
          mul_one, ENNReal.ofReal_one]
        simp only [mul_one]
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_add_left' (f := fun a => ENNReal.ofReal C * ENNReal.ofReal (dens a y))
            (measurable_const.mul (ENNReal.measurable_ofReal.comp
            (by unfold dens; fun_prop : Measurable fun x : ℝ => dens x y))).aemeasurable]
        refine setLIntegral_congr_fun measurableSet_U01 fun x hx => ?_
        have hd := (dens_pos hx.1.le hy.1.le).le
        rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp

/-- **Second moment of `D`**, uniformly for `r ≤ 1`. -/
theorem lintegral_Drn2_le (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∫⁻ q, ENNReal.ofReal (‖Drn P q.1.1 r q.1.2.2 (Qn P q)‖ ^ 2) ∂(nuR E r) ≤
      ENNReal.ofReal (2 * (2 + 3 * BG P 1) ^ 2 * (1 + gmom E 4)) := by
  have hF : Measurable (Function.uncurry fun (ω : Om) (z : E) => ENNReal.ofReal (‖Drn P ω.1 r ω.2.2 z‖ ^ 2)) :=
    measurable_state_fun (G := fun k p => ENNReal.ofReal (‖Drn P k r p.1 p.2‖ ^ 2))
      fun k => ENNReal.measurable_ofReal.comp ((measurable_Drn2 P k r).norm.pow_const 2)
  exact lintegral_nuR_le P r hF _ fun k y hy => cond_Drn2_le P k hr hr1 hy

end RiemannCurve
