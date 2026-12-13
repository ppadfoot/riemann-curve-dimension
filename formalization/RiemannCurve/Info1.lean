import RiemannCurve.MixOps
import RiemannCurve.Rank

/-! # The conditional laws of the observation

For a state `k` and parameter `y` the argument `x` has density
`ρ_y(x) = (1+y)/(1+xy)²` on `(0,1)`.  `nuS P k y S` is the law of `V = P f_s(x)` restricted to
`x ∈ S`.  We compute the digit probabilities `p_n(y) = (1+y)/((n+1+y)(n+2+y))`, decompose the
law along the digits, and identify each piece with a rescaled copy of the law at the next
state (the identity behind (2.6)). -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

/-- Conditional density of `x` given `y` (with `y` clamped to `[0,1]`). -/
def rho (y x : ℝ) : ℝ := (1 + clamp01 y) / (1 + x * clamp01 y) ^ 2

/-- Digit probabilities: `p_n(y) = P(a = n+1 | y)`. -/
def pdig (n : ℕ) (y : ℝ) : ℝ := (1 + y) / (((n : ℝ) + 1 + y) * ((n : ℝ) + 2 + y))

theorem rho_pos {y x : ℝ} (hx : 0 ≤ x) : 0 < rho y x := by
  have h := clamp01_mem y
  unfold rho; have : 0 < 1 + x * clamp01 y := by nlinarith [h.1]
  exact div_pos (by linarith [h.1]) (by positivity)

theorem pdig_pos (n : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 < pdig n y := by unfold pdig; positivity

/-- The antiderivative `x/(1+xc)` of `1/(1+xc)²`. -/
theorem integral_rho_Ioo {c α β : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α) (hαβ : α ≤ β) :
    ∫ x in Ioo α β, (1 + c) / (1 + x * c) ^ 2 = (1 + c) * (β / (1 + β * c) - α / (1 + α * c)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hαβ]
  have hd : ∀ x ∈ uIcc α β, HasDerivAt (fun x => (1 + c) * (x / (1 + x * c)))
      ((1 + c) / (1 + x * c) ^ 2) x := by
    intro x hx
    rw [uIcc_of_le hαβ] at hx
    have hpos : 0 < 1 + x * c := by nlinarith [hx.1]
    have h1 := ((hasDerivAt_id x).div (((hasDerivAt_id x).mul_const c).const_add 1) hpos.ne')
    have h2 := h1.const_mul (1 + c)
    refine h2.congr_deriv ?_
    simp only [id]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · ring
  · refine (ContinuousOn.intervalIntegrable ?_)
    rw [uIcc_of_le hαβ]
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_
    have : 0 < 1 + x * c := by nlinarith [hx.1]
    positivity

/-- The law of `x` given `y`, restricted to `S`. -/
def lawXa (y : ℝ) (S : Set ℝ) : Measure ℝ :=
  (volume.restrict S).withDensity fun x => ENNReal.ofReal (rho y x)

theorem measurable_rho (y : ℝ) : Measurable (rho y) := by unfold rho; fun_prop

theorem lawXa_univ {y : ℝ} {S : Set ℝ} (hS : MeasurableSet S) (hS01 : S ⊆ Icc 0 1) :
    lawXa y S univ = ENNReal.ofReal (∫ x in S, rho y x) := by
  rw [lawXa, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal]
  · refine IntegrableOn.of_bound ?_ (measurable_rho y).aestronglyMeasurable 2 ?_
    · exact (measure_mono hS01).trans_lt (by simp)
    · refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx => ?_)
      have h := clamp01_mem y
      have hx' := hS01 hx
      rw [Real.norm_eq_abs, abs_of_pos (rho_pos hx'.1)]
      unfold rho
      have hc0 := h.1; have hc1 := h.2; have hx0 := hx'.1
      have hp : 1 ≤ 1 + x * clamp01 y := by nlinarith
      calc (1 + clamp01 y) / (1 + x * clamp01 y) ^ 2 ≤ (1 + clamp01 y) / 1 :=
            div_le_div_of_nonneg_left (by linarith) zero_lt_one (by nlinarith)
        _ ≤ 2 := by linarith
  · exact (ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx => (rho_pos (hS01 hx).1).le)

theorem lawX_univ (y : ℝ) : lawXa y U01 univ = 1 := by
  rw [lawXa_univ measurableSet_U01 Ioo_subset_Icc_self]
  have h := clamp01_mem y
  unfold rho
  rw [show (U01 : Set ℝ) = Ioo 0 1 from rfl, integral_rho_Ioo h.1 le_rfl zero_le_one]
  have : 0 < 1 + clamp01 y := by linarith [h.1]
  rw [show (1 + clamp01 y) * (1 / (1 + 1 * clamp01 y) - 0 / (1 + 0 * clamp01 y)) = 1 by
    field_simp; ring]
  simp

theorem lawXa_Ia_univ (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    lawXa y (Ia n) univ = ENNReal.ofReal (pdig n y) := by
  have hsub : Ia n ⊆ Icc 0 1 := fun x hx => ⟨(lt_trans (by positivity) hx.1).le, by
    have := hx.2; have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    linarith⟩
  rw [lawXa_univ (measurableSet_Ia n) hsub]
  unfold rho
  rw [clamp01_of_mem hy, Ia, integral_rho_Ioo hy.1 (by positivity)
    (one_div_le_one_div_of_le (by positivity) (by linarith))]
  congr 1
  unfold pdig
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hy0 := hy.1
  have e1 : 1 / ((n : ℝ) + 1) / (1 + 1 / ((n : ℝ) + 1) * y) = 1 / ((n : ℝ) + 1 + y) := by
    field_simp
  have e2 : 1 / ((n : ℝ) + 2) / (1 + 1 / ((n : ℝ) + 2) * y) = 1 / ((n : ℝ) + 2 + y) := by
    field_simp
  rw [e1, e2]
  field_simp; ring

instance (y : ℝ) : IsProbabilityMeasure (lawXa y U01) := ⟨lawX_univ y⟩

theorem lawXa_Ia_finite (n : ℕ) (y : ℝ) : IsFiniteMeasure (lawXa y (Ia n)) := by
  refine ⟨lt_of_le_of_lt ?_ (measure_lt_top (lawXa y U01) univ)⟩
  unfold lawXa
  rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, Measure.restrict_univ]
  refine lintegral_mono_set ?_
  intro x hx
  exact ⟨lt_trans (by positivity) hx.1, lt_of_lt_of_le hx.2 (by
    rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])⟩

/-! ### Laws of the observation -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The observation as a function of `x`. -/
def Vf (P : ℂ →L[ℝ] E) (k : St) (y x : ℝ) : E := P (Fy 0 k y x)

theorem measurable_Vf (P : ℂ →L[ℝ] E) (k : St) (y : ℝ) : Measurable (Vf P k y) :=
  P.continuous.measurable.comp ((continuous_Fy 0 k).comp
    (continuous_const.prodMk continuous_id)).measurable

/-- The law of `V` given `s = (k,y)`, restricted to `x ∈ S`. -/
def nuS (P : ℂ →L[ℝ] E) (k : St) (y : ℝ) (S : Set ℝ) : Measure E := (lawXa y S).map (Vf P k y)

/-- A bound for the observations. -/
def Rb (P : ℂ →L[ℝ] E) : ℝ := ‖P‖ * (Fy_bound 0).choose

theorem norm_Vf_le (P : ℂ →L[ℝ] E) (k : St) (y x : ℝ) : ‖Vf P k y x‖ ≤ Rb P :=
  (P.le_opNorm _).trans (by unfold Rb; gcongr; exact (Fy_bound 0).choose_spec k y x)

theorem nuS_univ (P : ℂ →L[ℝ] E) (k : St) (y : ℝ) (S : Set ℝ) :
    nuS P k y S univ = lawXa y S univ := by
  rw [nuS, Measure.map_apply (measurable_Vf P k y) MeasurableSet.univ, preimage_univ]

instance (P : ℂ →L[ℝ] E) (k : St) (y : ℝ) : IsProbabilityMeasure (nuS P k y U01) :=
  ⟨by rw [nuS_univ, lawX_univ]⟩

theorem nuS_supp (P : ℂ →L[ℝ] E) (k : St) (y : ℝ) (S : Set ℝ) :
    ∀ᵐ c ∂(nuS P k y S), ‖c‖ ≤ Rb P := by
  rw [nuS, ae_map_iff (measurable_Vf P k y).aemeasurable
    (measurableSet_le continuous_norm.measurable measurable_const)]
  exact Eventually.of_forall fun x => norm_Vf_le P k y x

theorem adm_nuS (P : ℂ →L[ℝ] E) (k : St) (y : ℝ) : Adm (nuS P k y U01) (Rb P) :=
  ⟨inferInstance, IsProbabilityMeasure.ne_zero _, nuS_supp P k y U01⟩

theorem lawXa_apply (y : ℝ) (S : Set ℝ) {T : Set ℝ} (hT : MeasurableSet T) :
    lawXa y S T = ∫⁻ x in S, T.indicator (fun x => ENNReal.ofReal (rho y x)) x := by
  rw [lawXa, withDensity_apply _ hT, lintegral_indicator hT]

/-- The law decomposes along the digits. -/
theorem nuS_sum (P : ℂ →L[ℝ] E) (k : St) (y : ℝ) :
    nuS P k y U01 = Measure.sum fun n => nuS P k y (Ia n) := by
  ext T hT
  rw [Measure.sum_apply _ hT]
  simp only [nuS, Measure.map_apply (measurable_Vf P k y) hT]
  rw [lawXa_apply y U01 (measurable_Vf P k y hT), lintegral_U01_split]
  congr 1; funext n
  rw [lawXa_apply y (Ia n) (measurable_Vf P k y hT)]

theorem bb_mem_Icc {n : ℕ} {y : ℝ} (hy : 0 ≤ y) : bb n y ∈ Icc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  unfold bb
  exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩

/-- The density identity of the natural extension, for conditional densities. -/
theorem rho_bb (n : ℕ) {y t : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    1 / ((n : ℝ) + 1 + t) ^ 2 * rho y (bb n t) = pdig n y * rho (bb n y) t := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hy0 := hy.1
  unfold rho pdig
  rw [clamp01_of_mem hy, clamp01_of_mem (bb_mem_Icc hy.1)]
  unfold bb
  field_simp
  ring

/-- **Each digit piece is a rescaled copy of the law at the next state.** -/
theorem nuS_Ia_eq (P : ℂ →L[ℝ] E) (k : St) {y : ℝ} (hy : y ∈ U01) (n : ℕ) :
    nuS P k y (Ia n) = ENNReal.ofReal (pdig n y) •
      (nuS P (step (n + 1) k) (bb n y) U01).map
        (fun v => P (Fy 0 k y (1 / ((n : ℝ) + 1))) + (((n : ℝ) + 1 + y) ^ (-(3 / 2 : ℝ))) • v) := by
  have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  set aff : E → E := fun v => P (Fy 0 k y (1 / ((n : ℝ) + 1))) + (((n : ℝ) + 1 + y) ^ (-(3 / 2 : ℝ))) • v
  have haff : Measurable aff := by fun_prop
  ext T hT
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply haff hT]
  simp only [nuS]
  rw [Measure.map_apply (measurable_Vf P k y) hT,
    Measure.map_apply (measurable_Vf P _ _) (haff hT),
    lawXa_apply y (Ia n) (measurable_Vf P k y hT),
    lawXa_apply (bb n y) U01 (measurable_Vf P _ _ (haff hT)), lintegral_Ia,
    ← lintegral_const_mul _ ((measurable_rho _).ennreal_ofReal.indicator
      (measurable_Vf P _ _ (haff hT)))]
  refine setLIntegral_congr_fun measurableSet_U01 fun t ht => ?_
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  -- the observation identity
  have hV : Vf P k y (bb n t) = aff (Vf P (step (n + 1) k) (bb n y) t) := by
    have e := V_rel k (a := n + 1) (by omega) hyI htI
    have hb1 : bb n t = 1 / (((n + 1 : ℕ) : ℝ) + t) := by unfold bb; push_cast; ring_nf
    have hb2 : bb n y = 1 / (((n + 1 : ℕ) : ℝ) + y) := by unfold bb; push_cast; ring_nf
    simp only [Vf, aff]
    rw [hb1, hb2, e, map_add, ← Complex.real_smul, map_smul]
    push_cast; ring_nf
  have hd := rho_bb n hyI ht.1.le
  by_cases hmem : Vf P k y (bb n t) ∈ T
  · have hmem' : Vf P (step (n + 1) k) (bb n y) t ∈ aff ⁻¹' T := by
      rw [mem_preimage, ← hV]; exact hmem
    rw [indicator_of_mem (show bb n t ∈ Vf P k y ⁻¹' T from hmem),
      indicator_of_mem (show t ∈ Vf P (step (n + 1) k) (bb n y) ⁻¹' (aff ⁻¹' T) from hmem'),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (pdig_pos n hyI.1).le, hd]
  · have hmem' : Vf P (step (n + 1) k) (bb n y) t ∉ aff ⁻¹' T := by
      rw [mem_preimage, ← hV]; exact hmem
    rw [indicator_of_notMem (show bb n t ∉ Vf P k y ⁻¹' T from hmem),
      indicator_of_notMem (show t ∉ Vf P (step (n + 1) k) (bb n y) ⁻¹' (aff ⁻¹' T) from hmem'),
      mul_zero, mul_zero]

end RiemannCurve
