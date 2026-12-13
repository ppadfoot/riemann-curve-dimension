import RiemannCurve.Noise8

/-! # The noise estimate, part 9: moments under the noisy law in integral form

`Mq`, `Zq` and `Dq` are the posterior mean `M`, the normalized noise `Z = ζ / r` and the score
term `D_r = r ∂_y M` at the noisy observation `Q = V + ζ`. -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The posterior mean at the noisy observation. -/
def Mq (P : ℂ →L[ℝ] E) (r : ℝ) (q : Om × E) : E := Mn P q.1.1 r q.1.2.2 (Qn P q)

/-- The normalized noise `Z = (Q - V) / r`. -/
def Zq (P : ℂ →L[ℝ] E) (r : ℝ) (q : Om × E) : E := r⁻¹ • (Qn P q - obsV P q.1)

/-- The score term `D_r = r ∂_y M` at the noisy observation. -/
def Dq (P : ℂ →L[ℝ] E) (r : ℝ) (q : Om × E) : E := Drn P q.1.1 r q.1.2.2 (Qn P q)

theorem measurable_Mq (P : ℂ →L[ℝ] E) (r : ℝ) : Measurable (Mq P r) := by
  have h := measurable_stateE (G := fun k y z => Mn P k r y z) fun k => measurable_Mn2 P k r
  exact h.comp (measurable_fst.prodMk (measurable_Qn P))

theorem measurable_Dq (P : ℂ →L[ℝ] E) (r : ℝ) : Measurable (Dq P r) := by
  have h := measurable_stateE (G := fun k y z => Drn P k r y z) fun k => measurable_Drn2 P k r
  exact h.comp (measurable_fst.prodMk (measurable_Qn P))

theorem Zq_eq (P : ℂ →L[ℝ] E) (r : ℝ) (q : Om × E) : Zq P r q = r⁻¹ • q.2 := by
  simp [Zq, Qn]

theorem measurable_Zq (P : ℂ →L[ℝ] E) (r : ℝ) : Measurable (Zq P r) := by
  have : Zq P r = fun q => r⁻¹ • q.2 := funext (Zq_eq P r)
  rw [this]; exact measurable_snd.const_smul _

theorem ae_U01_nuR (r : ℝ) : ∀ᵐ q ∂(nuR E r), q.1.2.1 ∈ U01 ∧ q.1.2.2 ∈ U01 :=
  (Measure.quasiMeasurePreserving_fst (μ := mS) (ν := gaussM E r)).ae ae_U01

/-- Integrability and an integral bound for a nonnegative function from a lintegral bound. -/
theorem integrable_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal c) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ c := by
  have hfin : HasFiniteIntegral f μ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)).2 (h.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨⟨hf.aestronglyMeasurable, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hc h

theorem Mq2_bound (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    Integrable (fun q => ‖Mq P r q‖ ^ 2) (nuR E r) ∧ ∫ q, ‖Mq P r q‖ ^ 2 ∂(nuR E r) ≤ finrank ℝ E :=
  integrable_of_lintegral_le ((measurable_Mq P r).norm.pow_const 2) (fun _ => sq_nonneg _)
    (Nat.cast_nonneg _) (lintegral_Mn2_le P hr)

theorem Mq4_bound (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    Integrable (fun q => ‖Mq P r q‖ ^ 4) (nuR E r) ∧ ∫ q, ‖Mq P r q‖ ^ 4 ∂(nuR E r) ≤ gmom E 4 :=
  integrable_of_lintegral_le ((measurable_Mq P r).norm.pow_const 4) (fun _ => by positivity)
    (gmom_nonneg 4) (lintegral_Mn4_le P hr)

theorem Dq2_bound (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Integrable (fun q => ‖Dq P r q‖ ^ 2) (nuR E r) ∧
      ∫ q, ‖Dq P r q‖ ^ 2 ∂(nuR E r) ≤ 2 * (2 + 3 * BG P 1) ^ 2 * (1 + gmom E 4) :=
  integrable_of_lintegral_le ((measurable_Dq P r).norm.pow_const 2) (fun _ => sq_nonneg _)
    (by have := gmom_nonneg (E := E) 4; positivity) (lintegral_Drn2_le P hr hr1)

theorem Zq4_bound (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    Integrable (fun q => ‖Zq P r q‖ ^ 4) (nuR E r) ∧ ∫ q, ‖Zq P r q‖ ^ 4 ∂(nuR E r) ≤ gmom E 4 := by
  have := gaussM_prob (E := E) hr
  have hm : Measurable fun q : Om × E => ‖Zq P r q‖ ^ 4 := (measurable_Zq P r).norm.pow_const 4
  refine integrable_of_lintegral_le hm (fun _ => by positivity) (gmom_nonneg 4) (le_of_eq ?_)
  have e : ∀ q : Om × E, ‖Zq P r q‖ ^ 4 = r⁻¹ ^ 4 * ‖q.2‖ ^ 4 := fun q => by
    rw [Zq_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), mul_pow]
  simp only [e]
  have hg : Measurable fun ζ : E => ENNReal.ofReal (r⁻¹ ^ 4 * ‖ζ‖ ^ 4) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_norm.pow_const 4))
  unfold nuR
  rw [lintegral_prod (fun q : Om × E => ENNReal.ofReal (r⁻¹ ^ 4 * ‖q.2‖ ^ 4))
    (hg.comp measurable_snd).aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [lintegral_gaussM r hg]
  simp_rw [← ENNReal.ofReal_mul (gk_pos hr.ne' _).le]
  rw [← ofReal_integral_eq_lintegral_ofReal (((integrable_gk_pow (E := E) hr 4).const_mul (r⁻¹ ^ 4)).congr
      (Eventually.of_forall fun ζ => by simp only; ring))
    (Eventually.of_forall fun ζ => mul_nonneg (gk_pos hr.ne' ζ).le (by positivity))]
  congr 1
  have : ∫ ζ : E, gk r ζ * (r⁻¹ ^ 4 * ‖ζ‖ ^ 4) = r⁻¹ ^ 4 * ∫ ζ : E, gk r ζ * ‖ζ‖ ^ 4 := by
    rw [← integral_const_mul]; congr 1; funext ζ; ring
  rw [this, integral_gk_pow hr, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, one_mul]

/-- The weighted second moment of the posterior mean is the weighted Fisher information. -/
theorem integral_wMq2 (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) {w : ℝ → ℝ} (hw : Measurable w)
    (hw0 : ∀ y, 0 ≤ w y) :
    ∫ q, w q.1.2.2 * ‖Mq P r q‖ ^ 2 ∂(nuR E r) = ∫ ω, w ω.2.2 * FisS P r ω ∂mS := by
  have h1 : Measurable fun q : Om × E => w q.1.2.2 * ‖Mq P r q‖ ^ 2 :=
    (hw.comp measurable_fst.snd.snd).mul ((measurable_Mq P r).norm.pow_const 2)
  have h2 : Measurable fun ω : Om => w ω.2.2 * FisS P r ω :=
    (hw.comp measurable_snd.snd).mul (measurable_FisS P hr)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun q => mul_nonneg (hw0 _) (sq_nonneg _))
      h1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (hw0 _) (FisS_nonneg P hr ω))
      h2.aestronglyMeasurable]
  congr 1
  exact lintegral_wMn2 P hr hw hw0

theorem integral_Mq2 (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    ∫ q, ‖Mq P r q‖ ^ 2 ∂(nuR E r) = ∫ ω, FisS P r ω ∂mS := by
  have h := integral_wMq2 P hr (w := fun _ => 1) measurable_const fun _ => zero_le_one
  simpa using h

/-- The common dominating function. -/
def domW (P : ℂ →L[ℝ] E) (r : ℝ) (q : Om × E) : ℝ :=
  1 + ‖Mq P r q‖ ^ 4 + ‖Zq P r q‖ ^ 4 + ‖Dq P r q‖ ^ 2

theorem domW_bound (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Integrable (domW P r) (nuR E r) ∧
      ∫ q, domW P r q ∂(nuR E r) ≤ 1 + 2 * gmom E 4 + 2 * (2 + 3 * BG P 1) ^ 2 * (1 + gmom E 4) := by
  have := nuR_prob (E := E) hr
  obtain ⟨i1, b1⟩ := Mq4_bound P hr
  obtain ⟨i2, b2⟩ := Zq4_bound P hr
  obtain ⟨i3, b3⟩ := Dq2_bound P hr hr1
  have i0 : Integrable (fun _ : Om × E => (1 : ℝ)) (nuR E r) := integrable_const _
  refine ⟨((i0.add i1).add i2).add i3, ?_⟩
  unfold domW
  rw [integral_add (f := fun q => 1 + ‖Mq P r q‖ ^ 4 + ‖Zq P r q‖ ^ 4) (g := fun q => ‖Dq P r q‖ ^ 2)
      ((i0.add i1).add i2) i3,
    integral_add (f := fun q => 1 + ‖Mq P r q‖ ^ 4) (g := fun q => ‖Zq P r q‖ ^ 4) (i0.add i1) i2,
    integral_add (f := fun _ => (1 : ℝ)) (g := fun q => ‖Mq P r q‖ ^ 4) i0 i1]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  linarith

theorem domW_nonneg (P : ℂ →L[ℝ] E) (r : ℝ) (q : Om × E) : 1 ≤ domW P r q := by
  unfold domW
  have h1 : 0 ≤ ‖Mq P r q‖ ^ 4 := by positivity
  have h2 : 0 ≤ ‖Zq P r q‖ ^ 4 := by positivity
  have h3 : 0 ≤ ‖Dq P r q‖ ^ 2 := by positivity
  linarith

/-- Integrability under the noisy law by domination with `domW`. -/
theorem integrable_dom (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {f : Om × E → ℝ}
    (hf : AEStronglyMeasurable f (nuR E r)) {c : ℝ}
    (hb : ∀ᵐ q ∂(nuR E r), |f q| ≤ c * domW P r q) : Integrable f (nuR E r) :=
  ((domW_bound P hr hr1).1.const_mul c).mono' hf (by
    filter_upwards [hb] with q hq; rw [Real.norm_eq_abs]; exact hq)

/-- Elementary bounds used for domination. -/
theorem norm_M_Z_le (P : ℂ →L[ℝ] E) (r : ℝ) (q : Om × E) :
    ‖Mq P r q‖ * ‖Zq P r q‖ ≤ domW P r q ∧ ‖Mq P r q‖ ^ 2 ≤ domW P r q ∧ ‖Mq P r q‖ ≤ domW P r q ∧
      ‖Dq P r q‖ ≤ domW P r q ∧ ‖Mq P r q‖ ^ 2 * ‖Zq P r q‖ ^ 2 ≤ domW P r q ∧ ‖Zq P r q‖ ≤ domW P r q := by
  set m := ‖Mq P r q‖; set z := ‖Zq P r q‖; set d := ‖Dq P r q‖
  have hm : 0 ≤ m := norm_nonneg _
  have hz : 0 ≤ z := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have e : domW P r q = 1 + m ^ 4 + z ^ 4 + d ^ 2 := rfl
  rw [e]
  have a1 : m ^ 2 ≤ 1 + m ^ 4 := by nlinarith [sq_nonneg (m ^ 2 - 1)]
  have a2 : z ^ 2 ≤ 1 + z ^ 4 := by nlinarith [sq_nonneg (z ^ 2 - 1)]
  have a3 : m ≤ 1 + m ^ 4 := by
    rcases le_total m 1 with h | h
    · nlinarith [pow_nonneg hm 4]
    · nlinarith [one_le_pow₀ h (n := 3)]
  have a4 : d ≤ 1 + d ^ 2 := by nlinarith [sq_nonneg (d - 1)]
  have a5 : z ≤ 1 + z ^ 4 := by
    rcases le_total z 1 with h | h
    · nlinarith [pow_nonneg hz 4]
    · nlinarith [one_le_pow₀ h (n := 3)]
  have a6 : m ^ 2 * z ^ 2 ≤ (m ^ 4 + z ^ 4) / 2 := by nlinarith [sq_nonneg (m ^ 2 - z ^ 2)]
  have a7 : m * z ≤ (m ^ 2 + z ^ 2) / 2 := by nlinarith [sq_nonneg (m - z)]
  have p1 : 0 ≤ m ^ 4 := by positivity
  have p2 : 0 ≤ z ^ 4 := by positivity
  have p3 : 0 ≤ d ^ 2 := by positivity
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end RiemannCurve
