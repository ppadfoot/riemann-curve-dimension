import RiemannCurve.Coding
import RiemannCurve.Reduction
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! # The transfer, part 1: small balls from restricted uniform mass bounds

Uniform ball bounds at geometric radii for the pushforwards of restrictions to an exhausting
sequence of sets give small balls for the full pushforward, by the Besicovitch differentiation
theorem. -/
noncomputable section
namespace RiemannCurve
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology

section Besicovitch

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X]

theorem local_compare (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∀ᵐ x ∂ν, ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      (μ (ball x r)).toReal ≤ C * (ν (ball x (2 * r))).toReal := by
  have sup : ∀ᵐ x ∂ν, x ∈ ν.support := Measure.support_mem_ae
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ ν, Measure.rnDeriv_lt_top μ ν, sup]
    with x h hf hx
  obtain ⟨C, hC, hc, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp hf
  refine ⟨C, ENNReal.ofReal_pos.mp (bot_le.trans_lt hc), ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with r hr hpos
  have h0 : 0 < r := hpos
  have hp := (Measure.mem_support_iff_forall _).mp hx _ (closedBall_mem_nhds x h0)
  have he := (ENNReal.div_le_iff hp.ne' (measure_ne_top _ _)).mp (le_of_lt hr)
  have e := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top ν _)) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at e
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ball_subset_closedBall)).trans
    (e.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top ν _)
      (measure_mono (closedBall_subset_ball (by linarith : r < 2 * r)))) hC))

/-- Increasing the reference measure costs no exponent at centres sampled from the old one. -/
theorem SmallBalls.compare {μ : Measure X} [IsFiniteMeasure μ] {d : ℝ}
    (H : SmallBalls μ d) (ν : Measure X) [IsFiniteMeasure ν] {s : ℝ} (hs : s < d) :
    ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0, (ν (ball x r)).toReal ≤ r ^ s := by
  by_cases h : s < 0
  · apply Eventually.of_forall
    intro x
    filter_upwards [(tendsto_rpow_neg_nhdsGT_zero h).eventually
      (eventually_ge_atTop (ν univ).toReal)] with r hr
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))).trans hr
  obtain ⟨t, ht, ht'⟩ := exists_between hs
  filter_upwards [local_compare ν μ, H t ((not_lt.mp h).trans ht.le) ht'] with x hx h'
  obtain ⟨C, hC, hc⟩ := hx
  filter_upwards [hc, (scale_zero (by norm_num : (0 : ℝ) < 2)).eventually h',
    absorb ht (C * 2 ^ t), self_mem_nhdsWithin] with r hr hr' hb hp
  apply hr.trans
  apply (mul_le_mul_of_nonneg_left hr' hC.le).trans
  rwa [Real.mul_rpow (by norm_num) (show 0 ≤ r from le_of_lt hp), ← mul_assoc]

/-- **Exhaustion**: small balls for the pushforwards of the restrictions to an exhausting
sequence of sets give small balls for the pushforward. -/
theorem smallBalls_of_exhaust {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {F : Y → X} (hF : Measurable F) {A : ℕ → Set Y} (hA : ∀ l, MeasurableSet (A l))
    (hcov : μ (⋃ l, A l)ᶜ = 0) {d : ℝ} (H : ∀ l, SmallBalls ((μ.restrict (A l)).map F) d) :
    SmallBalls (μ.map F) d := by
  intro s hs hsd
  set S : Set X := {x | ¬ ∀ᶠ r : ℝ in 𝓝[>] 0, ((μ.map F) (ball x r)).toReal ≤ r ^ s}
  have hl : ∀ l, ((μ.restrict (A l)).map F) S = 0 := fun l => by
    have := (H l).compare (μ.map F) hsd
    rw [ae_iff] at this; exact this
  set T : ℕ → Set X := fun l => toMeasurable ((μ.restrict (A l)).map F) S
  have hT : ∀ l, μ (F ⁻¹' T l ∩ A l) = 0 := fun l => by
    have h1 : ((μ.restrict (A l)).map F) (T l) = 0 := by rw [measure_toMeasurable]; exact hl l
    rwa [Measure.map_apply hF (measurableSet_toMeasurable _ _), Measure.restrict_apply
      (hF (measurableSet_toMeasurable _ _))] at h1
  have hsub : S ⊆ ⋂ l, T l := subset_iInter fun l => subset_toMeasurable _ _
  have hTm : MeasurableSet (⋂ l, T l) := MeasurableSet.iInter fun l => measurableSet_toMeasurable _ _
  have h0 : (μ.map F) (⋂ l, T l) = 0 := by
    rw [Measure.map_apply hF hTm]
    refine measure_mono_null (t := (⋃ l, F ⁻¹' T l ∩ A l) ∪ (⋃ l, A l)ᶜ) ?_ ?_
    · intro y hy
      by_cases hyA : y ∈ ⋃ l, A l
      · obtain ⟨l, hl⟩ := mem_iUnion.1 hyA
        exact Or.inl (mem_iUnion.2 ⟨l, mem_iInter.1 hy l, hl⟩)
      · exact Or.inr hyA
    · exact measure_union_null (measure_iUnion_null hT) hcov
  rw [ae_iff]
  exact measure_mono_null hsub h0

end Besicovitch

section Uniform

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Uniform ball bounds give small balls. -/
theorem smallBalls_of_uniform {ν : Measure X} {α C r0 : ℝ} (hr0 : 0 < r0)
    (h : ∀ z r, 0 < r → r < r0 → (ν (ball z r)).toReal ≤ C * r ^ α) : SmallBalls ν α := by
  intro s _ hsα
  refine Eventually.of_forall fun x => ?_
  filter_upwards [Ioo_mem_nhdsGT hr0, absorb hsα C] with r hr hab
  exact (h x r hr.1 hr.2).trans hab

/-- Ball bounds at the geometric radii `e^{-βN}` give uniform ball bounds. -/
theorem uniform_of_radii {ν : Measure X} {α β K : ℝ} (hβ : 0 < β) (hα : 0 ≤ α) (hK : 0 ≤ K)
    {N0 : ℕ} (h : ∀ N : ℕ, N0 ≤ N → ∀ z, (ν (ball z (exp (-(β * N))))).toReal ≤ K * exp (-(α * N)))
    (hfin : ∀ z r, ν (ball z r) ≠ ⊤) :
    ∃ C r0 : ℝ, 0 < r0 ∧ ∀ z r, 0 < r → r < r0 → (ν (ball z r)).toReal ≤ C * r ^ (α / β) := by
  refine ⟨K * exp α, exp (-(β * N0)), exp_pos _, fun z r hr hr0 => ?_⟩
  set N : ℕ := ⌊log (1 / r) / β⌋₊
  have hlog : 0 < log (1 / r) / β := by
    refine div_pos ?_ hβ
    have : r < 1 := hr0.trans_le (by rw [exp_le_one_iff]; have := N0.cast_nonneg (α := ℝ); nlinarith)
    exact log_pos (by rw [lt_div_iff₀ hr]; linarith)
  have hN1 : (N : ℝ) ≤ log (1 / r) / β := Nat.floor_le hlog.le
  have hN2 : log (1 / r) / β < N + 1 := Nat.lt_floor_add_one _
  have hlr : log (1 / r) = -log r := by rw [one_div, log_inv]
  have hNN0 : N0 ≤ N := by
    have h1 : log (1 / r) / β > N0 := by
      rw [gt_iff_lt, lt_div_iff₀ hβ, hlr]
      have := log_lt_log hr hr0
      rw [log_exp] at this; linarith
    exact Nat.le_floor h1.le
  have hrN : r ≤ exp (-(β * N)) := by
    rw [← exp_log hr]
    refine exp_le_exp.2 ?_
    rw [le_div_iff₀ hβ, hlr] at hN1; linarith
  have hrN1 : exp (-(β * (N + 1))) < r := by
    rw [← exp_log hr]
    refine exp_lt_exp.2 ?_
    rw [div_lt_iff₀ hβ, hlr] at hN2; linarith
  have hb := h N hNN0 z
  have hmono : (ν (ball z r)).toReal ≤ (ν (ball z (exp (-(β * N))))).toReal :=
    ENNReal.toReal_mono (hfin _ _) (measure_mono (ball_subset_ball hrN))
  refine hmono.trans (hb.trans ?_)
  have e1 : exp (-(α * N)) = exp α * exp (-(β * (N + 1))) ^ (α / β) := by
    rw [← exp_mul, ← exp_add]; congr 1; field_simp; ring
  rw [e1, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow (exp_pos _).le hrN1.le (div_nonneg hα hβ.le)) ?_
  positivity

end Uniform

end RiemannCurve
