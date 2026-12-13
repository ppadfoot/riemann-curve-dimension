import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Birkhoff's pointwise ergodic theorem (ergodic case)

For an ergodic measure preserving map `T` of a probability space and an integrable `f`,
the averages `(1/n) ∑_{k<n} f(T^k x)` converge to `∫ f` almost everywhere.  The proof uses
Garsia's maximal ergodic lemma. -/
noncomputable section
namespace RiemannCurve
open MeasureTheory Filter Topology Finset

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {T : α → α}

/-- `max(0, S_1 g, …, S_n g)`. -/
def maxS (T : α → α) (g : α → ℝ) (n : ℕ) (x : α) : ℝ :=
  (range (n + 1)).sup' nonempty_range_add_one fun k => birkhoffSum T g k x

theorem birkhoffSum_le_maxS (g : α → ℝ) {n k : ℕ} (hk : k ≤ n) (x : α) :
    birkhoffSum T g k x ≤ maxS T g n x :=
  le_sup' (s := range (n + 1)) (fun k => birkhoffSum T g k x) (mem_range.2 (Nat.lt_succ_of_le hk))

theorem maxS_nonneg (g : α → ℝ) (n : ℕ) (x : α) : 0 ≤ maxS T g n x := by
  have h := birkhoffSum_le_maxS (T := T) g (Nat.zero_le n) x
  rwa [birkhoffSum_zero] at h

theorem maxS_le (g : α → ℝ) (n : ℕ) {x : α} (hx : 0 < maxS T g n x) :
    maxS T g n x ≤ g x + maxS T g n (T x) := by
  obtain ⟨k, hk, hkx⟩ := exists_mem_eq_sup' (s := range (n + 1)) nonempty_range_add_one
    fun k => birkhoffSum T g k x
  rw [maxS, hkx] at hx ⊢
  rcases k with _ | j
  · simp [birkhoffSum_zero] at hx
  · rw [birkhoffSum_succ']
    have hj : j ≤ n := by have := mem_range.1 hk; omega
    linarith [birkhoffSum_le_maxS (T := T) g hj (T x)]

theorem integrable_birkhoffSum (hT : MeasurePreserving T μ μ) {g : α → ℝ} (hg : Integrable g μ)
    (k : ℕ) : Integrable (birkhoffSum T g k) μ := by
  unfold birkhoffSum
  exact integrable_finsetSum _ fun i _ => (hT.iterate i).integrable_comp_of_integrable hg

theorem measurable_birkhoffSum (hTm : Measurable T) {g : α → ℝ} (hg : Measurable g) (k : ℕ) :
    Measurable (birkhoffSum T g k) := by
  unfold birkhoffSum; exact Finset.measurable_sum _ fun i _ => hg.comp (hTm.iterate i)

theorem measurable_maxS (hTm : Measurable T) {g : α → ℝ} (hg : Measurable g) (n : ℕ) :
    Measurable (maxS T g n) := by
  have := measurable_birkhoffSum hTm hg
  unfold maxS
  exact Finset.measurable_range_sup'' fun k _ => this k

theorem integrable_maxS (hT : MeasurePreserving T μ μ) {g : α → ℝ} (hg : Integrable g μ)
    (hgm : Measurable g) (n : ℕ) : Integrable (maxS T g n) μ := by
  refine (integrable_finsetSum (range (n + 1)) fun k _ =>
    (integrable_birkhoffSum hT hg k).abs).mono' (measurable_maxS hT.measurable hgm n).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (maxS_nonneg g n x)]
  obtain ⟨k, hk, hkx⟩ := exists_mem_eq_sup' (s := range (n + 1)) nonempty_range_add_one
    fun k => birkhoffSum T g k x
  rw [maxS, hkx]
  exact (le_abs_self _).trans (single_le_sum (f := fun k => |birkhoffSum T g k x|)
    (fun _ _ => abs_nonneg _) hk)

theorem integral_comp_mp (hT : MeasurePreserving T μ μ) {M : α → ℝ} (hMm : Measurable M) :
    ∫ x, M (T x) ∂μ = ∫ x, M x ∂μ := by
  rw [← integral_map hT.aemeasurable (by rw [hT.map_eq]; exact hMm.aestronglyMeasurable),
    hT.map_eq]

theorem garsia_aux (hT : MeasurePreserving T μ μ) {M g : α → ℝ} (hM0 : ∀ x, 0 ≤ M x)
    (hle : ∀ x, 0 < M x → M x ≤ g x + M (T x)) (hMi : Integrable M μ) (hMm : Measurable M)
    (hg : Integrable g μ) : 0 ≤ ∫ x in {x | 0 < M x}, g x ∂μ := by
  have hA : MeasurableSet {x | 0 < M x} := measurableSet_lt measurable_const hMm
  have hMTi : Integrable (fun x => M (T x)) μ := hT.integrable_comp_of_integrable hMi
  have h1 : ∫ x in {x | 0 < M x}, (M x - M (T x)) ∂μ ≤ ∫ x in {x | 0 < M x}, g x ∂μ := by
    refine setIntegral_mono_on (hMi.sub hMTi).integrableOn hg.integrableOn hA fun x hx => ?_
    linarith [hle x hx]
  have h2 : ∫ x in {x | 0 < M x}, M x ∂μ = ∫ x, M x ∂μ := by
    rw [← integral_indicator hA]
    congr 1; funext x
    by_cases hx : 0 < M x
    · simp [hx]
    · rw [Set.indicator_of_notMem (by simpa using hx)]
      linarith [hM0 x, not_lt.1 hx]
  have h3 : ∫ x in {x | 0 < M x}, M (T x) ∂μ ≤ ∫ x, M (T x) ∂μ :=
    setIntegral_le_integral hMTi (Eventually.of_forall fun x => hM0 (T x))
  have h4 := integral_comp_mp hT hMm
  rw [integral_sub hMi.integrableOn hMTi.integrableOn] at h1
  linarith

/-- **Garsia's maximal ergodic lemma.** -/
theorem maximal_lemma (hT : MeasurePreserving T μ μ) {g : α → ℝ} (hg : Integrable g μ)
    (hgm : Measurable g) (n : ℕ) : 0 ≤ ∫ x in {x | 0 < maxS T g n x}, g x ∂μ :=
  garsia_aux hT (maxS_nonneg g n) (fun x hx => maxS_le g n hx) (integrable_maxS hT hg hgm n)
    (measurable_maxS hT.measurable hgm n) hg

theorem maxS_mono (g : α → ℝ) {a b : ℕ} (hab : a ≤ b) (x : α) : maxS T g a x ≤ maxS T g b x := by
  obtain ⟨k, hk, hkx⟩ := exists_mem_eq_sup' (s := range (a + 1)) nonempty_range_add_one
    fun k => birkhoffSum T g k x
  rw [maxS, hkx]
  exact birkhoffSum_le_maxS g (by have := mem_range.1 hk; omega) x

/-- The set where the Birkhoff sums of `g` are unbounded above. -/
def Unb (T : α → α) (g : α → ℝ) : Set α := {x | ∀ M : ℕ, ∃ n, (M : ℝ) < birkhoffSum T g n x}

omit [MeasurableSpace α] in
theorem preimage_Unb (g : α → ℝ) : T ⁻¹' Unb T g = Unb T g := by
  ext x
  simp only [Set.mem_preimage, Unb, Set.mem_setOf_eq]
  have hc := Nat.le_ceil |g x|
  constructor
  · intro h M
    obtain ⟨n, hn⟩ := h (M + ⌈|g x|⌉₊)
    refine ⟨n + 1, ?_⟩
    rw [birkhoffSum_succ']
    push_cast at hn
    linarith [neg_abs_le (g x)]
  · intro h M
    obtain ⟨n, hn⟩ := h (M + ⌈|g x|⌉₊)
    rcases n with _ | m
    · rw [birkhoffSum_zero] at hn
      exact absurd hn (not_lt.2 (Nat.cast_nonneg _))
    · refine ⟨m, ?_⟩
      rw [birkhoffSum_succ'] at hn
      push_cast at hn
      linarith [le_abs_self (g x)]

theorem measurableSet_Unb (hTm : Measurable T) {g : α → ℝ} (hg : Measurable g) :
    MeasurableSet (Unb T g) := by
  have : Unb T g = ⋂ M : ℕ, ⋃ n : ℕ, {x | (M : ℝ) < birkhoffSum T g n x} := by
    ext x; simp [Unb]
  rw [this]
  exact MeasurableSet.iInter fun M => MeasurableSet.iUnion fun n =>
    measurableSet_lt measurable_const (measurable_birkhoffSum hTm hg n)

/-- For `c > ∫ f`, the Birkhoff sums of `f - c` are a.e. bounded above. -/
theorem ae_notMem_Unb (hT : Ergodic T μ) {f : α → ℝ} (hf : Integrable f μ) (hfm : Measurable f)
    {c : ℝ} (hc : ∫ x, f x ∂μ < c) : ∀ᵐ x ∂μ, x ∉ Unb T (fun y => f y - c) := by
  have hgm : Measurable fun y => f y - c := hfm.sub measurable_const
  have hgi : Integrable (fun y => f y - c) μ := hf.sub (integrable_const c)
  rcases hT.toPreErgodic.ae_mem_or_ae_notMem (measurableSet_Unb hT.measurable hgm)
    (preimage_Unb _) with h | h
  · exfalso
    have hmono : Monotone fun n => {x | 0 < maxS T (fun y => f y - c) n x} := fun a b hab x hx =>
      lt_of_lt_of_le hx (maxS_mono _ hab x)
    have hsm : ∀ n, MeasurableSet {x | 0 < maxS T (fun y => f y - c) n x} := fun n =>
      measurableSet_lt measurable_const (measurable_maxS hT.measurable hgm n)
    have hfull : ∀ᵐ x ∂μ, x ∈ ⋃ n, {x | 0 < maxS T (fun y => f y - c) n x} := by
      filter_upwards [h] with x hx
      obtain ⟨n, hn⟩ := hx 0
      exact Set.mem_iUnion.2 ⟨n, lt_of_lt_of_le (by simpa using hn) (birkhoffSum_le_maxS _ le_rfl x)⟩
    have ht := tendsto_setIntegral_of_monotone hsm hmono hgi.integrableOn
    rw [Measure.restrict_eq_self_of_ae_mem hfull] at ht
    have h0 : 0 ≤ ∫ x, (f x - c) ∂μ :=
      ge_of_tendsto' ht fun n => maximal_lemma hT.toMeasurePreserving hgi hgm n
    rw [integral_sub hf (integrable_const c)] at h0
    simp at h0
    linarith
  · exact h

theorem birkhoffSum_sub_const (f : α → ℝ) (c : ℝ) (n : ℕ) (x : α) :
    birkhoffSum T (fun y => f y - c) n x = birkhoffSum T f n x - n * c := by
  simp [birkhoffSum, Finset.sum_sub_distrib]

theorem ae_eventually_lt (hT : Ergodic T μ) {f : α → ℝ} (hf : Integrable f μ) (hfm : Measurable f) :
    ∀ᵐ x ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, birkhoffAverage ℝ T f n x < ∫ y, f y ∂μ + ε := by
  have hall : ∀ᵐ x ∂μ, ∀ q : ℚ, ∫ y, f y ∂μ < q → x ∉ Unb T (fun y => f y - q) := by
    rw [ae_all_iff]; intro q
    by_cases hq : ∫ y, f y ∂μ < q
    · filter_upwards [ae_notMem_Unb hT hf hfm hq] with x hx _ using hx
    · exact Eventually.of_forall fun x h => absurd h hq
  filter_upwards [hall] with x hx ε hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show ∫ y, f y ∂μ < ∫ y, f y ∂μ + ε / 2 by linarith)
  have hnot := hx q hq1
  simp only [Unb, Set.mem_setOf_eq, not_forall, not_exists, not_lt] at hnot
  obtain ⟨M, hM⟩ := hnot
  have hev : ∀ᶠ n : ℕ in atTop, (M : ℝ) / n < ε / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)).eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  have hS := hM n
  rw [birkhoffSum_sub_const] at hS
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have : birkhoffAverage ℝ T f n x ≤ q + M / n := by
    rw [birkhoffAverage, smul_eq_mul, inv_mul_le_iff₀ hnpos, mul_add, mul_div_cancel₀ _ hnpos.ne']
    linarith
  linarith

/-- **Birkhoff's pointwise ergodic theorem** (ergodic case). -/
theorem birkhoff_ergodic (hT : Ergodic T μ) {f : α → ℝ} (hf : Integrable f μ) (hfm : Measurable f) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => birkhoffAverage ℝ T f n x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  filter_upwards [ae_eventually_lt hT hf hfm, ae_eventually_lt hT hf.neg hfm.neg] with x h1 h2
  simp only [Pi.neg_apply, integral_neg] at h2
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [h2 (∫ y, f y ∂μ - a) (by linarith)] with n hn
    have : birkhoffAverage ℝ T (-f) n x = -birkhoffAverage ℝ T f n x := by
      rw [birkhoffAverage_neg]; rfl
    rw [this] at hn
    linarith
  · filter_upwards [h1 (b - ∫ y, f y ∂μ) (by linarith)] with n hn
    linarith

end RiemannCurve
