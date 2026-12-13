import RiemannCurve.Digits
import RiemannCurve.LemmaOdd
import RiemannCurve.Framework

/-! # The exceptional set: compactness and the upper bound `dim ≤ 1/3`

`E` is the closure of `{X(s)/2 : s ∈ [0,1)}`. At the scale `3^{-3 k_j}` it is covered by at most
`3^{k_j}` intervals on which, by Lemma 9.1, the curve oscillates by `O(3^{-3 k_j})`. -/
noncomputable section
namespace RiemannCurve
open Set Metric MeasureTheory Filter Topology
open scoped ENNReal NNReal
open Classical

/-- The map to the exceptional set. -/
def psi (s : ℝ) : ℝ := Xs s / 2

/-- The exceptional set of times. -/
def Eset : Set ℝ := closure (psi '' Ico 0 1)

theorem Xs_mem_Icc (s : ℝ) : Xs s ∈ Icc (0 : ℝ) 1 := by
  have h := Xs_mem s 0
  simp [P_zero] at h
  exact ⟨h.1, h.2⟩

theorem Eset_subset : Eset ⊆ Icc 0 1 := by
  refine closure_minimal ?_ isClosed_Icc
  rintro _ ⟨s, -, rfl⟩
  have h := Xs_mem_Icc s
  exact ⟨by unfold psi; linarith [h.1], by unfold psi; linarith [h.2]⟩

theorem isCompact_Eset : IsCompact Eset :=
  isCompact_Icc.of_isClosed_subset isClosed_closure Eset_subset

/-- The prefix numerators of length `k_j`. -/
def Pref (j : ℕ) : Finset ℕ :=
  (Finset.range (3 ^ kk j)).filter (fun p => ∃ s ∈ Ico (0 : ℝ) 1, P s (kk j) = p)

theorem card_Pref (j : ℕ) : (Pref j).card ≤ 3 ^ kk j :=
  (Finset.card_filter_le _ _).trans (Finset.card_range _).le

theorem mem_Pref {j p : ℕ} (hp : p ∈ Pref j) :
    Odd p ∧ Nat.Coprime p (3 ^ kk j) ∧ p < 3 ^ kk j := by
  obtain ⟨h1, s, -, rfl⟩ := Finset.mem_filter.mp hp
  exact ⟨P_kk_odd s j, P_kk_coprime s j, Finset.mem_range.mp h1⟩

/-- The covering intervals. -/
def Ipiece (j p : ℕ) : Set ℝ :=
  Icc ((p : ℝ) / 3 ^ kk j / 2) (((p : ℝ) / 3 ^ kk j + 1 / ((3 : ℝ) ^ kk j) ^ 3) / 2)

theorem psi_mem_Ipiece (s : ℝ) (j : ℕ) : psi s ∈ Ipiece j (P s (kk j)) := by
  have h1 := (Xs_mem s (kk j)).1
  have h2 := Xs_block s j
  have e : (1 / 3 : ℝ) ^ (3 * kk j) = 1 / ((3 : ℝ) ^ kk j) ^ 3 := by
    rw [one_div_pow, ← pow_mul, mul_comm]
  rw [e] at h2
  exact ⟨by unfold psi; linarith, by unfold psi; linarith⟩

theorem Eset_cover (j : ℕ) : Eset ⊆ ⋃ p ∈ Pref j, Ipiece j p := by
  refine closure_minimal ?_ (isClosed_biUnion_finset (fun p _ => isClosed_Icc))
  rintro _ ⟨s, hs, rfl⟩
  exact mem_iUnion₂.mpr ⟨P s (kk j), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (P_lt s _), s, hs, rfl⟩,
    psi_mem_Ipiece s j⟩

/-- The graph pieces. -/
def Gpiece (j p : ℕ) : Set (ℝ × ℂ) := (fun x => (x, curve x)) '' Ipiece j p

theorem Eset_graph_cover (j : ℕ) : spaceGraph curve Eset ⊆ ⋃ p ∈ Pref j, Gpiece j p := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (Eset_cover j hx)
  exact mem_iUnion₂.mpr ⟨p, hp, x, hxp, rfl⟩

theorem three_le_pow_kk (j : ℕ) : 3 ≤ 3 ^ kk j := by
  calc 3 = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ kk j := Nat.pow_le_pow_right (by norm_num) (by have := four_le_kk j; omega)

theorem odd_pow_three (k : ℕ) : Odd (3 ^ k) := Odd.pow (by decide)

/-- Diameter of the graph pieces. -/
theorem ediam_Gpiece {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ p q : ℕ, Odd p → Odd q → 3 ≤ q → p < q →
    Nat.Coprime p q → ∀ h : ℝ, 0 ≤ h → h ≤ 1 / (q : ℝ) ^ 3 →
    ‖curve (((p : ℝ) / q + h) / 2) - curve ((p : ℝ) / q / 2)‖ ≤ C / (q : ℝ) ^ 3)
    {j p : ℕ} (hp : p ∈ Pref j) :
    Metric.ediam (Gpiece j p) ≤ ENNReal.ofReal ((2 * C + 1) / ((3 : ℝ) ^ kk j) ^ 3) := by
  obtain ⟨hodd, hcop, hlt⟩ := mem_Pref hp
  set q : ℕ := 3 ^ kk j with hq
  have hqR : ((q : ℕ) : ℝ) = (3 : ℝ) ^ kk j := by rw [hq]; push_cast; ring
  have hq3 : (0 : ℝ) < ((3 : ℝ) ^ kk j) ^ 3 := by positivity
  -- each point is within `C q^{-3}` of the base value
  have near : ∀ x ∈ Ipiece j p, ‖curve x - curve ((p : ℝ) / q / 2)‖ ≤ C / ((3 : ℝ) ^ kk j) ^ 3 := by
    intro x hx
    have h := hC p q hodd (odd_pow_three _) (three_le_pow_kk j) hlt hcop (2 * x - p / q)
      (by rw [hqR]; linarith [hx.1]) (by rw [hqR]; linarith [hx.2])
    rw [show ((p : ℝ) / q + (2 * x - p / q)) / 2 = x by ring, hqR] at h
    rw [hqR]; exact h
  apply Metric.ediam_le
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [Prod.dist_eq]
  apply max_le
  · rw [Real.dist_eq, abs_le]
    have h1 := hx.1; have h2 := hx.2; have h3 := hx'.1; have h4 := hx'.2
    have : 0 ≤ C / ((3 : ℝ) ^ kk j) ^ 3 := by positivity
    constructor
    · have : (2 * C + 1) / ((3 : ℝ) ^ kk j) ^ 3 = 2 * (C / ((3 : ℝ) ^ kk j) ^ 3) + 1 / ((3 : ℝ) ^ kk j) ^ 3 := by ring
      linarith
    · have : (2 * C + 1) / ((3 : ℝ) ^ kk j) ^ 3 = 2 * (C / ((3 : ℝ) ^ kk j) ^ 3) + 1 / ((3 : ℝ) ^ kk j) ^ 3 := by ring
      linarith
  · rw [dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub (curve x) (curve ((p : ℝ) / q / 2)) (curve x')
    have h1 := near x hx
    have h2 := near x' hx'
    rw [norm_sub_rev (curve ((p : ℝ) / q / 2)) (curve x')] at this
    have : (2 * C + 1) / ((3 : ℝ) ^ kk j) ^ 3 = 2 * (C / ((3 : ℝ) ^ kk j) ^ 3) + 1 / ((3 : ℝ) ^ kk j) ^ 3 := by ring
    have : 0 ≤ 1 / ((3 : ℝ) ^ kk j) ^ 3 := by positivity
    linarith

theorem tendsto_kk : Tendsto kk atTop atTop :=
  tendsto_atTop_mono (fun j => show id j ≤ kk j by simp only [id]; have := le_kk j; omega) tendsto_id

/-- The space graph over `E` has Hausdorff dimension at most `1/3`. -/
theorem dimH_graph_le : dimH (spaceGraph curve Eset) ≤ ENNReal.ofReal (1 / 3) := by
  obtain ⟨C, hC0, hC⟩ := lemma_odd
  have key : ∀ d : ℝ≥0, 1 / 3 < (d : ℝ) → μH[d] (spaceGraph curve Eset) = 0 := by
    intro d hd
    set r : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal ((2 * C + 1) / ((3 : ℝ) ^ kk j) ^ 3) with hr
    -- sizes tend to zero
    have hpow : Tendsto (fun j => ((3 : ℝ) ^ kk j)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).comp tendsto_kk
    have hr0 : Tendsto r atTop (𝓝 0) := by
      rw [show (0 : ℝ≥0∞) = ENNReal.ofReal 0 by simp]
      refine ENNReal.tendsto_ofReal ?_
      have : Tendsto (fun j => ((3 : ℝ) ^ kk j) ^ 3) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hpow
      have h := this.inv_tendsto_atTop.const_mul (2 * C + 1)
      rw [mul_zero] at h
      exact h.congr (fun j => by simp [div_eq_mul_inv])
    have hcov := Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) (spaceGraph curve Eset) r hr0
      (fun j (p : Pref j) => Gpiece j p)
      (Eventually.of_forall (fun j p => ediam_Gpiece hC0 hC p.2))
      (Eventually.of_forall (fun j x hx => by
        obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (Eset_graph_cover j hx)
        exact mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩))
    -- the sums tend to zero
    set a : ℕ → ℝ := fun j => (3 : ℝ) ^ kk j * ((2 * C + 1) / ((3 : ℝ) ^ kk j) ^ 3) ^ (d : ℝ) with ha
    have ha0 : Tendsto a atTop (𝓝 0) := by
      have e : ∀ j, a j = (2 * C + 1) ^ (d : ℝ) * ((3 : ℝ) ^ kk j) ^ (-(3 * (d : ℝ) - 1)) := by
        intro j
        have h3 : (0 : ℝ) < (3 : ℝ) ^ kk j := by positivity
        show (3 : ℝ) ^ kk j * ((2 * C + 1) / ((3 : ℝ) ^ kk j) ^ 3) ^ (d : ℝ) = _
        rw [Real.div_rpow (by linarith) (by positivity), ← Real.rpow_natCast ((3 : ℝ) ^ kk j) 3,
          ← Real.rpow_mul h3.le, Real.rpow_neg h3.le, Real.rpow_sub h3, Real.rpow_one]
        push_cast; field_simp
      have h1 := (tendsto_rpow_neg_atTop (show 0 < 3 * (d : ℝ) - 1 by linarith)).comp hpow
      have h2 := h1.const_mul ((2 * C + 1) ^ (d : ℝ))
      rw [mul_zero] at h2
      exact h2.congr (fun j => (e j).symm)
    have hsum : ∀ j, ∑ p : Pref j, ediam (Gpiece j p) ^ (d : ℝ) ≤ ENNReal.ofReal (a j) := by
      intro j
      calc ∑ p : Pref j, ediam (Gpiece j p) ^ (d : ℝ) ≤ ∑ _p : Pref j, r j ^ (d : ℝ) :=
            Finset.sum_le_sum (fun p _ => ENNReal.rpow_le_rpow (ediam_Gpiece hC0 hC p.2) (by positivity))
        _ = (Pref j).card * r j ^ (d : ℝ) := by simp
        _ ≤ ((3 : ℝ≥0∞) ^ kk j) * r j ^ (d : ℝ) := by
            gcongr; exact_mod_cast card_Pref j
        _ = ENNReal.ofReal (a j) := by
            rw [hr, ha, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg
              (by positivity) (by positivity)]
            congr 1; rw [ENNReal.ofReal_pow (by norm_num)]; simp
    have hlim : Tendsto (fun j => ∑ p : Pref j, ediam (Gpiece j p) ^ (d : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j => ENNReal.ofReal (a j)) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal ha0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le) hsum
    rw [hlim.liminf_eq] at hcov
    exact le_antisymm hcov bot_le
  refine le_of_forall_gt_imp_ge_of_dense (fun c hc => ?_)
  obtain ⟨d, hd1, hd2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
  have hd : 1 / 3 < (d : ℝ) := by
    have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mp
      (show ENNReal.ofReal (1 / 3) < ENNReal.ofReal d by simpa using hd1)
    exact this
  exact (dimH_le_of_hausdorffMeasure_ne_top (by rw [key d hd]; exact ENNReal.zero_ne_top)).trans hd2.le

end RiemannCurve
