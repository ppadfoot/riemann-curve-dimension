import RiemannCurve.Statements

/-! # Critical Hausdorff measures from fine covers (abstract part of §8)

A *good cover* of a set `Y ⊆ ℝ` for a map `f` is a countable cover by pieces of length
`ℓ ≤ δ` on which `f` oscillates by at most `η ℓ^{3/4}`.  A set is *critical* for `f` when,
for every `η > 0`, it is covered by a good cover with parameter `η` and bounded total length
together with a good cover with a fixed parameter and arbitrarily small total length.
Critical sets have `μH^{4/3}`-null images, and `μH^{5/4}`-null scalar graphs. -/
noncomputable section
namespace RiemannCurve
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

theorem small_rpow {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    ∃ δ₁ > 0, ∀ δ, 0 ≤ δ → δ ≤ δ₁ → δ ^ p ≤ x := by
  refine ⟨x ^ (1 / p), by positivity, fun δ h0 h1 => ?_⟩
  calc δ ^ p ≤ (x ^ (1 / p)) ^ p := Real.rpow_le_rpow h0 h1 hp.le
    _ = x := by rw [← Real.rpow_mul hx.le, one_div_mul_cancel hp.ne', Real.rpow_one]

theorem exists_real_le {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
  obtain ⟨r, hr0, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  exact ⟨r, ENNReal.ofReal_pos.1 h1, h2.le⟩

section Small
variable {X : Type*} [EMetricSpace X]

/-- A countable cover of `S` by sets of diameter `≤ r` with `d`-cost `≤ c`. -/
def SmallCover (S : Set X) (d : ℝ) (r c : ℝ≥0∞) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (t : ι → Set X),
    S ⊆ ⋃ i, t i ∧ (∀ i, ediam (t i) ≤ r) ∧ ∑' i, ediam (t i) ^ d ≤ c

theorem SmallCover.mono {S S' : Set X} {d : ℝ} {r r' c c' : ℝ≥0∞} (h : SmallCover S d r c)
    (hS : S' ⊆ S) (hr : r ≤ r') (hc : c ≤ c') : SmallCover S' d r' c' := by
  obtain ⟨ι, hι, t, h1, h2, h3⟩ := h
  exact ⟨ι, hι, t, hS.trans h1, fun i => (h2 i).trans hr, h3.trans hc⟩

theorem SmallCover.union {S₁ S₂ : Set X} {d : ℝ} {r c₁ c₂ : ℝ≥0∞}
    (h₁ : SmallCover S₁ d r c₁) (h₂ : SmallCover S₂ d r c₂) :
    SmallCover (S₁ ∪ S₂) d r (c₁ + c₂) := by
  obtain ⟨ι₁, _, t₁, hS₁, hr₁, hc₁⟩ := h₁
  obtain ⟨ι₂, _, t₂, hS₂, hr₂, hc₂⟩ := h₂
  refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim t₁ t₂, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hS₁ hx); exact mem_iUnion.2 ⟨Sum.inl i, hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hS₂ hx); exact mem_iUnion.2 ⟨Sum.inr i, hi⟩
  · rintro (i | i); exacts [hr₁ i, hr₂ i]
  · rw [ENNReal.summable.tsum_sum ENNReal.summable]
    exact add_le_add hc₁ hc₂

/-- Covers of arbitrarily small size and cost give a null Hausdorff measure. -/
theorem hausdorff_zero [MeasurableSpace X] [BorelSpace X] {S : Set X} {d : ℝ}
    (H : ∀ ε : ℝ≥0∞, 0 < ε → SmallCover S d ε ε) : μH[d] S = 0 := by
  have H' : ∀ n : ℕ, SmallCover S d ((n : ℝ≥0∞) + 1)⁻¹ ((n : ℝ≥0∞) + 1)⁻¹ :=
    fun n => H _ (ENNReal.inv_pos.2 (by simp))
  unfold SmallCover at H'
  choose ι hι t hS hr hc using H'
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) :=
    (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr
      (fun n => by simp)
  have key := Measure.hausdorffMeasure_le_liminf_tsum d S _ hlim t (Eventually.of_forall hr)
    (Eventually.of_forall hS)
  have h2 : Tendsto (fun n => ∑' i, ediam (t n i) ^ d) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) hc
  rw [h2.liminf_eq] at key
  exact le_antisymm key bot_le

end Small

section Good
variable {Z : Type*} [PseudoMetricSpace Z] {W : Type*} [PseudoMetricSpace W]

/-- A countable cover of `Y` by pieces of length `ℓ ≤ δ` on which `f` oscillates by at most
`η ℓ^{3/4}`, of total length at most `L`. -/
def GoodCover (f : ℝ → Z) (Y : Set ℝ) (η δ : ℝ) (L : ℝ≥0∞) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (T : ι → Set ℝ) (ℓ : ι → ℝ),
    Y ⊆ ⋃ i, T i ∧ (∀ i, 0 < ℓ i ∧ ℓ i ≤ δ) ∧
    (∀ i, ∀ a ∈ T i, ∀ b ∈ T i, dist a b ≤ ℓ i ∧ dist (f a) (f b) ≤ η * ℓ i ^ (3 / 4 : ℝ)) ∧
    ∑' i, ENNReal.ofReal (ℓ i) ≤ L

theorem GoodCover.mono {f : ℝ → Z} {Y Y' : Set ℝ} {η η' δ δ' : ℝ} {L L' : ℝ≥0∞}
    (h : GoodCover f Y η δ L) (hY : Y' ⊆ Y) (hη : η ≤ η') (hδ : δ ≤ δ') (hL : L ≤ L') :
    GoodCover f Y' η' δ' L' := by
  obtain ⟨ι, hι, T, ℓ, h1, h2, h3, h4⟩ := h
  refine ⟨ι, hι, T, ℓ, hY.trans h1, fun i => ⟨(h2 i).1, (h2 i).2.trans hδ⟩,
    fun i a ha b hb => ⟨(h3 i a ha b hb).1, (h3 i a ha b hb).2.trans ?_⟩, h4.trans hL⟩
  exact mul_le_mul_of_nonneg_right hη (Real.rpow_nonneg (h2 i).1.le _)

theorem GoodCover.union {f : ℝ → Z} {Y₁ Y₂ : Set ℝ} {η δ : ℝ} {L₁ L₂ : ℝ≥0∞}
    (h₁ : GoodCover f Y₁ η δ L₁) (h₂ : GoodCover f Y₂ η δ L₂) :
    GoodCover f (Y₁ ∪ Y₂) η δ (L₁ + L₂) := by
  obtain ⟨ι₁, _, T₁, ℓ₁, hY₁, hl₁, ho₁, hs₁⟩ := h₁
  obtain ⟨ι₂, _, T₂, ℓ₂, hY₂, hl₂, ho₂, hs₂⟩ := h₂
  refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim T₁ T₂, Sum.elim ℓ₁ ℓ₂, ?_, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hY₁ hx); exact mem_iUnion.2 ⟨Sum.inl i, hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hY₂ hx); exact mem_iUnion.2 ⟨Sum.inr i, hi⟩
  · rintro (i | i); exacts [hl₁ i, hl₂ i]
  · rintro (i | i); exacts [ho₁ i, ho₂ i]
  · rw [ENNReal.summable.tsum_sum ENNReal.summable]
    exact add_le_add hs₁ hs₂

theorem len_le {ℓ δ : ℝ} (h0 : 0 < ℓ) (h1 : ℓ ≤ δ) :
    ℓ ≤ δ ^ (1 / 4 : ℝ) * ℓ ^ (3 / 4 : ℝ) := by
  calc ℓ = ℓ ^ (1 / 4 : ℝ) * ℓ ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add h0]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0.le h1 (by norm_num))
        (by positivity)

/-- Transfer of good covers along a map controlled by `f` and the parameter. -/
theorem GoodCover.of_dist_le {f : ℝ → Z} {g : ℝ → W} {Y : Set ℝ} {η δ c K : ℝ} {L : ℝ≥0∞}
    (h : GoodCover f Y η δ L) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hg : ∀ a b, dist (g a) (g b) ≤ c * dist (f a) (f b) + K * dist a b) :
    GoodCover g Y (c * η + K * δ ^ (1 / 4 : ℝ)) δ L := by
  obtain ⟨ι, hι, T, ℓ, h1, h2, h3, h4⟩ := h
  refine ⟨ι, hι, T, ℓ, h1, h2, fun i a ha b hb => ⟨(h3 i a ha b hb).1, ?_⟩, h4⟩
  have e1 := (h3 i a ha b hb).1
  have e2 := (h3 i a ha b hb).2
  have e3 := len_le (h2 i).1 (h2 i).2
  calc dist (g a) (g b) ≤ c * dist (f a) (f b) + K * dist a b := hg a b
    _ ≤ c * (η * ℓ i ^ (3 / 4 : ℝ)) + K * (δ ^ (1 / 4 : ℝ) * ℓ i ^ (3 / 4 : ℝ)) := by
        gcongr; exact e1.trans e3
    _ = _ := by ring

/-- Change of variables by a map scaling distances by `λ`. -/
theorem GoodCover.reparam {F : ℝ → Z} {f : ℝ → W} {X : Set ℝ} {η δ lam : ℝ} {L : ℝ≥0∞}
    (h : GoodCover F X η δ L) (hlam : 0 < lam) (φ : ℝ → ℝ)
    (hφ : ∀ a b, dist (φ a) (φ b) = lam * dist a b)
    (hf : ∀ a b, dist (f a) (f b) ≤ dist (F (φ a)) (F (φ b))) :
    GoodCover f (φ ⁻¹' X) (η * lam ^ (3 / 4 : ℝ)) (δ / lam) (L * ENNReal.ofReal lam⁻¹) := by
  obtain ⟨ι, hι, T, ℓ, h1, h2, h3, h4⟩ := h
  refine ⟨ι, hι, fun i => φ ⁻¹' T i, fun i => ℓ i / lam, ?_, ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨i, hi⟩ := mem_iUnion.1 (h1 hx); exact mem_iUnion.2 ⟨i, hi⟩
  · intro i
    exact ⟨div_pos (h2 i).1 hlam, div_le_div_of_nonneg_right (h2 i).2 hlam.le⟩
  · intro i a ha b hb
    have e := h3 i (φ a) ha (φ b) hb
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hlam, mul_comm, ← hφ]; exact e.1
    · calc dist (f a) (f b) ≤ η * ℓ i ^ (3 / 4 : ℝ) := (hf a b).trans e.2
        _ = η * lam ^ (3 / 4 : ℝ) * (ℓ i / lam) ^ (3 / 4 : ℝ) := by
          rw [Real.div_rpow (h2 i).1.le hlam.le]
          field_simp
  · calc ∑' i, ENNReal.ofReal (ℓ i / lam)
        = ∑' i, ENNReal.ofReal (ℓ i) * ENNReal.ofReal lam⁻¹ := by
          congr 1; funext i; rw [div_eq_mul_inv, ENNReal.ofReal_mul (h2 i).1.le]
      _ = (∑' i, ENNReal.ofReal (ℓ i)) * ENNReal.ofReal lam⁻¹ := ENNReal.tsum_mul_right
      _ ≤ _ := by gcongr

/-- A good cover gives a cover of the image. -/
theorem GoodCover.smallCover {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : ℝ → Z} {Y : Set ℝ} {η δ : ℝ} {L : ℝ≥0∞} (h : GoodCover f Y η δ L) (hη : 0 ≤ η) :
    SmallCover (f '' Y) (4 / 3) (ENNReal.ofReal (η * δ ^ (3 / 4 : ℝ)))
      (ENNReal.ofReal (η ^ (4 / 3 : ℝ)) * L) := by
  obtain ⟨ι, hι, T, ℓ, h1, h2, h3, h4⟩ := h
  have hd : ∀ i, ediam (f '' T i) ≤ ENNReal.ofReal (η * ℓ i ^ (3 / 4 : ℝ)) := by
    intro i
    refine ediam_le ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (h3 i a ha b hb).2
  refine ⟨ι, hι, fun i => f '' T i, ?_, fun i => (hd i).trans ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h1 hx); exact mem_iUnion.2 ⟨i, mem_image_of_mem f hi⟩
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (h2 i).1.le (h2 i).2 (by norm_num)) hη)
  · calc ∑' i, ediam (f '' T i) ^ (4 / 3 : ℝ)
        ≤ ∑' i, ENNReal.ofReal (η ^ (4 / 3 : ℝ)) * ENNReal.ofReal (ℓ i) := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          calc ediam (f '' T i) ^ (4 / 3 : ℝ)
              ≤ ENNReal.ofReal (η * ℓ i ^ (3 / 4 : ℝ)) ^ (4 / 3 : ℝ) :=
                ENNReal.rpow_le_rpow (hd i) (by norm_num)
            _ = ENNReal.ofReal (η ^ (4 / 3 : ℝ)) * ENNReal.ofReal (ℓ i) := by
                rw [ENNReal.ofReal_rpow_of_nonneg (by have := (h2 i).1; positivity) (by norm_num),
                  ← ENNReal.ofReal_mul (by positivity),
                  Real.mul_rpow hη (by have := (h2 i).1; positivity),
                  ← Real.rpow_mul (h2 i).1.le]
                norm_num
      _ = ENNReal.ofReal (η ^ (4 / 3 : ℝ)) * ∑' i, ENNReal.ofReal (ℓ i) := ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr

end Good

section Scalar

/-- Squares covering the graph of a scalar function over a good cover. -/
theorem GoodCover.scalarCover {f : ℝ → ℝ} {Y : Set ℝ} {η δ : ℝ} {L : ℝ≥0∞}
    (h : GoodCover f Y η δ L) (hη : 0 ≤ η) :
    SmallCover ((fun x => (x, f x)) '' Y) (5 / 4) (ENNReal.ofReal δ)
      (ENNReal.ofReal (2 * η + 2 * δ ^ (1 / 4 : ℝ)) * L) := by
  obtain ⟨ι, hι, T, ℓ, h1, h2, h3, h4⟩ := h
  classical
  let w : ι → ℝ := fun i => η * ℓ i ^ (3 / 4 : ℝ)
  let y : ι → ℝ := fun i => if hT : (T i).Nonempty then f hT.some else 0
  let N : ι → ℕ := fun i => ⌈2 * w i / ℓ i⌉₊ + 1
  let P : ι × ℕ → Set (ℝ × ℝ) := fun p =>
    if p.2 < N p.1 then {q | q.1 ∈ T p.1 ∧ q.2 ∈ Icc (y p.1 - w p.1 + p.2 * ℓ p.1)
      (y p.1 - w p.1 + (p.2 + 1) * ℓ p.1)} else ∅
  have hw : ∀ i, 0 ≤ w i := fun i => by have := (h2 i).1; positivity
  have hdP : ∀ p : ι × ℕ, ediam (P p) ≤ if p.2 < N p.1 then ENNReal.ofReal (ℓ p.1) else 0 := by
    rintro ⟨i, k⟩
    by_cases hk : k < N i
    · simp only [P, hk, if_true]
      refine ediam_le ?_
      rintro q ⟨hq1, hq2⟩ r ⟨hr1, hr2⟩
      rw [Prod.edist_eq, edist_dist, edist_dist]
      refine max_le (ENNReal.ofReal_le_ofReal (h3 i _ hq1 _ hr1).1) (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.dist_eq, abs_le]; constructor <;> nlinarith [hq2.1, hq2.2, hr2.1, hr2.2]
    · simp [P, hk]
  refine ⟨ι × ℕ, inferInstance, P, ?_, fun p => (hdP p).trans ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h1 hx)
    have hT : (T i).Nonempty := ⟨x, hi⟩
    have hy : y i = f hT.some := by simp [y, hT]
    have hfx := (h3 i x hi _ hT.some_mem).2
    rw [Real.dist_eq, abs_le, ← hy] at hfx
    have hl := (h2 i).1
    set s := (f x - (y i - w i)) / ℓ i with hs
    have hs0 : 0 ≤ s := div_nonneg (by linarith [hfx.1]) hl.le
    refine mem_iUnion.2 ⟨(i, ⌊s⌋₊), ?_⟩
    have hk : ⌊s⌋₊ < N i := by
      have : s ≤ 2 * w i / ℓ i := div_le_div_of_nonneg_right (by linarith [hfx.2]) hl.le
      exact Nat.lt_succ_of_le ((Nat.floor_mono this).trans (Nat.floor_le_ceil _))
    simp only [P, hk, if_true, mem_ofPred_eq, mem_Icc]
    have e1 := Nat.floor_le hs0
    have e2 := Nat.lt_floor_add_one s
    rw [hs, le_div_iff₀ hl] at e1
    rw [hs, div_lt_iff₀ hl] at e2
    exact ⟨hi, by linarith, by linarith⟩
  · split_ifs
    · exact ENNReal.ofReal_le_ofReal (h2 p.1).2
    · exact bot_le
  · have hterm : ∀ i, ∑' k, ediam (P (i, k)) ^ (5 / 4 : ℝ) ≤
        ENNReal.ofReal (2 * η + 2 * δ ^ (1 / 4 : ℝ)) * ENNReal.ofReal (ℓ i) := by
      intro i
      have hl := (h2 i).1
      calc ∑' k, ediam (P (i, k)) ^ (5 / 4 : ℝ)
          ≤ ∑' k, (if k < N i then ENNReal.ofReal (ℓ i ^ (5 / 4 : ℝ)) else 0) := by
            refine ENNReal.tsum_le_tsum fun k => ?_
            have := hdP (i, k)
            simp only at this
            split_ifs with hk
            · rw [if_pos hk] at this
              rw [← ENNReal.ofReal_rpow_of_nonneg hl.le (by norm_num)]
              exact ENNReal.rpow_le_rpow this (by norm_num)
            · rw [if_neg hk, nonpos_iff_eq_zero] at this
              rw [this, ENNReal.zero_rpow_of_pos (by norm_num)]
        _ = ∑ k ∈ Finset.range (N i), ENNReal.ofReal (ℓ i ^ (5 / 4 : ℝ)) := by
            rw [tsum_eq_sum (s := Finset.range (N i))]
            · exact Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.1 hk)
            · intro k hk; rw [if_neg (by simpa using hk)]
        _ = ENNReal.ofReal (N i * ℓ i ^ (5 / 4 : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal ((2 * η + 2 * δ ^ (1 / 4 : ℝ)) * ℓ i) := by
            apply ENNReal.ofReal_le_ofReal
            have hN : (N i : ℝ) ≤ 2 * w i / ℓ i + 2 := by
              have := Nat.ceil_lt_add_one (show 0 ≤ 2 * w i / ℓ i by have := hw i; positivity)
              simp only [N]; push_cast; linarith
            have e1 : 2 * w i / ℓ i * ℓ i ^ (5 / 4 : ℝ) = 2 * η * ℓ i := by
              simp only [w]
              have : ℓ i ^ (5 / 4 : ℝ) = ℓ i ^ (1 / 4 : ℝ) * ℓ i := by
                rw [← Real.rpow_add_one hl.ne']; norm_num
              rw [this]
              have : ℓ i ^ (3 / 4 : ℝ) * ℓ i ^ (1 / 4 : ℝ) = ℓ i := by
                rw [← Real.rpow_add hl]; norm_num
              calc 2 * (η * ℓ i ^ (3 / 4 : ℝ)) / ℓ i * (ℓ i ^ (1 / 4 : ℝ) * ℓ i)
                  = 2 * η * (ℓ i ^ (3 / 4 : ℝ) * ℓ i ^ (1 / 4 : ℝ)) := by field_simp
                _ = 2 * η * ℓ i := by rw [this]
            have e2 : ℓ i ^ (5 / 4 : ℝ) ≤ δ ^ (1 / 4 : ℝ) * ℓ i := by
              have : ℓ i ^ (5 / 4 : ℝ) = ℓ i ^ (1 / 4 : ℝ) * ℓ i := by
                rw [← Real.rpow_add_one hl.ne']; norm_num
              rw [this]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hl.le (h2 i).2 (by norm_num)) hl.le
            calc (N i : ℝ) * ℓ i ^ (5 / 4 : ℝ) ≤ (2 * w i / ℓ i + 2) * ℓ i ^ (5 / 4 : ℝ) :=
                  mul_le_mul_of_nonneg_right hN (by positivity)
              _ = 2 * η * ℓ i + 2 * ℓ i ^ (5 / 4 : ℝ) := by rw [add_mul, e1]
              _ ≤ _ := by nlinarith
        _ = _ := ENNReal.ofReal_mul (add_nonneg (by positivity)
            (mul_nonneg zero_le_two (Real.rpow_nonneg (hl.le.trans (h2 i).2) _)))
    calc ∑' p : ι × ℕ, ediam (P p) ^ (5 / 4 : ℝ)
        = ∑' i, ∑' k, ediam (P (i, k)) ^ (5 / 4 : ℝ) := ENNReal.tsum_prod'
      _ ≤ ∑' i, ENNReal.ofReal (2 * η + 2 * δ ^ (1 / 4 : ℝ)) * ENNReal.ofReal (ℓ i) :=
          ENNReal.tsum_le_tsum hterm
      _ = _ * ∑' i, ENNReal.ofReal (ℓ i) := ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr

end Scalar

section Crit
variable {Z : Type*} [PseudoMetricSpace Z] {W : Type*} [PseudoMetricSpace W]

/-- `Y` is critical for `f`: for every `η > 0` and every small `δ`, it is covered by a good
cover with parameter `η` and length `≤ L` together with a good cover with parameter `C` and
arbitrarily small length. -/
def Critical (f : ℝ → Z) (Y : Set ℝ) : Prop :=
  ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀ η > 0, ∃ δ₀ > 0, δ₀ ≤ 1 ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ ε > 0,
    ∃ Y₁ Y₂, Y ⊆ Y₁ ∪ Y₂ ∧ GoodCover f Y₁ η δ (ENNReal.ofReal L) ∧
      GoodCover f Y₂ C δ (ENNReal.ofReal ε)

theorem Critical.mono {f : ℝ → Z} {Y Y' : Set ℝ} (h : Critical f Y) (hY : Y' ⊆ Y) :
    Critical f Y' := by
  obtain ⟨C, L, hC, hL, H⟩ := h
  refine ⟨C, L, hC, hL, fun η hη => ?_⟩
  obtain ⟨δ₀, h0, h1, H⟩ := H η hη
  refine ⟨δ₀, h0, h1, fun δ hδ hδ' ε hε => ?_⟩
  obtain ⟨Y₁, Y₂, hY', c1, c2⟩ := H δ hδ hδ' ε hε
  exact ⟨Y₁, Y₂, hY.trans hY', c1, c2⟩

theorem Critical.union {f : ℝ → Z} {Y₁ Y₂ : Set ℝ} (h₁ : Critical f Y₁) (h₂ : Critical f Y₂) :
    Critical f (Y₁ ∪ Y₂) := by
  obtain ⟨C₁, L₁, hC₁, hL₁, H₁⟩ := h₁
  obtain ⟨C₂, L₂, hC₂, hL₂, H₂⟩ := h₂
  refine ⟨max C₁ C₂, L₁ + L₂, le_max_of_le_left hC₁, by positivity, fun η hη => ?_⟩
  obtain ⟨δ₁, a1, b1, G₁⟩ := H₁ η hη
  obtain ⟨δ₂, a2, b2, G₂⟩ := H₂ η hη
  refine ⟨min δ₁ δ₂, lt_min a1 a2, (min_le_left _ _).trans b1, fun δ hδ hδ' ε hε => ?_⟩
  obtain ⟨A₁, B₁, s₁, c₁, d₁⟩ := G₁ δ hδ (hδ'.trans (min_le_left _ _)) (ε / 2) (by positivity)
  obtain ⟨A₂, B₂, s₂, c₂, d₂⟩ := G₂ δ hδ (hδ'.trans (min_le_right _ _)) (ε / 2) (by positivity)
  refine ⟨A₁ ∪ A₂, B₁ ∪ B₂, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · rcases s₁ hx with h | h
      exacts [Or.inl (Or.inl h), Or.inr (Or.inl h)]
    · rcases s₂ hx with h | h
      exacts [Or.inl (Or.inr h), Or.inr (Or.inr h)]
  · exact (c₁.union c₂).mono subset_rfl le_rfl le_rfl (by rw [ENNReal.ofReal_add hL₁ hL₂])
  · refine ((d₁.mono subset_rfl (le_max_left _ _) le_rfl le_rfl).union
      (d₂.mono subset_rfl (le_max_right _ _) le_rfl le_rfl)).mono subset_rfl le_rfl le_rfl ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf; exact le_rfl

theorem Critical.of_dist_le {f : ℝ → Z} {g : ℝ → W} {Y : Set ℝ} {c K : ℝ} (h : Critical f Y)
    (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hg : ∀ a b, dist (g a) (g b) ≤ c * dist (f a) (f b) + K * dist a b) : Critical g Y := by
  obtain ⟨C, L, hC, hL, H⟩ := h
  refine ⟨c * C + K, L, by positivity, hL, fun η hη => ?_⟩
  obtain ⟨δ₀, h0, h1, G⟩ := H (η / (2 * (c + 1))) (by positivity)
  obtain ⟨δ₁, a1, b1⟩ := small_rpow (p := 1 / 4) (by norm_num)
    (show 0 < η / (2 * (K + 1)) by positivity)
  refine ⟨min δ₀ δ₁, lt_min h0 a1, (min_le_left _ _).trans h1, fun δ hδ hδ' ε hε => ?_⟩
  obtain ⟨Y₁, Y₂, hY, c1, c2⟩ := G δ hδ (hδ'.trans (min_le_left _ _)) ε hε
  have e1 : δ ^ (1 / 4 : ℝ) ≤ η / (2 * (K + 1)) := b1 δ hδ.le (hδ'.trans (min_le_right _ _))
  have e2 : δ ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hδ.le
    ((hδ'.trans (min_le_left _ _)).trans h1) (by norm_num)
  refine ⟨Y₁, Y₂, hY, (c1.of_dist_le hc hK hg).mono subset_rfl ?_ le_rfl le_rfl,
    (c2.of_dist_le hc hK hg).mono subset_rfl ?_ le_rfl le_rfl⟩
  · have q1 : c * (η / (2 * (c + 1))) ≤ η / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have q2 : K * δ ^ (1 / 4 : ℝ) ≤ η / 2 := by
      calc K * δ ^ (1 / 4 : ℝ) ≤ K * (η / (2 * (K + 1))) := mul_le_mul_of_nonneg_left e1 hK
        _ ≤ η / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  · nlinarith

theorem Critical.reparam {F : ℝ → Z} {f : ℝ → W} {X : Set ℝ} {lam : ℝ} (h : Critical F X)
    (hlam : 0 < lam) (φ : ℝ → ℝ) (hφ : ∀ a b, dist (φ a) (φ b) = lam * dist a b)
    (hf : ∀ a b, dist (f a) (f b) ≤ dist (F (φ a)) (F (φ b))) : Critical f (φ ⁻¹' X) := by
  obtain ⟨C, L, hC, hL, H⟩ := h
  have hp : 0 < lam ^ (3 / 4 : ℝ) := by positivity
  refine ⟨C * lam ^ (3 / 4 : ℝ), L * lam⁻¹, by positivity, by positivity, fun η hη => ?_⟩
  obtain ⟨δ₀, h0, h1, G⟩ := H (η / lam ^ (3 / 4 : ℝ)) (by positivity)
  refine ⟨min (δ₀ / lam) 1, lt_min (by positivity) one_pos, min_le_right _ _,
    fun δ hδ hδ' ε hε => ?_⟩
  have hd : lam * δ ≤ δ₀ := by
    have := hδ'.trans (min_le_left _ _); rwa [le_div_iff₀ hlam, mul_comm] at this
  obtain ⟨Y₁, Y₂, hY, c1, c2⟩ := G (lam * δ) (by positivity) hd (ε * lam) (by positivity)
  refine ⟨φ ⁻¹' Y₁, φ ⁻¹' Y₂, fun x hx => hY hx, ?_, ?_⟩
  · refine (c1.reparam hlam φ hφ hf).mono subset_rfl (le_of_eq ?_) (le_of_eq ?_) ?_
    · field_simp
    · field_simp
    · rw [← ENNReal.ofReal_mul hL]
  · refine (c2.reparam hlam φ hφ hf).mono subset_rfl le_rfl (le_of_eq ?_) ?_
    · field_simp
    · rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal; field_simp; exact le_rfl

/-- Critical sets have `μH^{4/3}`-null images. -/
theorem Critical.image_zero {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : ℝ → Z} {Y : Set ℝ} (h : Critical f Y) : μH[4 / 3] (f '' Y) = 0 := by
  obtain ⟨C, L, hC, hL, H⟩ := h
  refine hausdorff_zero fun ε₀ hε₀ => ?_
  obtain ⟨e, he, heε⟩ := exists_real_le hε₀
  obtain ⟨η₁, hη₁, Hη⟩ := small_rpow (p := 4 / 3) (by norm_num)
    (show 0 < e / (2 * (L + 1)) by positivity)
  set η := min η₁ (min 1 e) with hηdef
  have hη : 0 < η := lt_min hη₁ (lt_min one_pos he)
  obtain ⟨δ₀, h0, h1, G⟩ := H η hη
  obtain ⟨δ₁, a1, b1⟩ := small_rpow (p := 3 / 4) (by norm_num)
    (show 0 < e / (C + 1) by positivity)
  set δ := min δ₀ (min δ₁ 1)
  have hδ : 0 < δ := lt_min h0 (lt_min a1 one_pos)
  have hδ0 : δ ≤ δ₀ := min_le_left _ _
  have hδp : δ ^ (3 / 4 : ℝ) ≤ e / (C + 1) :=
    b1 δ hδ.le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ1 : δ ^ (3 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one hδ.le ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  obtain ⟨Y₁, Y₂, hY, c1, c2⟩ := G δ hδ hδ0 (e / (2 * (C ^ (4 / 3 : ℝ) + 1))) (by positivity)
  have s1 := c1.smallCover hη.le
  have s2 := c2.smallCover hC
  have r1 : ENNReal.ofReal (η * δ ^ (3 / 4 : ℝ)) ≤ ε₀ := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans heε
    have : η ≤ e := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith [Real.rpow_nonneg hδ.le (3 / 4 : ℝ)]
  have r2 : ENNReal.ofReal (C * δ ^ (3 / 4 : ℝ)) ≤ ε₀ := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans heε
    calc C * δ ^ (3 / 4 : ℝ) ≤ (C + 1) * (e / (C + 1)) := by
          nlinarith [Real.rpow_nonneg hδ.le (3 / 4 : ℝ)]
      _ = e := by field_simp
  have k1 : ENNReal.ofReal (η ^ (4 / 3 : ℝ)) * ENNReal.ofReal L ≤ ENNReal.ofReal (e / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have := Hη η hη.le (min_le_left _ _)
    calc η ^ (4 / 3 : ℝ) * L ≤ e / (2 * (L + 1)) * (L + 1) := by
          nlinarith [Real.rpow_nonneg hη.le (4 / 3 : ℝ)]
      _ = e / 2 := by field_simp
  have k2 : ENNReal.ofReal (C ^ (4 / 3 : ℝ)) *
      ENNReal.ofReal (e / (2 * (C ^ (4 / 3 : ℝ) + 1))) ≤ ENNReal.ofReal (e / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hc : 0 ≤ C ^ (4 / 3 : ℝ) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ((s1.mono subset_rfl r1 k1).union (s2.mono subset_rfl r2 k2)).mono ?_ le_rfl ?_
  · rw [← image_union]; exact image_mono hY
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]; exact heε

/-- Critical sets have `μH^{5/4}`-null scalar graphs. -/
theorem Critical.scalar_zero {f : ℝ → ℝ} {Y : Set ℝ} (h : Critical f Y) :
    μH[5 / 4] ((fun x => (x, f x)) '' Y) = 0 := by
  obtain ⟨C, L, hC, hL, H⟩ := h
  refine hausdorff_zero fun ε₀ hε₀ => ?_
  obtain ⟨e, he, heε⟩ := exists_real_le hε₀
  set η := e / (8 * (L + 1)) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨δ₀, h0, h1, G⟩ := H η hη
  obtain ⟨δ₁, a1, b1⟩ := small_rpow (p := 1 / 4) (by norm_num)
    (show 0 < e / (8 * (L + 1)) by positivity)
  set δ := min δ₀ (min δ₁ e)
  have hδ : 0 < δ := lt_min h0 (lt_min a1 he)
  have hδ0 : δ ≤ δ₀ := min_le_left _ _
  have hδp : δ ^ (1 / 4 : ℝ) ≤ e / (8 * (L + 1)) :=
    b1 δ hδ.le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ1 : δ ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hδ.le (hδ0.trans h1) (by norm_num)
  obtain ⟨Y₁, Y₂, hY, c1, c2⟩ := G δ hδ hδ0 (e / (2 * (2 * C + 3))) (by positivity)
  have s1 := c1.scalarCover hη.le
  have s2 := c2.scalarCover hC
  have r : ENNReal.ofReal δ ≤ ε₀ :=
    (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (min_le_right _ _))).trans heε
  have k1 : ENNReal.ofReal (2 * η + 2 * δ ^ (1 / 4 : ℝ)) * ENNReal.ofReal L ≤
      ENNReal.ofReal (e / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc (2 * η + 2 * δ ^ (1 / 4 : ℝ)) * L ≤ (4 * (e / (8 * (L + 1)))) * (L + 1) := by
          have : 0 ≤ δ ^ (1 / 4 : ℝ) := by positivity
          nlinarith
      _ = e / 2 := by field_simp; ring
  have k2 : ENNReal.ofReal (2 * C + 2 * δ ^ (1 / 4 : ℝ)) *
      ENNReal.ofReal (e / (2 * (2 * C + 3))) ≤ ENNReal.ofReal (e / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc (2 * C + 2 * δ ^ (1 / 4 : ℝ)) * (e / (2 * (2 * C + 3)))
        ≤ (2 * C + 3) * (e / (2 * (2 * C + 3))) := by
          gcongr; linarith
      _ = e / 2 := by field_simp
  refine ((s1.mono subset_rfl r k1).union (s2.mono subset_rfl r k2)).mono ?_ le_rfl ?_
  · rw [← image_union]; exact image_mono hY
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]; exact heε

end Crit

end RiemannCurve
