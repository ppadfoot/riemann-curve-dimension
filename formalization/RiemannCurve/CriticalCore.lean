import RiemannCurve.CylinderBounds
import RiemannCurve.CriticalCover
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The critical set `[0,1]` for `F₃` (§8)

Every point of `[0,1]` lies in cylinders on which `F₃` is `3/4`-Hölder with a fixed
constant; almost every point lies, infinitely often, in sub-cylinders `b_u([0,s])` of words
ending at index `4`, where the cusp estimate (8.1) improves the constant to `O(s^{3/4})`.
Lebesgue density, the Vitali covering theorem and a null-set covering give
`Critical F3r (Icc 0 1)`. -/
noncomputable section
namespace RiemannCurve
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

/-! ### Concatenation of words -/

theorem bword_append : ∀ (u v : List ℕ) (t : ℝ), bword (u ++ v) t = bword u (bword v t)
  | [], _, _ => rfl
  | a :: u, v, t => by simp only [List.cons_append, bword, bword_append u v t]

theorem idxW_append : ∀ (u v : List ℕ) (i : Ix), idxW (u ++ v) i = idxW v (idxW u i)
  | [], _, _ => rfl
  | a :: u, v, i => by simp only [List.cons_append, idxW, idxW_append u v]

theorem mats_append (a : ℕ) : ∀ u : List ℕ,
    mA (u ++ [a]) = mR u ∧ mB (u ++ [a]) = mQ u ∧ mR (u ++ [a]) = mA u + a * mR u ∧
      mQ (u ++ [a]) = mB u + a * mQ u
  | [] => by simp [mA, mB, mR, mQ]
  | b :: u => by
    obtain ⟨h1, h2, h3, h4⟩ := mats_append a u
    simp only [List.cons_append, mA, mB, mR, mQ, h1, h2, h3, h4]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl | ring

theorem digits_append {u v : List ℕ} (hu : Digits u) (hv : Digits v) : Digits (u ++ v) :=
  fun a ha => (List.mem_append.1 ha).elim (hu a) (hv a)

/-- A short extension leading from index `i` to index `4`. -/
def ext : Ix → List ℕ
  | .three => [1]
  | .two => [2]
  | .four => [1, 2]

theorem idxW_ext (i : Ix) : idxW (ext i) i = .four := by cases i <;> rfl

theorem digits_ext (i : Ix) : Digits (ext i) := by
  cases i <;> intro a ha <;> simp [ext] at ha <;> omega

theorem mQ_ext {u : List ℕ} (hd : Digits u) (i : Ix) : (mQ (u ++ ext i) : ℝ) ≤ 5 * mQ u := by
  have hb : (mB u : ℝ) ≤ mQ u := by exact_mod_cast mB_le_mQ' hd
  have hq : (0 : ℝ) ≤ mQ u := by positivity
  cases i
  · simp only [ext, (mats_append 2 u).2.2.2]; push_cast; linarith
  · simp only [ext, (mats_append 1 u).2.2.2]; push_cast; linarith
  · rw [show ext .four = [1] ++ [2] from rfl, ← List.append_assoc,
      (mats_append 2 _).2.2.2, (mats_append 1 u).2.1, (mats_append 1 u).2.2.2]
    push_cast; linarith

/-! ### Oscillation on pieces -/

theorem Mw_nonneg : 0 ≤ Mw :=
  (norm_nonneg _).trans (norm_wPrim_le .two (y := 0) ⟨le_rfl, zero_le_one⟩ one_mem_wdisc (by simp))

/-- The cusp constant of (8.1). -/
def Cc : ℝ := Classical.choose cusp

theorem Cc_spec : 0 ≤ Cc ∧ ∀ {y : ℝ}, Par y → ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
    ‖wPrim .four y (t : ℂ)‖ ≤ Cc * t ^ (3 / 2 : ℝ) := Classical.choose_spec cusp

/-- The Hölder constant on cylinders. -/
def C0 : ℝ := 4 * Mw

theorem two_rpow_le : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
  calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2

theorem norm_sub_le3 (a b c : ℂ) : ‖a - b‖ ≤ ‖a - c‖ + ‖b - c‖ := by
  rw [norm_sub_rev b c]; exact norm_sub_le_norm_sub_add_norm_sub a c b

theorem cyl_piece {u : List ℕ} (hd : Digits u) {a b : ℝ} (ha : a ∈ Cyl u) (hb : b ∈ Cyl u) :
    dist a b ≤ clen u 1 ∧ dist (F3r a) (F3r b) ≤ C0 * clen u 1 ^ (3 / 4 : ℝ) := by
  refine ⟨by rw [Real.dist_eq]; exact dist_le_clen hd zero_le_one ha hb, ?_⟩
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  have h1 := osc_cyl hd hs
  have h2 := osc_cyl hd ht
  have hq := q_pow_le hd one_pos le_rfl
  have hl := clen_pos hd one_pos
  have h3 : (2 * clen u 1 / 1) ^ (3 / 4 : ℝ) ≤ 2 * clen u 1 ^ (3 / 4 : ℝ) := by
    rw [div_one, Real.mul_rpow (by norm_num) hl.le]
    exact mul_le_mul_of_nonneg_right two_rpow_le (by positivity)
  have hM := Mw_nonneg
  rw [dist_eq_norm]
  calc ‖F3r (bword u s) - F3r (bword u t)‖
      ≤ ‖F3r (bword u s) - F3r (bword u 0)‖ + ‖F3r (bword u t) - F3r (bword u 0)‖ :=
        norm_sub_le3 _ _ _
    _ ≤ 2 * (Mw * (mQ u : ℝ) ^ (-(3 / 2 : ℝ))) := by linarith
    _ ≤ 2 * (Mw * (2 * clen u 1 ^ (3 / 4 : ℝ))) := by gcongr; exact hq.trans h3
    _ = _ := by unfold C0; ring

/-- The sub-cylinder `b_u([0,s])`. -/
def Jset (u : List ℕ) (s : ℝ) : Set ℝ := bword u '' Icc 0 s

theorem good_piece {u : List ℕ} (hd : Digits u) (hu : idxW u .three = .four) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) {a b : ℝ} (ha : a ∈ Jset u s) (hb : b ∈ Jset u s) :
    dist a b ≤ clen u s ∧
      dist (F3r a) (F3r b) ≤ 4 * Cc * s ^ (3 / 4 : ℝ) * clen u s ^ (3 / 4 : ℝ) := by
  refine ⟨by rw [Real.dist_eq]; exact dist_le_clen hd hs.le ha hb, ?_⟩
  obtain ⟨hC0, hC⟩ := Cc_spec
  obtain ⟨t₁, ht₁, rfl⟩ := ha
  obtain ⟨t₂, ht₂, rfl⟩ := hb
  have hl := clen_pos hd hs
  have hq := q_pow_le hd hs hs1
  have key : ∀ t ∈ Icc (0 : ℝ) s, ‖F3r (bword u t) - F3r (bword u 0)‖ ≤
      2 * Cc * s ^ (3 / 4 : ℝ) * clen u s ^ (3 / 4 : ℝ) := by
    intro t ht
    have h1 := osc_good hC hd hu ⟨ht.1, ht.2.trans hs1⟩
    have h2 : t ^ (3 / 2 : ℝ) ≤ s ^ (3 / 2 : ℝ) := Real.rpow_le_rpow ht.1 ht.2 (by norm_num)
    have h3 : (2 * clen u s / s) ^ (3 / 4 : ℝ) * s ^ (3 / 2 : ℝ) =
        2 ^ (3 / 4 : ℝ) * s ^ (3 / 4 : ℝ) * clen u s ^ (3 / 4 : ℝ) := by
      rw [Real.div_rpow (by positivity) hs.le, Real.mul_rpow (by norm_num) hl.le,
        show (3 / 2 : ℝ) = 3 / 4 + 3 / 4 by norm_num, Real.rpow_add hs]
      field_simp
    calc ‖F3r (bword u t) - F3r (bword u 0)‖
        ≤ Cc * (mQ u : ℝ) ^ (-(3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ) := h1
      _ ≤ Cc * (2 * clen u s / s) ^ (3 / 4 : ℝ) * s ^ (3 / 2 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq hC0) h2 (Real.rpow_nonneg ht.1 _)
            (mul_nonneg hC0 (by positivity))
      _ = Cc * (2 ^ (3 / 4 : ℝ) * s ^ (3 / 4 : ℝ) * clen u s ^ (3 / 4 : ℝ)) := by
          rw [mul_assoc, h3]
      _ ≤ Cc * (2 * s ^ (3 / 4 : ℝ) * clen u s ^ (3 / 4 : ℝ)) := by
          gcongr; exact two_rpow_le
      _ = _ := by ring
  rw [dist_eq_norm]
  calc ‖F3r (bword u t₁) - F3r (bword u t₂)‖
      ≤ ‖F3r (bword u t₁) - F3r (bword u 0)‖ + ‖F3r (bword u t₂) - F3r (bword u 0)‖ :=
        norm_sub_le3 _ _ _
    _ ≤ _ := by linarith [key t₁ ht₁, key t₂ ht₂]

theorem clen_le_inv {u : List ℕ} (hd : Digits u) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    clen u s ≤ 2 / (u.length + 1 : ℝ) := by
  have hq : (u.length + 1 : ℝ) ≤ mQ u + mR u := by exact_mod_cast (mQ_ge_length hd).2
  have hq1 : (1 : ℝ) ≤ mQ u := by exact_mod_cast mQ_pos hd
  have hr : (mR u : ℝ) ≤ mQ u := by
    rcases u with _ | ⟨a, u⟩
    · simp [mR, mQ]
    · exact_mod_cast (show mR (a :: u) ≤ mQ (a :: u) by
        simp only [mR, mQ]; nlinarith [digits_head hd, mQ_pos (digits_tail hd)])
  calc clen u s ≤ s / (mQ u : ℝ) ^ 2 := clen_le hd hs
    _ ≤ 1 / (mQ u : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    _ ≤ 1 / ((u.length + 1 : ℝ) / 2) := by
        apply one_div_le_one_div_of_le (by positivity); linarith
    _ = 2 / (u.length + 1 : ℝ) := by field_simp

/-! ### Null sets -/

theorem countable_rat : ({x : ℝ | ¬ Irrational x}).Countable :=
  (countable_range ((↑) : ℚ → ℝ)).mono fun _ hx => not_not.1 hx

theorem volume_rat : volume {x : ℝ | ¬ Irrational x} = 0 := countable_rat.measure_zero _

theorem rat_cover {Z : Type*} [PseudoMetricSpace Z] (f : ℝ → Z) {η δ e : ℝ} (hη : 0 ≤ η)
    (hδ : 0 < δ) (he : 0 < e) : GoodCover f {x | ¬ Irrational x} η δ (ENNReal.ofReal e) := by
  set m := min δ e
  have hm : 0 < m := lt_min hδ he
  refine ⟨ℚ, inferInstance, fun q => {(q : ℝ)}, fun q => m / 2 / 2 ^ (Encodable.encode q),
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨q, rfl⟩ : x ∈ range ((↑) : ℚ → ℝ) := not_not.1 hx
    exact mem_iUnion.2 ⟨q, rfl⟩
  · intro q
    refine ⟨by positivity, ?_⟩
    calc m / 2 / 2 ^ Encodable.encode q ≤ m / 2 / 1 :=
          div_le_div_of_nonneg_left (by positivity) one_pos (one_le_pow₀ (by norm_num))
      _ ≤ δ := by linarith [min_le_left δ e]
  · intro q a ha b hb
    rw [mem_singleton_iff] at ha hb
    subst ha; subst hb
    simp only [dist_self]
    exact ⟨by positivity, by positivity⟩
  · calc ∑' q : ℚ, ENNReal.ofReal (m / 2 / 2 ^ Encodable.encode q)
        ≤ ∑' n : ℕ, ENNReal.ofReal (m / 2 / 2 ^ n) :=
          ENNReal.tsum_comp_le_tsum_of_injective Encodable.encode_injective
            (fun n => ENNReal.ofReal (m / 2 / 2 ^ n))
      _ = ENNReal.ofReal m := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
            (summable_geometric_two' m), tsum_geometric_two']
      _ ≤ _ := ENNReal.ofReal_le_ofReal (min_le_right _ _)

theorem volume_jset {u : List ℕ} (hd : Digits u) {s : ℝ} (hs : 0 ≤ s) :
    volume (Jset u s) = ENNReal.ofReal (clen u s) := by
  rw [Jset, image_bword hd hs, Real.volume_interval, length_image hd hs]; rfl

theorem measurableSet_jset {u : List ℕ} (hd : Digits u) {s : ℝ} (hs : 0 ≤ s) :
    MeasurableSet (Jset u s) := by
  rw [Jset, image_bword hd hs]; exact measurableSet_uIcc

theorem jset_subset {u : List ℕ} (hd : Digits u) {s : ℝ} (hs1 : s ≤ 1) :
    Jset u s ⊆ Icc 0 1 := by
  rintro _ ⟨t, ht, rfl⟩; exact bword_mem hd ⟨ht.1, ht.2.trans hs1⟩

theorem prefix_of_mem {u v : List ℕ} (hu : Digits u) (hv : Digits v) {y : ℝ}
    (hy : Irrational y) (hyu : y ∈ Cyl u) (hyv : y ∈ Cyl v) (h : u.length ≤ v.length) :
    u = v.take u.length := by
  obtain ⟨t, ht, rfl⟩ := hyu
  obtain ⟨t', ht', e⟩ := hyv
  have h1 := (wordOf_of_mem u hu hy ht rfl).1
  have h2 := (wordOf_of_mem v hv hy ht' e).1
  calc u = wordOf u.length (bword u t) := h1.symm
    _ = (wordOf v.length (bword u t)).take u.length := wordOf_take _ _ _ h
    _ = v.take u.length := by rw [h2]

theorem irr_cover {Z : Set ℝ} (hZ : Z ⊆ Icc 0 1) (h0 : volume Z = 0) {δ e : ℝ} (hδ : 0 < δ)
    (he : 0 < e) : GoodCover F3r (Z ∩ {x | Irrational x}) C0 δ (ENNReal.ofReal e) := by
  classical
  obtain ⟨U, hZU, hU, hUv⟩ := Z.exists_isOpen_lt_of_lt (ENNReal.ofReal e)
    (by rw [h0]; exact ENNReal.ofReal_pos.2 he)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 / δ)
  set Z' := Z ∩ {x | Irrational x}
  have hirr : ∀ x ∈ Z', Irr x := fun x hx => irr_of_mem (hZ hx.1) hx.2
  have hex : ∀ x ∈ Z', ∃ n, n₀ ≤ n ∧ Cyl (wordOf n x) ⊆ U := by
    intro x hx
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU x (hZU hx.1)
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / ρ)
    refine ⟨max n₀ k, le_max_left _ _, fun y hy => hball ?_⟩
    have hd := digits_wordOf (max n₀ k) (hirr x hx)
    have h1 := dist_le_clen hd zero_le_one hy (mem_cyl_wordOf _ (hirr x hx))
    have h2 := clen_le_inv hd zero_le_one le_rfl
    rw [length_wordOf] at h2
    rw [mem_ball, Real.dist_eq]
    have h3 : 2 / (((max n₀ k : ℕ) : ℝ) + 1) < ρ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hρ] at hk
      have : (k : ℝ) ≤ (max n₀ k : ℕ) := by exact_mod_cast le_max_right _ _
      nlinarith
    linarith
  set W : Set (List ℕ) := {u | ∃ x, ∃ hx : x ∈ Z', u = wordOf (Nat.find (hex x hx)) x}
  have hW : ∀ u ∈ W, Digits u ∧ n₀ ≤ u.length ∧ Cyl u ⊆ U ∧
      ∃ x, ∃ hx : x ∈ Z', u = wordOf (Nat.find (hex x hx)) x := by
    rintro u ⟨x, hx, rfl⟩
    have := Nat.find_spec (hex x hx)
    exact ⟨digits_wordOf _ (hirr x hx), by rw [length_wordOf]; exact this.1, this.2, x, hx, rfl⟩
  have hdisj : Pairwise (Function.onFun (AEDisjoint volume) fun u : W => Cyl u.1) := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
    refine measure_mono_null (show _ ⊆ {x : ℝ | ¬ Irrational x} from fun y hy hyi => ?_) volume_rat
    obtain ⟨hdu, hnu, hUu, x, hx, rfl⟩ := hW u hu
    obtain ⟨hdv, hnv, hUv', x', hx', rfl⟩ := hW v hv
    apply huv
    -- symmetric argument
    have key : ∀ {a b : ℝ} (ha : a ∈ Z') (hb : b ∈ Z'),
        y ∈ Cyl (wordOf (Nat.find (hex a ha)) a) → y ∈ Cyl (wordOf (Nat.find (hex b hb)) b) →
        Nat.find (hex a ha) ≤ Nat.find (hex b hb) →
        wordOf (Nat.find (hex a ha)) a = wordOf (Nat.find (hex b hb)) b := by
      intro a b ha hb hya hyb hab
      have da := digits_wordOf (Nat.find (hex a ha)) (hirr a ha)
      have db := digits_wordOf (Nat.find (hex b hb)) (hirr b hb)
      have hp := prefix_of_mem da db hyi hya hyb (by rw [length_wordOf, length_wordOf]; exact hab)
      rw [length_wordOf, ← wordOf_take _ _ _ hab] at hp
      have hmin : Nat.find (hex b hb) ≤ Nat.find (hex a ha) := by
        refine Nat.find_min' (hex b hb) ⟨(Nat.find_spec (hex a ha)).1, ?_⟩
        rw [← hp]; exact (Nat.find_spec (hex a ha)).2
      have heq : Nat.find (hex a ha) = Nat.find (hex b hb) := le_antisymm hab hmin
      rw [hp, heq]
    rcases le_total (Nat.find (hex x hx)) (Nat.find (hex x' hx')) with h | h
    · exact Subtype.ext (key hx hx' hy.1 hy.2 h)
    · exact Subtype.ext (key hx' hx hy.2 hy.1 h).symm
  refine ⟨W, (Set.to_countable W).to_subtype, fun u => Cyl u.1, fun u => clen u.1 1,
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact mem_iUnion.2 ⟨⟨_, x, hx, rfl⟩, mem_cyl_wordOf _ (hirr x hx)⟩
  · rintro ⟨u, hu⟩
    obtain ⟨hd, hn, -, -⟩ := hW u hu
    refine ⟨clen_pos hd one_pos, (clen_le_inv hd zero_le_one le_rfl).trans ?_⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hn₀
    have : (n₀ : ℝ) ≤ u.length := by exact_mod_cast hn
    nlinarith
  · rintro ⟨u, hu⟩ a ha b hb
    exact cyl_piece (hW u hu).1 ha hb
  · calc ∑' u : W, ENNReal.ofReal (clen u.1 1) = ∑' u : W, volume (Cyl u.1) := by
          congr 1; funext u; exact (volume_jset (hW u.1 u.2).1 zero_le_one).symm
      _ = volume (⋃ u : W, Cyl u.1) := by
          have : Countable W := (Set.to_countable W).to_subtype
          exact (measure_iUnion₀ hdisj fun u =>
            (measurableSet_jset (hW u.1 u.2).1 zero_le_one).nullMeasurableSet).symm
      _ ≤ volume U := measure_mono (iUnion_subset fun u => (hW u.1 u.2).2.2.1)
      _ ≤ _ := hUv.le

/-- Null subsets of `[0,1]` have good covers with the cylinder constant and small length. -/
theorem null_cover {Z : Set ℝ} (hZ : Z ⊆ Icc 0 1) (h0 : volume Z = 0) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) : GoodCover F3r Z C0 δ (ENNReal.ofReal ε) := by
  have hC : 0 ≤ C0 := by unfold C0; linarith [Mw_nonneg]
  refine ((irr_cover hZ h0 hδ (half_pos hε)).union
    (rat_cover F3r hC hδ (half_pos hε))).mono ?_ le_rfl le_rfl ?_
  · intro x hx
    by_cases h : Irrational x
    exacts [Or.inl ⟨hx, h⟩, Or.inr h]
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-! ### Almost every point is good infinitely often (Lebesgue density) -/

/-- `x` lies in sub-cylinders `b_u([0,s])` of index-`4` words of arbitrarily large depth. -/
def GoodPt (s x : ℝ) : Prop :=
  Irr x ∧ ∀ m, ∃ n ≥ m, idxW (wordOf n x) .three = .four ∧ gauss^[n] x ≤ s

theorem uIcc_eq_closedBall (a b : ℝ) :
    uIcc a b = closedBall ((a + b) / 2) (|b - a| / 2) := by
  rw [uIcc, Real.Icc_eq_closedBall, min_add_max, max_sub_min_eq_abs]

theorem cyl_ball {u : List ℕ} (hd : Digits u) :
    Cyl u = closedBall ((bword u 0 + bword u 1) / 2) (clen u 1 / 2) := by
  rw [cyl_eq hd, uIcc_eq_closedBall, length_image hd zero_le_one]; rfl

theorem bad_null {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (m : ℕ) :
    volume {x | Irr x ∧ ∀ n ≥ m, ¬(idxW (wordOf n x) .three = .four ∧ gauss^[n] x ≤ s)} = 0 := by
  set S := {x | Irr x ∧ ∀ n ≥ m, ¬(idxW (wordOf n x) .three = .four ∧ gauss^[n] x ≤ s)}
  by_contra hS
  have hae := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
    (μ := (volume : Measure ℝ)) S 1
  have hfreq : ∃ᵐ x ∂(volume.restrict S), x ∈ S := by
    rw [frequently_ae_iff, ofPred_mem_eq, Measure.restrict_apply_self]; exact hS
  obtain ⟨x, hx, hxS⟩ := (hae.and_frequently hfreq).exists
  have hxI : Irr x := hxS.1
  let w : ℕ → ℝ := fun n => (bword (wordOf n x) 0 + bword (wordOf n x) 1) / 2
  let δ : ℕ → ℝ := fun n => clen (wordOf n x) 1 / 2
  have hball : ∀ n, closedBall (w n) (δ n) = Cyl (wordOf n x) := fun n =>
    (cyl_ball (digits_wordOf n hxI)).symm
  have hδpos : ∀ n, 0 < δ n := fun n => half_pos (clen_pos (digits_wordOf n hxI) one_pos)
  have hδle : ∀ n, δ n ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have := clen_le_inv (digits_wordOf n hxI) zero_le_one le_rfl
    rw [length_wordOf] at this
    simp only [δ]
    calc clen (wordOf n x) 1 / 2 ≤ 2 / ((n : ℝ) + 1) / 2 := by gcongr
      _ = _ := by ring
  have hlim : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hδpos n⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hδpos n).le) hδle
  have hmem : ∀ᶠ n in atTop, x ∈ closedBall (w n) (1 * δ n) :=
    Eventually.of_forall fun n => by rw [one_mul, hball]; exact mem_cyl_wordOf n hxI
  have hT := hx w δ hlim hmem
  -- upper bound on the relative density
  set c := s / 50 with hc
  have hbound : ∀ n ≥ m, volume (S ∩ closedBall (w n) (δ n)) / volume (closedBall (w n) (δ n))
      ≤ ENNReal.ofReal (1 - c) := by
    intro n hn
    rw [hball]
    set u := wordOf n x
    have hd : Digits u := digits_wordOf n hxI
    set i := idxW u .three
    set v := u ++ ext i
    have hdv : Digits v := digits_append hd (digits_ext i)
    set D := Jset v s \ {y : ℝ | ¬ Irrational y}
    have hDm : MeasurableSet D :=
      (measurableSet_jset hdv hs.le).diff countable_rat.measurableSet
    have hDB : D ⊆ Cyl u := by
      rintro _ ⟨⟨t, ht, rfl⟩, -⟩
      refine ⟨bword (ext i) t, bword_mem (digits_ext i) ⟨ht.1, ht.2.trans hs1⟩, ?_⟩
      exact (bword_append u (ext i) t).symm
    have hSD : S ∩ Cyl u ⊆ Cyl u \ D := by
      rintro y ⟨hyS, hyB⟩
      refine ⟨hyB, ?_⟩
      rintro ⟨⟨t, ht, rfl⟩, hirr⟩
      have hirr' : Irrational (bword v t) := not_not.1 hirr
      obtain ⟨h1, h2⟩ := wordOf_of_mem v hdv hirr' ⟨ht.1, ht.2.trans hs1⟩ rfl
      refine hyS.2 v.length ?_ ⟨?_, ?_⟩
      · have : u.length = n := length_wordOf n x
        simp only [v, List.length_append]; omega
      · rw [h1, idxW_append, idxW_ext]
      · rw [h2]; exact ht.2
    have hvB : volume (Cyl u) = ENNReal.ofReal (clen u 1) := volume_jset hd zero_le_one
    have hvD : volume D = ENNReal.ofReal (clen v s) := by
      rw [measure_sdiff_null volume_rat]; exact volume_jset hdv hs.le
    have hlB := clen_pos hd one_pos
    have hlD := clen_pos hdv hs
    have hcmp : c * clen u 1 ≤ clen v s := by
      have hq1 : (1 : ℝ) ≤ mQ u := by exact_mod_cast mQ_pos hd
      have e1 := clen_ge hdv hs.le hs1
      have e2 := mQ_ext hd i
      have e3 := clen_le hd zero_le_one
      have hqv : (0 : ℝ) < mQ v := by exact_mod_cast mQ_pos hdv
      calc c * clen u 1 ≤ s / 50 * (1 / (mQ u : ℝ) ^ 2) := by
            rw [hc]; gcongr
        _ ≤ s / (2 * (mQ v : ℝ) ^ 2) := by
            rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
            have : (mQ v : ℝ) ^ 2 ≤ 25 * (mQ u : ℝ) ^ 2 := by nlinarith
            nlinarith
        _ ≤ _ := e1
    have hcl : clen v s ≤ clen u 1 := by
      have : D ⊆ Cyl u := hDB
      have h := measure_mono (μ := volume) this
      rw [hvD, hvB] at h
      exact (ENNReal.ofReal_le_ofReal_iff hlB.le).1 h
    calc volume (S ∩ Cyl u) / volume (Cyl u) ≤ volume (Cyl u \ D) / volume (Cyl u) := by
          gcongr
      _ = ENNReal.ofReal ((clen u 1 - clen v s) / clen u 1) := by
          rw [measure_sdiff hDB hDm.nullMeasurableSet (by rw [hvD]; exact ENNReal.ofReal_ne_top),
            hvB, hvD, ← ENNReal.ofReal_sub _ hlD.le, ENNReal.ofReal_div_of_pos hlB]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ hlB]; nlinarith
  have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 - c) :=
    le_of_tendsto hT (eventually_atTop.2 ⟨m, hbound⟩)
  have : ENNReal.ofReal (1 - c) < 1 := by
    rw [ENNReal.ofReal_lt_one]; rw [hc]; linarith
  exact absurd hle (not_le.2 this)

theorem ae_goodPt {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    volume {x ∈ Icc (0 : ℝ) 1 | ¬ GoodPt s x} = 0 := by
  refine measure_mono_null (t := {x : ℝ | ¬ Irrational x} ∪ ⋃ m : ℕ,
    {x | Irr x ∧ ∀ n ≥ m, ¬(idxW (wordOf n x) .three = .four ∧ gauss^[n] x ≤ s)}) ?_
    (measure_union_null volume_rat (measure_iUnion_null fun m => bad_null hs hs1 m))
  rintro x ⟨hx, hg⟩
  by_cases hirr : Irrational x
  · right
    have hI := irr_of_mem hx hirr
    have : ¬ ∀ m, ∃ n ≥ m, idxW (wordOf n x) .three = .four ∧ gauss^[n] x ≤ s :=
      fun h => hg ⟨hI, h⟩
    push Not at this
    obtain ⟨m, hm⟩ := this
    exact mem_iUnion.2 ⟨m, hI, fun n hn h => (hm n hn h.1).not_ge h.2⟩
  · exact Or.inl hirr

/-! ### The Vitali covering -/

theorem vitali_cover {s δ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hδ : 0 < δ) :
    ∃ Y₁ : Set ℝ, volume (Icc 0 1 \ Y₁) = 0 ∧
      GoodCover F3r Y₁ (4 * Cc * s ^ (3 / 4 : ℝ)) δ (ENNReal.ofReal 1) := by
  set G := {x ∈ Icc (0 : ℝ) 1 | GoodPt s x}
  set t : Set (ℝ × List ℕ) :=
    {a | Digits a.2 ∧ idxW a.2 .three = .four ∧ a.1 ∈ Jset a.2 s ∧ clen a.2 s ≤ δ}
  have hB : ∀ a ∈ t, Jset a.2 s ⊆ closedBall a.1 (clen a.2 s) := by
    intro a ha y hy
    rw [mem_closedBall, Real.dist_eq]; exact dist_le_clen ha.1 hs.le hy ha.2.2.1
  have hμB : ∀ a ∈ t, volume (closedBall a.1 (3 * clen a.2 s)) ≤
      ((6 : ℝ≥0) : ℝ≥0∞) * volume (Jset a.2 s) := by
    intro a ha
    rw [Real.volume_closedBall, volume_jset ha.1 hs.le, show 2 * (3 * clen a.2 s) =
      6 * clen a.2 s by ring, ENNReal.ofReal_mul (by norm_num)]
    simp
  have hint : ∀ a ∈ t, (interior (Jset a.2 s)).Nonempty := by
    intro a ha
    have hne : bword a.2 0 ≠ bword a.2 s := by
      intro h
      have := length_image ha.1 hs.le
      rw [h, sub_self, abs_zero] at this
      exact (clen_pos ha.1 hs).ne' this.symm
    rw [Jset, image_bword ha.1 hs.le, uIcc, interior_Icc]
    exact nonempty_Ioo.2 (min_lt_max.2 hne)
  have hcl : ∀ a ∈ t, IsClosed (Jset a.2 s) := by
    intro a ha; rw [Jset, image_bword ha.1 hs.le, uIcc]; exact isClosed_Icc
  have hf : ∀ x ∈ G, ∀ ε > (0 : ℝ), ∃ a ∈ t, clen a.2 s ≤ ε ∧ a.1 = x := by
    rintro x ⟨hx, hI, hg⟩ ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / min ε δ)
    obtain ⟨n, hn, hidx, hgs⟩ := hg m
    have hd := digits_wordOf n hI
    have hlen : clen (wordOf n x) s ≤ min ε δ := by
      have h1 := clen_le_inv hd hs.le hs1
      rw [length_wordOf] at h1
      refine h1.trans ?_
      have hmin : 0 < min ε δ := lt_min hε hδ
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hmin] at hm
      have : (m : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    refine ⟨(x, wordOf n x), ⟨hd, hidx, ?_, hlen.trans (min_le_right _ _)⟩,
      hlen.trans (min_le_left _ _), rfl⟩
    exact ⟨gauss^[n] x, ⟨(iterate_irr n hI).1.1.le, hgs⟩, bword_wordOf n hI⟩
  obtain ⟨u, hut, huc, hud, hnull⟩ := Vitali.exists_disjoint_covering_ae volume G t 6
    (fun a => clen a.2 s) (fun a => a.1) (fun a => Jset a.2 s) hB hμB hint hcl hf
  refine ⟨⋃ a ∈ u, Jset a.2 s, ?_, ?_⟩
  · refine measure_mono_null ?_ (measure_union_null (ae_goodPt hs hs1) hnull)
    rintro x ⟨hx, hxY⟩
    by_cases hg : GoodPt s x
    exacts [Or.inr ⟨⟨hx, hg⟩, hxY⟩, Or.inl ⟨hx, hg⟩]
  · have : Countable u := huc.to_subtype
    refine ⟨u, this, fun a => Jset a.1.2 s, fun a => clen a.1.2 s, ?_, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 hy
      exact mem_iUnion.2 ⟨⟨a, ha⟩, hya⟩
    · rintro ⟨a, ha⟩
      exact ⟨clen_pos (hut ha).1 hs, (hut ha).2.2.2⟩
    · rintro ⟨a, ha⟩ y hy z hz
      exact good_piece (hut ha).1 (hut ha).2.1 hs hs1 hy hz
    · calc ∑' a : u, ENNReal.ofReal (clen a.1.2 s) = ∑' a : u, volume (Jset a.1.2 s) := by
            congr 1; funext a; exact (volume_jset (hut a.2).1 hs.le).symm
        _ = volume (⋃ a ∈ u, Jset a.2 s) :=
            (measure_biUnion huc hud fun a ha => measurableSet_jset (hut ha).1 hs.le).symm
        _ ≤ volume (Icc (0 : ℝ) 1) :=
            measure_mono (iUnion₂_subset fun a ha => jset_subset (hut ha).1 hs1)
        _ = ENNReal.ofReal 1 := by rw [Real.volume_Icc, sub_zero]

/-! ### Conclusion -/

theorem C0_nonneg : 0 ≤ C0 := by unfold C0; linarith [Mw_nonneg]

/-- `[0,1]` is critical for `F₃`. -/
theorem critical_F3 : Critical F3r (Icc 0 1) := by
  refine ⟨C0, 1, C0_nonneg, zero_le_one, fun η hη => ?_⟩
  have hCc := Cc_spec.1
  obtain ⟨s₁, hs₁, Hs⟩ := small_rpow (p := 3 / 4) (by norm_num)
    (show 0 < η / (4 * Cc + 1) by positivity)
  set s := min s₁ 1
  have hs : 0 < s := lt_min hs₁ one_pos
  refine ⟨1, one_pos, le_rfl, fun δ hδ _ ε hε => ?_⟩
  obtain ⟨Y₁, hY₁, c1⟩ := vitali_cover hs (min_le_right _ _) hδ
  refine ⟨Y₁, Icc 0 1 \ Y₁, fun x hx => ?_, c1.mono subset_rfl ?_ le_rfl le_rfl,
    null_cover sdiff_subset hY₁ hδ hε⟩
  · by_cases h : x ∈ Y₁
    exacts [Or.inl h, Or.inr ⟨hx, h⟩]
  · have h1 := Hs s hs.le (min_le_left _ _)
    have h2 : 0 ≤ s ^ (3 / 4 : ℝ) := Real.rpow_nonneg hs.le _
    calc 4 * Cc * s ^ (3 / 4 : ℝ) ≤ (4 * Cc + 1) * (η / (4 * Cc + 1)) := by nlinarith
      _ = η := by field_simp

end RiemannCurve
