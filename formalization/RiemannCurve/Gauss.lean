import RiemannCurve.Cylinder
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.IntermediateValue

/-! # Continued-fraction digits and cylinders

For irrational `x ∈ (0,1)` the Gauss map `x ↦ 1/x - ⌊1/x⌋` produces digits, and
`x = b_u(G^n x)` for the word `u` of the first `n` digits. Conversely, an irrational point of
`b_u([0,1])` has `u` as its first digits. -/
noncomputable section
namespace RiemannCurve
open Set

/-- Irrational points of `(0,1)`. -/
def Irr (x : ℝ) : Prop := x ∈ Ioo (0 : ℝ) 1 ∧ Irrational x

def gdig (x : ℝ) : ℕ := ⌊1 / x⌋₊

def gauss (x : ℝ) : ℝ := 1 / x - gdig x

/-- The first `n` digits of `x`. -/
def wordOf : ℕ → ℝ → List ℕ
  | 0, _ => []
  | n + 1, x => gdig x :: wordOf n (gauss x)

theorem length_wordOf : ∀ n x, (wordOf n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [wordOf, length_wordOf n]

theorem one_div_irr {x : ℝ} (hx : Irr x) : Irrational (1 / x) := by
  rw [one_div]; exact hx.2.inv

theorem gauss_mem {x : ℝ} (hx : Irr x) : gauss x ∈ Ico (0 : ℝ) 1 := by
  have h := Nat.floor_le (show 0 ≤ 1 / x by have := hx.1.1; positivity)
  have h2 := Nat.lt_floor_add_one (1 / x)
  unfold gauss gdig; constructor <;> linarith

theorem gauss_irr {x : ℝ} (hx : Irr x) : Irr (gauss x) := by
  have hirr : Irrational (gauss x) := by
    unfold gauss; exact (one_div_irr hx).sub_natCast _
  refine ⟨⟨?_, (gauss_mem hx).2⟩, hirr⟩
  rcases (gauss_mem hx).1.eq_or_lt with h | h
  · exact absurd (h ▸ Rat.cast_zero (α := ℝ)) (by
      intro h'; exact hirr ⟨0, by rw [← h]; simp⟩)
  · exact h

theorem gdig_pos {x : ℝ} (hx : Irr x) : 1 ≤ gdig x := by
  unfold gdig
  apply Nat.le_floor
  rw [Nat.cast_one, le_div_iff₀ hx.1.1]; linarith [hx.1.2]

theorem digits_wordOf : ∀ n {x : ℝ}, Irr x → Digits (wordOf n x)
  | 0, _, _ => fun a ha => by simp [wordOf] at ha
  | n + 1, x, hx => by
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · rw [h]; exact gdig_pos hx
    · exact digits_wordOf n (gauss_irr hx) a h

theorem gauss_inv {x : ℝ} (hx : Irr x) : 1 / ((gdig x : ℝ) + gauss x) = x := by
  unfold gauss; field_simp; ring_nf; field_simp [hx.1.1.ne']

theorem bword_wordOf : ∀ n {x : ℝ}, Irr x → bword (wordOf n x) (gauss^[n] x) = x
  | 0, _, _ => rfl
  | n + 1, x, hx => by
    simp only [wordOf, bword, Function.iterate_succ_apply]
    rw [bword_wordOf n (gauss_irr hx), gauss_inv hx]

theorem iterate_irr : ∀ n {x : ℝ}, Irr x → Irr (gauss^[n] x)
  | 0, _, hx => hx
  | n + 1, x, hx => by rw [Function.iterate_succ_apply]; exact iterate_irr n (gauss_irr hx)

theorem wordOf_take : ∀ n k (x : ℝ), k ≤ n → wordOf k x = (wordOf n x).take k
  | _, 0, _, _ => by simp [wordOf]
  | 0, k + 1, _, h => by omega
  | n + 1, k + 1, x, h => by
    simp only [wordOf, List.take_succ_cons]
    rw [wordOf_take n k (gauss x) (by omega)]

/-- The cylinder `I_u = b_u([0,1])`. -/
def Cyl (u : List ℕ) : Set ℝ := bword u '' Icc 0 1

theorem mem_cyl_wordOf (n : ℕ) {x : ℝ} (hx : Irr x) : x ∈ Cyl (wordOf n x) := by
  have h := iterate_irr n hx
  exact ⟨gauss^[n] x, ⟨h.1.1.le, h.1.2.le⟩, bword_wordOf n hx⟩

theorem irr_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hirr : Irrational s) : Irr s := by
  refine ⟨⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, hirr⟩
  · intro h; exact hirr ⟨0, by rw [← h]; simp⟩
  · intro h; exact hirr ⟨1, by rw [h]; simp⟩

/-- Membership in a cylinder determines the digits. -/
theorem wordOf_of_mem : ∀ (u : List ℕ), Digits u → ∀ {x t : ℝ}, Irrational x →
    t ∈ Icc (0 : ℝ) 1 → bword u t = x → wordOf u.length x = u ∧ gauss^[u.length] x = t
  | [], _, x, t, _, _, h => by simp [wordOf, bword] at h ⊢; exact h.symm
  | a :: u, hd, x, t, hx, ht, h => by
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast digits_head hd
    set s := bword u t with hs
    have hsm : s ∈ Icc (0 : ℝ) 1 := bword_mem (digits_tail hd) ht
    simp only [bword] at h
    rw [← hs] at h
    have hx0 : x ≠ 0 := fun h0 => hx ⟨0, by rw [h0]; simp⟩
    have hsx : s = 1 / x - a := by
      rw [← h]; field_simp [show (a : ℝ) + s ≠ 0 by linarith [hsm.1]]; ring
    have hsirr : Irrational s := by
      rw [hsx]; exact (by rw [one_div]; exact hx.inv : Irrational (1 / x)).sub_natCast a
    have hsI := irr_of_mem hsm hsirr
    have hgd : gdig x = a := by
      unfold gdig
      rw [Nat.floor_eq_iff (by rw [← h]; have := hsm.1; positivity)]
      constructor <;> linarith [hsI.1.1, hsI.1.2]
    have hgs : gauss x = s := by unfold gauss; rw [hgd, hsx]
    obtain ⟨ih1, ih2⟩ := wordOf_of_mem u (digits_tail hd) hsirr ht rfl
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, wordOf, hgd, hgs, ih1]
    · rw [List.length_cons, Function.iterate_succ_apply, hgs, ih2]

/-! ## Cylinders as intervals -/

theorem den_pos {u : List ℕ} (hd : Digits u) {t : ℝ} (ht : 0 ≤ t) : 0 < (mB u : ℝ) * t + mQ u := by
  have : (1 : ℝ) ≤ mQ u := by exact_mod_cast mQ_pos hd
  positivity

theorem bword_sub {u : List ℕ} (hd : Digits u) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    bword u t' - bword u t
      = (-1 : ℝ) ^ u.length * (t' - t) / ((mB u * t + mQ u) * (mB u * t' + mQ u)) := by
  have h1 := den_pos hd ht
  have h2 := den_pos hd ht'
  have hdet : (mA u : ℝ) * mQ u - mR u * mB u = (-1) ^ u.length := by exact_mod_cast det_eq u
  rw [bword_eq hd ht, bword_eq hd ht', div_sub_div _ _ h2.ne' h1.ne', ← hdet]
  congr 1 <;> ring

theorem continuousOn_bword {u : List ℕ} (hd : Digits u) : ContinuousOn (bword u) (Ici 0) := by
  have : EqOn (bword u) (fun t => ((mA u : ℝ) * t + mR u) / (mB u * t + mQ u)) (Ici 0) :=
    fun t ht => bword_eq hd ht
  refine ContinuousOn.congr ?_ this
  exact (continuousOn_const.mul continuousOn_id |>.add continuousOn_const).div
    (continuousOn_const.mul continuousOn_id |>.add continuousOn_const) (fun t ht => (den_pos hd ht).ne')

/-- `b_u([0,s])` is the interval between `b_u(0)` and `b_u(s)`. -/
theorem image_bword {u : List ℕ} (hd : Digits u) {s : ℝ} (hs : 0 ≤ s) :
    bword u '' Icc 0 s = uIcc (bword u 0) (bword u s) := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have e1 := bword_sub hd (le_refl 0) ht.1
    have e2 := bword_sub hd ht.1 hs
    have hp1 := den_pos hd (le_refl (0 : ℝ))
    have hp2 := den_pos hd ht.1
    have hp3 := den_pos hd hs
    rcases neg_one_pow_eq_or ℝ u.length with h | h
    · rw [h] at e1 e2
      have a1 : 0 ≤ bword u t - bword u 0 := by rw [e1]; have := ht.1; positivity
      have a2 : 0 ≤ bword u s - bword u t := by
        rw [e2]; exact div_nonneg (mul_nonneg zero_le_one (by linarith [ht.2])) (by positivity)
      rw [mem_uIcc]; left; constructor <;> linarith
    · rw [h] at e1 e2
      have a1 : bword u t - bword u 0 ≤ 0 := by
        rw [e1]; apply div_nonpos_of_nonpos_of_nonneg _ (by positivity); linarith [ht.1]
      have a2 : bword u s - bword u t ≤ 0 := by
        rw [e2]; apply div_nonpos_of_nonpos_of_nonneg _ (by positivity); linarith [ht.2]
      rw [mem_uIcc]; right; constructor <;> linarith
  · have hc : ContinuousOn (bword u) (uIcc 0 s) := (continuousOn_bword hd).mono (by
      rw [uIcc_of_le hs]; exact fun t ht => ht.1)
    have := intermediate_value_uIcc hc
    rwa [uIcc_of_le hs] at this

theorem length_image {u : List ℕ} (hd : Digits u) {s : ℝ} (hs : 0 ≤ s) :
    |bword u s - bword u 0| = s / (mQ u * (mB u * s + mQ u)) := by
  rw [bword_sub hd (le_refl 0) hs, sub_zero, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg hs, abs_of_pos (mul_pos (den_pos hd (le_refl 0)) (den_pos hd hs))]
  simp

theorem mQ_ge_length : ∀ {u : List ℕ}, Digits u → u.length ≤ mQ u ∧ u.length + 1 ≤ mQ u + mR u
  | [], _ => by simp [mQ, mR]
  | a :: u, hd => by
    have ih := mQ_ge_length (digits_tail hd)
    have ha := digits_head hd
    have hq := mQ_pos (digits_tail hd)
    simp only [List.length_cons, mQ, mR]
    constructor <;> nlinarith

end RiemannCurve
