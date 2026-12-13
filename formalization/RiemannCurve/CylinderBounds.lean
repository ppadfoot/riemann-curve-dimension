import RiemannCurve.Gauss
import RiemannCurve.LemmaOdd

/-! # Oscillation of `F₃` on cylinders (eq. (2.4) with the bounds of Lemma 2.2 and (8.1)) -/
noncomputable section
namespace RiemannCurve
open Set Complex

/-- `F₃` on the real line. -/
def F3r (x : ℝ) : ℂ := thetaPrim .three x

theorem real_mem_wdisc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) ∈ wdisc :=
  mem_wdisc_of (by simpa using ht.1) (by simpa using ht.2) (by simp)

theorem mB_le_mQ' {u : List ℕ} (hd : Digits u) : mB u ≤ mQ u := by
  rcases u with _ | ⟨a, u⟩
  · simp [mB, mQ]
  · exact (mB_le_mQ hd (List.cons_ne_nil _ _)).1

/-- Oscillation on a cylinder: `|F₃(b_u t) - F₃(b_u 0)| ≤ M q^{-3/2}`. -/
theorem osc_cyl {u : List ℕ} (hd : Digits u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖F3r (bword u t) - F3r (bword u 0)‖ ≤ Mw * (mQ u : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h := cylinder_norm u hd .three (y := 0) ⟨le_rfl, zero_le_one⟩ ht
  rw [wPrim_three_zero, wPrim_three_zero, scaleW_eq hd le_rfl] at h
  simp only [mul_zero, add_zero] at h
  unfold F3r; rw [h, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_wPrim_le _ (parW_par hd ⟨le_rfl, zero_le_one⟩)
    (real_mem_wdisc ht) (by simp)) (by positivity)

/-- Oscillation on the subinterval `b_u([0,t])` for a word ending at index 4. -/
theorem osc_good {C : ℝ} (hC : ∀ {y : ℝ}, Par y → ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      ‖wPrim .four y (t : ℂ)‖ ≤ C * t ^ (3 / 2 : ℝ))
    {u : List ℕ} (hd : Digits u) (hu : idxW u .three = .four) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖F3r (bword u t) - F3r (bword u 0)‖ ≤ C * (mQ u : ℝ) ^ (-(3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ) := by
  have h := cylinder_norm u hd .three (y := 0) ⟨le_rfl, zero_le_one⟩ ht
  rw [wPrim_three_zero, wPrim_three_zero, scaleW_eq hd le_rfl, hu] at h
  simp only [mul_zero, add_zero] at h
  unfold F3r; rw [h]
  have := hC (parW_par hd ⟨le_rfl, zero_le_one⟩) ht
  calc (mQ u : ℝ) ^ (-(3 / 2 : ℝ)) * ‖wPrim .four (parW u 0) (t : ℂ)‖
      ≤ (mQ u : ℝ) ^ (-(3 / 2 : ℝ)) * (C * t ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- The length of `b_u([0,s])`. -/
def clen (u : List ℕ) (s : ℝ) : ℝ := s / (mQ u * (mB u * s + mQ u))

theorem clen_pos {u : List ℕ} (hd : Digits u) {s : ℝ} (hs : 0 < s) : 0 < clen u s := by
  unfold clen; have := den_pos hd hs.le; have : (1 : ℝ) ≤ mQ u := by exact_mod_cast mQ_pos hd
  positivity

theorem clen_le {u : List ℕ} (hd : Digits u) {s : ℝ} (hs : 0 ≤ s) :
    clen u s ≤ s / (mQ u : ℝ) ^ 2 := by
  unfold clen
  have hq : (1 : ℝ) ≤ mQ u := by exact_mod_cast mQ_pos hd
  apply div_le_div_of_nonneg_left hs (by positivity)
  have : (0 : ℝ) ≤ mB u * s := by positivity
  nlinarith

theorem clen_ge {u : List ℕ} (hd : Digits u) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    s / (2 * (mQ u : ℝ) ^ 2) ≤ clen u s := by
  unfold clen
  have hq : (1 : ℝ) ≤ mQ u := by exact_mod_cast mQ_pos hd
  have hb : (mB u : ℝ) ≤ mQ u := by exact_mod_cast mB_le_mQ' hd
  apply div_le_div_of_nonneg_left hs (by have := den_pos hd hs; positivity)
  have : (mB u : ℝ) * s ≤ mQ u := by nlinarith [Nat.cast_nonneg (α := ℝ) (mB u)]
  nlinarith

/-- `q^{-3/2} ≤ (2 |I|/s)^{3/4}`. -/
theorem q_pow_le {u : List ℕ} (hd : Digits u) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    (mQ u : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (2 * clen u s / s) ^ (3 / 4 : ℝ) := by
  have hq : (1 : ℝ) ≤ mQ u := by exact_mod_cast mQ_pos hd
  have hge := clen_ge hd hs.le hs1
  have h1 : 1 / (mQ u : ℝ) ^ 2 ≤ 2 * clen u s / s := by
    rw [le_div_iff₀ hs]
    have : s / (2 * (mQ u : ℝ) ^ 2) = 1 / (mQ u : ℝ) ^ 2 * s / 2 := by ring
    linarith
  calc (mQ u : ℝ) ^ (-(3 / 2 : ℝ)) = (1 / (mQ u : ℝ) ^ 2) ^ (3 / 4 : ℝ) := by
        rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
        norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

theorem cyl_eq {u : List ℕ} (hd : Digits u) : Cyl u = uIcc (bword u 0) (bword u 1) :=
  image_bword hd zero_le_one

theorem dist_le_clen {u : List ℕ} (hd : Digits u) {s : ℝ} (hs : 0 ≤ s) {x x' : ℝ}
    (hx : x ∈ bword u '' Icc 0 s) (hx' : x' ∈ bword u '' Icc 0 s) : |x - x'| ≤ clen u s := by
  rw [image_bword hd hs] at hx hx'
  have := abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hx' hx)
  rw [length_image hd hs] at this
  exact this

end RiemannCurve
