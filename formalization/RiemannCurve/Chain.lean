import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Chebyshev

/-! A finite dyadic chaining bound for a function with a Hölder modulus. -/
noncomputable section
namespace RiemannCurve
open Set

variable {E : Type*} [NormedAddCommGroup E]

/-- The sum of squared increments of `φ` over the `2^j` dyadic pieces of `[c, c+h]`. -/
def dyadicSq (φ : ℝ → E) (c h : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ j), ‖φ (c + (i + 1) * (h / 2 ^ j)) - φ (c + i * (h / 2 ^ j))‖ ^ 2

theorem dyadicSq_nonneg (φ : ℝ → E) (c h : ℝ) (j : ℕ) : 0 ≤ dyadicSq φ c h j :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private theorem half_div (h : ℝ) (j : ℕ) : h / 2 / 2 ^ j = h / 2 ^ (j + 1) := by
  rw [div_div, pow_succ, mul_comm]

theorem dyadicSq_half_left (φ : ℝ → E) (c h : ℝ) (j : ℕ) :
    dyadicSq φ c (h / 2) j ≤ dyadicSq φ c h (j + 1) := by
  unfold dyadicSq
  rw [half_div]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (Nat.pow_le_pow_right two_pos (Nat.le_succ j)))
    (fun _ _ _ => sq_nonneg _)

theorem dyadicSq_half_right (φ : ℝ → E) (c h : ℝ) (j : ℕ) :
    dyadicSq φ (c + h / 2) (h / 2) j ≤ dyadicSq φ c h (j + 1) := by
  unfold dyadicSq
  rw [half_div]
  have e : ∀ i : ℕ, (c + h / 2 + (i + 1) * (h / 2 ^ (j + 1)), c + h / 2 + i * (h / 2 ^ (j + 1)))
      = (c + ((2 ^ j + i : ℕ) + 1) * (h / 2 ^ (j + 1)), c + ((2 ^ j + i : ℕ)) * (h / 2 ^ (j + 1))) := by
    intro i
    have : h / 2 = (2 ^ j : ℝ) * (h / 2 ^ (j + 1)) := by
      rw [pow_succ]; field_simp
    ext <;> simp only [] <;> push_cast <;> rw [this] <;> ring
  calc ∑ i ∈ Finset.range (2 ^ j),
        ‖φ (c + h / 2 + (i + 1) * (h / 2 ^ (j + 1))) - φ (c + h / 2 + i * (h / 2 ^ (j + 1)))‖ ^ 2
      = ∑ i ∈ Finset.range (2 ^ j),
        ‖φ (c + ((2 ^ j + i : ℕ) + 1) * (h / 2 ^ (j + 1))) - φ (c + ((2 ^ j + i : ℕ)) * (h / 2 ^ (j + 1)))‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have := e i
        simp only [Prod.mk.injEq] at this
        rw [this.1, this.2]
    _ = ∑ i ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)),
        ‖φ (c + ((i : ℝ) + 1) * (h / 2 ^ (j + 1))) - φ (c + (i : ℝ) * (h / 2 ^ (j + 1)))‖ ^ 2 := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hj : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
        rw [hj]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) (fun _ _ _ => sq_nonneg _)

theorem norm_half_le (φ : ℝ → E) (c h : ℝ) :
    ‖φ (c + h / 2) - φ c‖ ≤ Real.sqrt (dyadicSq φ c h 1) := by
  apply Real.le_sqrt_of_sq_le
  unfold dyadicSq
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    zero_add, one_mul, zero_mul, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Dyadic chaining with a Hölder remainder. -/
theorem chain {φ : ℝ → E} {A a : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hφ : ∀ x y, ‖φ x - φ y‖ ≤ A * |x - y| ^ a) :
    ∀ (J : ℕ) (c h : ℝ), 0 ≤ h → ∀ x ∈ Icc c (c + h),
      ‖φ x - φ c‖ ≤ (∑ j ∈ Finset.range J, Real.sqrt (dyadicSq φ c h (j + 1))) + A * (h / 2 ^ J) ^ a := by
  intro J
  induction J with
  | zero =>
    intro c h hh x hx
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, div_one]
    refine (hφ x c).trans (mul_le_mul_of_nonneg_left ?_ hA)
    apply Real.rpow_le_rpow (abs_nonneg _) _ ha
    rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
  | succ J ih =>
    intro c h hh x hx
    have hh2 : 0 ≤ h / 2 := by linarith
    have rem : (h / 2 / 2 ^ J) = h / 2 ^ (J + 1) := half_div h J
    rw [Finset.sum_range_succ']
    by_cases hx2 : x ≤ c + h / 2
    · have := ih c (h / 2) hh2 x ⟨hx.1, hx2⟩
      rw [rem] at this
      refine this.trans ?_
      have hs : ∑ j ∈ Finset.range J, Real.sqrt (dyadicSq φ c (h / 2) (j + 1))
          ≤ ∑ j ∈ Finset.range J, Real.sqrt (dyadicSq φ c h (j + 1 + 1)) :=
        Finset.sum_le_sum (fun j _ => Real.sqrt_le_sqrt (dyadicSq_half_left φ c h (j + 1)))
      have := Real.sqrt_nonneg (dyadicSq φ c h (0 + 1))
      linarith
    · push Not at hx2
      have := ih (c + h / 2) (h / 2) hh2 x ⟨hx2.le, by linarith [hx.2]⟩
      rw [rem] at this
      have hs : ∑ j ∈ Finset.range J, Real.sqrt (dyadicSq φ (c + h / 2) (h / 2) (j + 1))
          ≤ ∑ j ∈ Finset.range J, Real.sqrt (dyadicSq φ c h (j + 1 + 1)) :=
        Finset.sum_le_sum (fun j _ => Real.sqrt_le_sqrt (dyadicSq_half_right φ c h (j + 1)))
      have h1 := norm_half_le φ c h
      calc ‖φ x - φ c‖ ≤ ‖φ x - φ (c + h / 2)‖ + ‖φ (c + h / 2) - φ c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := by simp only [zero_add] at h1 ⊢; linarith

end RiemannCurve
