import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-! # The digit construction of Theorem B (§9)

Ternary digits `d₀ d₁ …` (weight `3^{-(n+1)}`). For the block starts `k₀ = 4`, `k_{j+1} = k_j²`,
the digit with index `k_j - 1` is forced into `{1, 2}` so that the prefix numerator of length
`k_j` is odd, the next `2 k_j` digits vanish, and all other digits are the successive
ternary digits of a parameter `s ∈ [0, 1)`. -/
noncomputable section
namespace RiemannCurve
open Classical

/-- Block starts. -/
def kk : ℕ → ℕ
  | 0 => 4
  | j + 1 => kk j ^ 2

theorem four_le_kk : ∀ j, 4 ≤ kk j
  | 0 => le_rfl
  | j + 1 => by simp only [kk]; have := four_le_kk j; nlinarith

theorem kk_succ_ge (j : ℕ) : 4 * kk j ≤ kk (j + 1) := by
  simp only [kk]; have := four_le_kk j; nlinarith

theorem kk_lt_succ (j : ℕ) : kk j < kk (j + 1) := by
  have := kk_succ_ge j; have := four_le_kk j; omega

theorem kk_strictMono : StrictMono kk := strictMono_nat_of_lt_succ kk_lt_succ

theorem le_kk (j : ℕ) : j + 4 ≤ kk j := by
  induction j with
  | zero => simp [kk]
  | succ j ih => have := kk_lt_succ j; omega

/-- The index `n` lies in a forced block. -/
def Forced (n : ℕ) : Prop := ∃ j, kk j ≤ n + 1 ∧ n + 1 ≤ 3 * kk j

/-- The index `n` is the first of a block. -/
def Start (n : ℕ) : Prop := ∃ j, n + 1 = kk j

theorem not_start_of_interior {j n : ℕ} (h1 : kk j < n + 1) (h2 : n + 1 ≤ 3 * kk j) : ¬ Start n := by
  rintro ⟨j', hj'⟩
  rcases lt_trichotomy j' j with h | h | h
  · have := kk_strictMono h; omega
  · subst h; omega
  · have h3 : kk (j + 1) ≤ kk j' := kk_strictMono.monotone (by omega)
    have := kk_succ_ge j; omega

/-- The number of free indices below `n`. -/
def Fc (n : ℕ) : ℕ := ((Finset.range n).filter (fun m => ¬ Forced m)).card

/-- The `i`-th ternary digit of `s ∈ [0, 1)`. -/
def tdig (i : ℕ) (s : ℝ) : ℕ := ⌊(3 : ℝ) ^ (i + 1) * s⌋₊ % 3

/-- The digit at index `n` given the previous digits `L`. -/
def nextD (s : ℝ) (n : ℕ) (L : List ℕ) : ℕ :=
  if Start n then (if L.sum % 2 = 0 then 1 else 2) else if Forced n then 0 else tdig (Fc n) s

/-- The first `n` digits. -/
def pre (s : ℝ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre s n ++ [nextD s n (pre s n)]

/-- The digit with index `n`. -/
def dig (s : ℝ) (n : ℕ) : ℕ := nextD s n (pre s n)

theorem pre_succ (s : ℝ) (n : ℕ) : pre s (n + 1) = pre s n ++ [dig s n] := rfl

theorem dig_le_two (s : ℝ) (n : ℕ) : dig s n ≤ 2 := by
  unfold dig nextD tdig
  split_ifs <;> omega

/-- The base-3 value of a digit list. -/
def pval (L : List ℕ) : ℕ := L.foldl (fun a d => 3 * a + d) 0

theorem pval_append (L : List ℕ) (d : ℕ) : pval (L ++ [d]) = 3 * pval L + d := by
  simp [pval, List.foldl_append]

/-- The prefix numerator: the first `n` digits read in base 3. -/
def P (s : ℝ) (n : ℕ) : ℕ := pval (pre s n)

theorem P_zero (s : ℝ) : P s 0 = 0 := rfl

theorem P_succ (s : ℝ) (n : ℕ) : P s (n + 1) = 3 * P s n + dig s n := by
  rw [P, pre_succ, pval_append]; rfl

theorem sum_pre_succ (s : ℝ) (n : ℕ) : (pre s (n + 1)).sum = (pre s n).sum + dig s n := by
  rw [pre_succ, List.sum_append]; simp

theorem P_parity (s : ℝ) : ∀ n, P s n % 2 = (pre s n).sum % 2
  | 0 => rfl
  | n + 1 => by
    rw [P_succ, sum_pre_succ]
    have := P_parity s n
    omega

theorem P_lt (s : ℝ) : ∀ n, P s n < 3 ^ n
  | 0 => by simp [P_zero]
  | n + 1 => by
    rw [P_succ, pow_succ]
    have := P_lt s n
    have := dig_le_two s n
    omega

theorem dig_start (s : ℝ) {n : ℕ} (h : Start n) :
    (dig s n = 1 ∨ dig s n = 2) ∧ (pre s (n + 1)).sum % 2 = 1 := by
  rw [sum_pre_succ]
  unfold dig nextD
  simp only [h, if_true]
  split_ifs with h2 <;> omega

theorem dig_interior (s : ℝ) {j n : ℕ} (h1 : kk j < n + 1) (h2 : n + 1 ≤ 3 * kk j) : dig s n = 0 := by
  unfold dig nextD
  rw [if_neg (not_start_of_interior h1 h2), if_pos ⟨j, h1.le, h2⟩]

theorem start_kk (j : ℕ) : Start (kk j - 1) := ⟨j, by have := four_le_kk j; omega⟩

theorem P_kk (s : ℝ) (j : ℕ) : P s (kk j) = 3 * P s (kk j - 1) + dig s (kk j - 1) := by
  have h : kk j = (kk j - 1) + 1 := by have := four_le_kk j; omega
  conv_lhs => rw [h]
  exact P_succ s _

theorem P_kk_odd (s : ℝ) (j : ℕ) : Odd (P s (kk j)) := by
  have h : kk j = (kk j - 1) + 1 := by have := four_le_kk j; omega
  have hp := P_parity s (kk j)
  rw [h, (dig_start s (start_kk j)).2] at hp
  rw [Nat.odd_iff]; rw [h]; exact hp

theorem P_kk_mod_three (s : ℝ) (j : ℕ) : ¬ 3 ∣ P s (kk j) := by
  rw [P_kk]
  rcases (dig_start s (start_kk j)).1 with h | h <;> rw [h] <;> omega

theorem P_kk_coprime (s : ℝ) (j : ℕ) : Nat.Coprime (P s (kk j)) (3 ^ kk j) := by
  apply Nat.Coprime.pow_right
  exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (P_kk_mod_three s j)))

/-! ## Values -/

/-- The number with digits `dig s`. -/
def Xs (s : ℝ) : ℝ := ∑' n, (dig s n : ℝ) * (1 / 3 : ℝ) ^ (n + 1)

theorem digit_term_le (s : ℝ) (n : ℕ) : (dig s n : ℝ) * (1 / 3 : ℝ) ^ (n + 1) ≤ 2 * (1 / 3 : ℝ) ^ (n + 1) := by
  have : (dig s n : ℝ) ≤ 2 := by exact_mod_cast dig_le_two s n
  exact mul_le_mul_of_nonneg_right this (by positivity)

theorem summable_geom_two (k : ℕ) : Summable (fun n : ℕ => 2 * (1 / 3 : ℝ) ^ (n + k + 1)) := by
  have := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)).mul_left
    (2 * (1 / 3 : ℝ) ^ (k + 1))
  refine this.congr (fun n => ?_)
  ring

theorem tsum_geom_two (k : ℕ) : ∑' n : ℕ, 2 * (1 / 3 : ℝ) ^ (n + k + 1) = (1 / 3 : ℝ) ^ k := by
  have h : ∀ n : ℕ, 2 * (1 / 3 : ℝ) ^ (n + k + 1) = (2 * (1 / 3 : ℝ) ^ (k + 1)) * (1 / 3 : ℝ) ^ n := by
    intro n; ring
  simp_rw [h]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

theorem summable_digits (s : ℝ) (k : ℕ) :
    Summable (fun n : ℕ => (dig s (n + k) : ℝ) * (1 / 3 : ℝ) ^ (n + k + 1)) :=
  (summable_geom_two k).of_nonneg_of_le (fun n => by positivity) (fun n => digit_term_le s (n + k))

theorem partial_digits (s : ℝ) : ∀ k : ℕ,
    ∑ n ∈ Finset.range k, (dig s n : ℝ) * (1 / 3 : ℝ) ^ (n + 1) = (P s k : ℝ) / 3 ^ k
  | 0 => by simp [P_zero]
  | k + 1 => by
    rw [Finset.sum_range_succ, partial_digits s k, P_succ, one_div_pow]
    push_cast
    field_simp
    ring

theorem Xs_split (s : ℝ) (k : ℕ) :
    Xs s = (P s k : ℝ) / 3 ^ k + ∑' n, (dig s (n + k) : ℝ) * (1 / 3 : ℝ) ^ (n + k + 1) := by
  have hs : Summable (fun n : ℕ => (dig s n : ℝ) * (1 / 3 : ℝ) ^ (n + 1)) := by
    simpa using summable_digits s 0
  rw [Xs, ← hs.sum_add_tsum_nat_add k, partial_digits]

theorem tail_nonneg (s : ℝ) (k : ℕ) :
    0 ≤ ∑' n, (dig s (n + k) : ℝ) * (1 / 3 : ℝ) ^ (n + k + 1) :=
  tsum_nonneg (fun n => by positivity)

theorem tail_le (s : ℝ) (k : ℕ) :
    ∑' n, (dig s (n + k) : ℝ) * (1 / 3 : ℝ) ^ (n + k + 1) ≤ (1 / 3 : ℝ) ^ k := by
  rw [← tsum_geom_two k]
  exact (summable_digits s k).tsum_le_tsum (fun n => digit_term_le s (n + k)) (summable_geom_two k)

theorem Xs_mem (s : ℝ) (k : ℕ) :
    (P s k : ℝ) / 3 ^ k ≤ Xs s ∧ Xs s ≤ (P s k : ℝ) / 3 ^ k + (1 / 3 : ℝ) ^ k := by
  rw [Xs_split s k]
  exact ⟨le_add_of_nonneg_right (tail_nonneg s k), by linarith [tail_le s k]⟩

/-- After a block start, the value is within `3^{-3 k_j}` of the prefix. -/
theorem Xs_block (s : ℝ) (j : ℕ) :
    Xs s ≤ (P s (kk j) : ℝ) / 3 ^ kk j + (1 / 3 : ℝ) ^ (3 * kk j) := by
  rw [Xs_split s (kk j)]
  refine add_le_add le_rfl ?_
  set k := kk j
  have hs := summable_digits s k
  rw [← hs.sum_add_tsum_nat_add (2 * k)]
  have hzero : ∑ n ∈ Finset.range (2 * k), (dig s (n + k) : ℝ) * (1 / 3 : ℝ) ^ (n + k + 1) = 0 := by
    refine Finset.sum_eq_zero (fun n hn => ?_)
    rw [Finset.mem_range] at hn
    rw [dig_interior s (j := j) (by omega) (by omega)]; simp
  rw [hzero, zero_add]
  have h2 := tail_le s (2 * k + k)
  have e : ∀ n : ℕ, (dig s (n + 2 * k + k) : ℝ) * (1 / 3 : ℝ) ^ (n + 2 * k + k + 1)
      = (dig s (n + (2 * k + k)) : ℝ) * (1 / 3 : ℝ) ^ (n + (2 * k + k) + 1) := by
    intro n; ring_nf
  simp_rw [e]
  calc _ ≤ (1 / 3 : ℝ) ^ (2 * k + k) := h2
    _ = (1 / 3 : ℝ) ^ (3 * k) := by ring_nf

end RiemannCurve
