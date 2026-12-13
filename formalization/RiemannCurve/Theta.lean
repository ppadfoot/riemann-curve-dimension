import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-! # The three theta functions (§2 of the paper)

`θ₃(z) = ∑ e^{π i n² z}`, `θ₄(z) = ∑ (-1)^n e^{π i n² z}`, `θ₂(z) = ∑ e^{π i (n+1/2)² z}`,
their inversion laws `θᵢ(-1/z) = (-iz)^{1/2} θ_{σ i}(z)`, translations and conjugation. -/
noncomputable section
namespace RiemannCurve
open Complex
open scoped ComplexConjugate Real

/-- The three indices `2, 3, 4`. -/
inductive Ix
  | two | three | four
  deriving DecidableEq, Repr

namespace Ix

/-- `σ = (2 4)`. -/
def sigma : Ix → Ix
  | two => four
  | three => three
  | four => two

/-- `τ = (3 4)`. -/
def tau : Ix → Ix
  | two => two
  | three => four
  | four => three

end Ix

/-- Frequencies (in units of `π i`). -/
def mu : Ix → ℤ → ℝ
  | .two, n => ((n : ℝ) + 1 / 2) ^ 2
  | .three, n => (n : ℝ) ^ 2
  | .four, n => (n : ℝ) ^ 2

/-- Signs. -/
def sgn : Ix → ℤ → ℂ
  | .four, n => (-1 : ℂ) ^ n
  | _, _ => 1

theorem norm_sgn (i : Ix) (n : ℤ) : ‖sgn i n‖ = 1 := by
  cases i <;> simp [sgn, norm_zpow]

theorem conj_sgn (i : Ix) (n : ℤ) : conj (sgn i n) = sgn i n := by
  cases i <;> simp [sgn]

theorem mu_nonneg (i : Ix) (n : ℤ) : 0 ≤ mu i n := by
  cases i <;> simp only [mu] <;> positivity

def thetaTerm (i : Ix) (n : ℤ) (z : ℂ) : ℂ := sgn i n * cexp (π * I * (mu i n : ℂ) * z)

def theta (i : Ix) (z : ℂ) : ℂ := ∑' n : ℤ, thetaTerm i n z

theorem exp_pi_I_int (k : ℤ) : cexp (π * I * k) = (-1 : ℂ) ^ k := by
  rw [show (π : ℂ) * I * k = k * (π * I) by ring, exp_int_mul, exp_pi_mul_I]

theorem neg_one_zpow_sq (n : ℤ) : (-1 : ℂ) ^ (n ^ 2) = (-1 : ℂ) ^ n := by
  rw [show n ^ 2 = n + n * (n - 1) by ring, zpow_add₀ (by norm_num),
    (Int.even_mul_pred_self n).neg_one_zpow, mul_one]

theorem thetaTerm_three (n : ℤ) (z : ℂ) : thetaTerm .three n z = jacobiTheta₂_term n 0 z := by
  simp only [thetaTerm, sgn, mu, jacobiTheta₂_term, one_mul, mul_zero, zero_add]
  congr 1; push_cast; ring

theorem thetaTerm_four (n : ℤ) (z : ℂ) : thetaTerm .four n z = jacobiTheta₂_term n (1 / 2) z := by
  simp only [thetaTerm, sgn, mu, jacobiTheta₂_term]
  rw [show 2 * (π : ℂ) * I * n * (1 / 2) + π * I * n ^ 2 * z = π * I * n + π * I * ((n : ℝ) ^ 2 : ℝ) * z by
    push_cast; ring, exp_add, exp_pi_I_int]

theorem thetaTerm_two (n : ℤ) (z : ℂ) :
    thetaTerm .two n z = cexp (π * I * z / 4) * jacobiTheta₂_term n (z / 2) z := by
  simp only [thetaTerm, sgn, mu, jacobiTheta₂_term, one_mul]
  rw [← exp_add]; congr 1; push_cast; ring

theorem theta_three (z : ℂ) : theta .three z = jacobiTheta₂ 0 z := by
  simp only [theta, jacobiTheta₂, thetaTerm_three]

theorem theta_four (z : ℂ) : theta .four z = jacobiTheta₂ (1 / 2) z := by
  simp only [theta, jacobiTheta₂, thetaTerm_four]

theorem theta_two (z : ℂ) : theta .two z = cexp (π * I * z / 4) * jacobiTheta₂ (z / 2) z := by
  simp only [theta, jacobiTheta₂, thetaTerm_two, tsum_mul_left]

theorem summable_thetaTerm (i : Ix) {z : ℂ} (hz : 0 < z.im) : Summable (fun n => thetaTerm i n z) := by
  cases i
  · simp only [thetaTerm_two]
    exact ((summable_jacobiTheta₂_term_iff _ z).mpr hz).mul_left _
  · simp only [thetaTerm_three]; exact (summable_jacobiTheta₂_term_iff _ z).mpr hz
  · simp only [thetaTerm_four]; exact (summable_jacobiTheta₂_term_iff _ z).mpr hz

theorem hasSum_theta (i : Ix) {z : ℂ} (hz : 0 < z.im) : HasSum (fun n => thetaTerm i n z) (theta i z) :=
  (summable_thetaTerm i hz).hasSum

/-! ## Square roots -/

/-- Principal powers multiply when the arguments add up inside `(-π, π]`. -/
theorem mul_cpow_of_arg {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (h : arg x + arg y ∈ Set.Ioc (-π) π)
    (s : ℂ) : (x * y) ^ s = x ^ s * y ^ s := by
  rw [cpow_def_of_ne_zero (mul_ne_zero hx hy), cpow_def_of_ne_zero hx, cpow_def_of_ne_zero hy,
    ← exp_add]
  congr 1
  rw [log, log, log, arg_mul hx hy h, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx)
    (norm_ne_zero_iff.mpr hy)]
  push_cast; ring

theorem arg_mem_of_re_pos {x : ℂ} (hx : 0 < x.re) : arg x ∈ Set.Ioo (-(π / 2)) (π / 2) :=
  ⟨(abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx))).1,
    (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx))).2⟩

theorem mul_cpow_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) (s : ℂ) :
    (x * y) ^ s = x ^ s * y ^ s := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy
  have a := arg_mem_of_re_pos hx
  have b := arg_mem_of_re_pos hy
  exact mul_cpow_of_arg hx0 hy0 ⟨by linarith [a.1, b.1], by linarith [a.2, b.2, Real.pi_pos]⟩ s

theorem sqrt_ne_zero {x : ℂ} (hx : x ≠ 0) : x ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Ne, cpow_eq_zero_iff, not_and_or]; exact Or.inl hx

/-! ## Inversion -/

theorem theta_inv (i : Ix) {z : ℂ} (hz : 0 < z.im) :
    theta i (-1 / z) = (-I * z) ^ (1 / 2 : ℂ) * theta i.sigma z := by
  have z0 : z ≠ 0 := fun h => by simp [h] at hz
  have r0 : (-I * z) ^ (1 / 2 : ℂ) ≠ 0 := sqrt_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) z0)
  cases i
  · -- θ₂(-1/z) = (-iz)^{1/2} θ₄(z)
    simp only [Ix.sigma, theta_two, theta_four]
    have fe := jacobiTheta₂_functional_equation (1 / 2) z
    rw [fe, ← mul_assoc, ← mul_assoc, mul_one_div_cancel r0, one_mul]
    rw [show (-1 / z) / 2 = -((1 / 2) / z) by ring, jacobiTheta₂_neg_left]
    congr 2; ring
  · simp only [Ix.sigma, theta_three]
    have fe := jacobiTheta₂_functional_equation 0 z
    rw [fe]
    simp only [zero_div, zero_pow two_ne_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
    rw [← mul_assoc, mul_one_div_cancel r0, one_mul]
  · -- θ₄(-1/z) = (-iz)^{1/2} θ₂(z)
    simp only [Ix.sigma, theta_two, theta_four]
    have hw : 0 < (-1 / z).im := by
      rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
      exact div_pos hz (normSq_pos.mpr z0)
    have fe := jacobiTheta₂_functional_equation (1 / 2) (-1 / z)
    rw [fe, show -1 / (-1 / z) = z by field_simp, show (1 / 2 : ℂ) / (-1 / z) = -(z / 2) by
      field_simp, jacobiTheta₂_neg_left]
    have e1 : -π * I * (1 / 2 : ℂ) ^ 2 / (-1 / z) = π * I * z / 4 := by field_simp; ring
    rw [e1]
    -- (-i (-1/z))^{1/2} (-i z)^{1/2} = 1
    have hprod : (-I * (-1 / z)) ^ (1 / 2 : ℂ) * (-I * z) ^ (1 / 2 : ℂ) = 1 := by
      have hre1 : 0 < (-I * (-1 / z)).re := by
        have : -I * (-1 / z) = I * (1 / z) := by ring
        rw [this]; simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]
        rw [one_div, inv_im]; simp only [neg_div, neg_neg]
        exact div_pos hz (normSq_pos.mpr z0)
      have hre2 : 0 < (-I * z).re := by simpa using hz
      rw [← mul_cpow_of_re_pos hre1 hre2, show -I * (-1 / z) * (-I * z) = 1 by
        field_simp; rw [I_sq]; ring, one_cpow]
    have hs : (-I * (-1 / z)) ^ (1 / 2 : ℂ) ≠ 0 := by
      intro h; rw [h, zero_mul] at hprod; exact zero_ne_one hprod
    have hinv : 1 / (-I * (-1 / z)) ^ (1 / 2 : ℂ) = (-I * z) ^ (1 / 2 : ℂ) := by
      rw [eq_comm, eq_div_iff hs, mul_comm]; exact hprod
    rw [hinv]; ring

/-! ## Translation and conjugation -/

theorem exp_mu_sq (n : ℤ) : cexp (π * I * (((n : ℝ) ^ 2 : ℝ) : ℂ)) = (-1 : ℂ) ^ n := by
  have : (π : ℂ) * I * (((n : ℝ) ^ 2 : ℝ) : ℂ) = π * I * ((n ^ 2 : ℤ) : ℂ) := by push_cast; ring
  rw [this, exp_pi_I_int, neg_one_zpow_sq]

theorem exp_mu_half (n : ℤ) :
    cexp (π * I * ((((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ)) = cexp (π * I / 4) := by
  have : (π : ℂ) * I * ((((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ)
      = π * I * ((n * (n + 1) : ℤ) : ℂ) + π * I / 4 := by push_cast; ring
  rw [this, exp_add, exp_pi_I_int, (Int.even_mul_succ_self n).neg_one_zpow, one_mul]

theorem exp_split (c z : ℂ) : cexp (π * I * c * (z + 1)) = cexp (π * I * c) * cexp (π * I * c * z) := by
  rw [← exp_add]; congr 1; ring

theorem theta_three_add_one (z : ℂ) : theta .three (z + 1) = theta .four z := by
  simp only [theta]; congr 1; funext n
  simp only [thetaTerm, sgn, mu, one_mul]
  rw [exp_split, exp_mu_sq]

theorem theta_four_add_one (z : ℂ) : theta .four (z + 1) = theta .three z := by
  simp only [theta]; congr 1; funext n
  simp only [thetaTerm, sgn, mu, one_mul]
  rw [exp_split, exp_mu_sq, ← mul_assoc, ← mul_zpow]; norm_num

theorem theta_two_add_one (z : ℂ) : theta .two (z + 1) = cexp (π * I / 4) * theta .two z := by
  simp only [theta, ← tsum_mul_left]; congr 1; funext n
  simp only [thetaTerm, sgn, mu, one_mul]
  rw [exp_split, exp_mu_half]

theorem theta_add_one (i : Ix) (z : ℂ) :
    theta i (z + 1) = (if i = .two then cexp (π * I / 4) else 1) * theta i.tau z := by
  cases i
  · simp [theta_two_add_one, Ix.tau]
  · simp [theta_three_add_one, Ix.tau]
  · simp [theta_four_add_one, Ix.tau]

theorem tau_eq_two (i : Ix) : i.tau = .two ↔ i = .two := by cases i <;> simp [Ix.tau]

theorem tau_iterate_eq_two (i : Ix) (a : ℕ) : Ix.tau^[a] i = .two ↔ i = .two := by
  induction a with
  | zero => simp
  | succ a ih => rw [Function.iterate_succ_apply', tau_eq_two, ih]

theorem theta_add_nat (i : Ix) (a : ℕ) (z : ℂ) :
    theta i (z + a) = (if i = .two then cexp (π * I / 4) ^ a else 1) * theta (Ix.tau^[a] i) z := by
  induction a generalizing z with
  | zero => simp
  | succ a ih =>
    rw [show z + ((a + 1 : ℕ) : ℂ) = (z + 1) + a by push_cast; ring, ih, theta_add_one,
      Function.iterate_succ_apply']
    by_cases h : i = .two
    · subst h; simp only [if_pos, tau_iterate_eq_two]; rw [pow_succ]; ring
    · have h' : ¬ Ix.tau^[a] i = .two := fun h'' => h ((tau_iterate_eq_two i a).mp h'')
      simp only [h, h', if_false, one_mul]

theorem conj_theta (i : Ix) (z : ℂ) : conj (theta i z) = theta i (-conj z) := by
  simp only [theta, Complex.conj_tsum]; congr 1; funext n
  simp only [thetaTerm, map_mul, conj_sgn, ← exp_conj, conj_ofReal, conj_I]
  congr 2; ring

end RiemannCurve
