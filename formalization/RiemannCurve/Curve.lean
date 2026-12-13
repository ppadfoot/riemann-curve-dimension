import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The complex Riemann curve `R(t) = ∑_{n ≥ 1} n⁻² exp(2π i n² t)`.
The index `n : ℕ` below stands for the frequency `(n+1)²`. -/
noncomputable section
namespace RiemannCurve
open Complex Real Filter
open scoped ComplexConjugate

/-- The harmonic `e(m t) = exp(2π i m t)`. -/
def wave (m : ℝ) (t : ℝ) : ℂ := Complex.exp (((2 * π * m * t : ℝ) : ℂ) * I)

/-- The square frequencies `(n+1)^2`. -/
def freq (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2

/-- The `n`-th term of the series, with frequency `(n+1)^2`. -/
def term (n : ℕ) (t : ℝ) : ℂ := wave (freq n) t / (freq n : ℂ)

/-- The complex Riemann curve. -/
def curve (t : ℝ) : ℂ := ∑' n : ℕ, term n t

theorem norm_wave (m t : ℝ) : ‖wave m t‖ = 1 := by
  rw [wave]; exact Complex.norm_exp_ofReal_mul_I _

theorem freq_pos (n : ℕ) : 0 < freq n := by
  unfold freq; positivity

theorem norm_term (n : ℕ) (t : ℝ) : ‖term n t‖ = 1 / freq n := by
  rw [term, norm_div, norm_wave, Complex.norm_real, Real.norm_of_nonneg (freq_pos n).le]

theorem summable_inv_freq : Summable (fun n : ℕ => 1 / freq n) := by
  have h : Summable (fun n : ℕ => 1 / ((n : ℝ)) ^ 2) := Real.summable_one_div_nat_pow.mpr one_lt_two
  have := (summable_nat_add_iff 1).mpr h
  refine this.congr (fun n => ?_)
  simp [freq]

theorem summable_term (t : ℝ) : Summable (fun n => term n t) :=
  Summable.of_norm (by simpa only [norm_term] using summable_inv_freq)

theorem hasSum_curve (t : ℝ) : HasSum (fun n => term n t) (curve t) :=
  (summable_term t).hasSum

theorem continuous_wave (m : ℝ) : Continuous (wave m) := by
  unfold wave; fun_prop

theorem continuous_term (n : ℕ) : Continuous (term n) := by
  unfold term; exact (continuous_wave _).div_const _

theorem continuous_curve : Continuous curve :=
  continuous_tsum continuous_term summable_inv_freq (fun n t => (norm_term n t).le)

theorem norm_curve_le (t : ℝ) : ‖curve t‖ ≤ ∑' n, 1 / freq n := by
  refine (norm_tsum_le_tsum_norm (by simpa only [norm_term] using summable_inv_freq)).trans ?_
  simp only [norm_term, le_refl]

theorem wave_int_add (k : ℤ) (n : ℕ) (t : ℝ) : wave (freq n) (t + k) = wave (freq n) t := by
  have hk : ((2 * π * freq n * (t + k) : ℝ) : ℂ) * I
      = ((2 * π * freq n * t : ℝ) : ℂ) * I + (((n + 1 : ℕ) : ℤ) ^ 2 * k : ℤ) * (2 * π * I) := by
    push_cast [freq]; ring
  rw [wave, wave, hk, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem curve_add_int (t : ℝ) (k : ℤ) : curve (t + k) = curve t := by
  unfold curve term; simp only [wave_int_add]

theorem curve_add_one (t : ℝ) : curve (t + 1) = curve t := by
  simpa using curve_add_int t 1

theorem conj_wave (m t : ℝ) : conj (wave m t) = wave m (-t) := by
  rw [wave, wave, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

theorem curve_neg (t : ℝ) : curve (-t) = conj (curve t) := by
  rw [curve, curve, Complex.conj_tsum]
  congr 1; funext n
  rw [term, term, map_div₀, conj_wave, Complex.conj_ofReal]

theorem curve_one_sub (t : ℝ) : curve (1 - t) = conj (curve t) := by
  rw [sub_eq_neg_add, ← curve_neg]
  exact curve_add_one (-t)

end RiemannCurve
