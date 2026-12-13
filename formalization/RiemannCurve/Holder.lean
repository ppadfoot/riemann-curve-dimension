import RiemannCurve.Curve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Elementary increment bounds for the waves and a Hölder bound for the curve. -/
noncomputable section
namespace RiemannCurve
open Complex Real

/-- `min a b ≤ a^θ b^(1-θ)` for nonnegative `a, b` and `0 ≤ θ ≤ 1`. -/
theorem min_le_rpow_mul_rpow {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    min a b ≤ a ^ θ * b ^ (1 - θ) := by
  have hm : 0 ≤ min a b := le_min ha hb
  rcases hm.eq_or_lt with h | h
  · rw [← h]; positivity
  · calc min a b = (min a b) ^ θ * (min a b) ^ (1 - θ) := by
          rw [← Real.rpow_add h]; simp
      _ ≤ a ^ θ * b ^ (1 - θ) := by
          apply mul_le_mul (Real.rpow_le_rpow hm (min_le_left _ _) h0)
            (Real.rpow_le_rpow hm (min_le_right _ _) (by linarith)) (by positivity) (by positivity)

theorem wave_add (m t u : ℝ) : wave m (t + u) = wave m t * wave m u := by
  rw [wave, wave, wave, ← Complex.exp_add]; congr 1; push_cast; ring

theorem norm_wave_sub_one_le (m u : ℝ) : ‖wave m u - 1‖ ≤ min (2 * π * |m| * |u|) 2 := by
  refine le_min ?_ ?_
  · have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * m * u)
    have e : wave m u = Complex.exp (Complex.I * ((2 * π * m * u : ℝ) : ℂ)) := by
      rw [wave, mul_comm]
    rw [e]; refine h.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]
  · calc ‖wave m u - 1‖ ≤ ‖wave m u‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_wave, norm_one]; norm_num

theorem norm_wave_increment (m t u : ℝ) :
    ‖wave m (t + u) - wave m t‖ = ‖wave m u - 1‖ := by
  rw [wave_add, ← mul_sub_one, norm_mul, norm_wave, one_mul]

/-- The `θ`-Hölder bound for one term of the series, `0 ≤ θ ≤ 1`. -/
theorem norm_term_increment_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (n : ℕ) (t u : ℝ) :
    ‖term n (t + u) - term n t‖ ≤ (2 * π) ^ θ * 2 ^ (1 - θ) * |u| ^ θ * freq n ^ (θ - 1) := by
  have hf := freq_pos n
  have e : term n (t + u) - term n t = (wave (freq n) (t + u) - wave (freq n) t) / (freq n : ℂ) := by
    rw [term, term, sub_div]
  rw [e, norm_div, norm_wave_increment, Complex.norm_real, Real.norm_of_nonneg hf.le]
  have hb := (norm_wave_sub_one_le (freq n) u).trans
    (min_le_rpow_mul_rpow (by positivity) (by norm_num) h0 h1)
  rw [abs_of_pos hf] at hb
  rw [div_le_iff₀ hf]
  refine hb.trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (abs_nonneg u), Real.mul_rpow (by positivity) hf.le,
    Real.rpow_sub hf, Real.rpow_one]
  field_simp

theorem summable_freq_rpow {p : ℝ} (hp : p < -1/2) : Summable (fun n : ℕ => freq n ^ p) := by
  have h : Summable (fun n : ℕ => ((n : ℝ)) ^ (2 * p)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have := (summable_nat_add_iff 1).mpr h
  refine this.congr (fun n => ?_)
  simp only [freq]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  push_cast; ring_nf

/-- The curve is `θ`-Hölder for every `0 ≤ θ < 1/2`. -/
theorem norm_curve_increment_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1/2) (t u : ℝ) :
    ‖curve (t + u) - curve t‖ ≤
      ((2 * π) ^ θ * 2 ^ (1 - θ) * ∑' n, freq n ^ (θ - 1)) * |u| ^ θ := by
  have hs := summable_freq_rpow (p := θ - 1) (by linarith)
  have e : curve (t + u) - curve t = ∑' n, (term n (t + u) - term n t) := by
    rw [curve, curve, ← (summable_term _).tsum_sub (summable_term _)]
  rw [e]
  have hb : ∀ n, ‖term n (t + u) - term n t‖ ≤
      (2 * π) ^ θ * 2 ^ (1 - θ) * |u| ^ θ * freq n ^ (θ - 1) :=
    fun n => norm_term_increment_le h0 (by linarith) n t u
  have hsum : Summable (fun n => (2 * π) ^ θ * 2 ^ (1 - θ) * |u| ^ θ * freq n ^ (θ - 1)) :=
    hs.mul_left _
  calc ‖∑' n, (term n (t + u) - term n t)‖
      ≤ ∑' n, (2 * π) ^ θ * 2 ^ (1 - θ) * |u| ^ θ * freq n ^ (θ - 1) :=
        tsum_of_norm_bounded hsum.hasSum hb
    _ = _ := by rw [tsum_mul_left]; ring

end RiemannCurve
