import RiemannCurve.Theta
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Primitives of the theta functions

`Fᵢ(z) = ∑ sgnᵢ(n) (e^{π i μ z} - 1)/(π i μ)` (with `z` for `μ = 0`) is continuous on the closed
upper half-plane, vanishes at `0` and has derivative `θᵢ` in the open upper half-plane. -/
noncomputable section
namespace RiemannCurve
open Complex Set Metric
open scoped ComplexConjugate Real

/-- `∫₀^z e^{π i μ ζ} dζ`. -/
def expPrim (μ : ℝ) (z : ℂ) : ℂ :=
  if μ = 0 then z else (cexp (π * I * μ * z) - 1) / (π * I * μ)

theorem expPrim_zero (μ : ℝ) : expPrim μ 0 = 0 := by
  by_cases h : μ = 0 <;> simp [expPrim, h]

theorem hasDerivAt_expPrim (μ : ℝ) (z : ℂ) :
    HasDerivAt (expPrim μ) (cexp (π * I * μ * z)) z := by
  by_cases h : μ = 0
  · have e : expPrim μ = id := by funext w; simp [expPrim, h]
    rw [e]; simpa [h] using hasDerivAt_id z
  · have hc : (π : ℂ) * I * μ ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero, h]
    have e : expPrim μ = fun w => (cexp (π * I * μ * w) - 1) / (π * I * μ) := by
      funext w; simp [expPrim, h]
    rw [e]
    have h1 : HasDerivAt (fun w : ℂ => (π : ℂ) * I * μ * w) ((π : ℂ) * I * μ) z := by
      simpa using (hasDerivAt_id z).const_mul ((π : ℂ) * I * μ)
    have h2 := (h1.cexp.sub_const 1).div_const ((π : ℂ) * I * μ)
    rwa [mul_div_cancel_right₀ _ hc] at h2

theorem continuous_expPrim (μ : ℝ) : Continuous (expPrim μ) :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_expPrim μ z).continuousAt

theorem norm_exp_mu_le {μ : ℝ} (hμ : 0 ≤ μ) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖cexp (π * I * μ * z)‖ ≤ 1 := by
  rw [norm_exp, Real.exp_le_one_iff]
  simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
  nlinarith [Real.pi_pos, mul_nonneg hμ hz]

theorem norm_expPrim_le {μ : ℝ} (hμ : 0 < μ) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖expPrim μ z‖ ≤ 2 / (π * μ) := by
  simp only [expPrim, hμ.ne', if_false]
  rw [norm_div]
  have hden : ‖(π : ℂ) * I * μ‖ = π * μ := by
    rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg
      Real.pi_pos.le, Real.norm_of_nonneg hμ.le]
  rw [hden]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc ‖cexp (π * I * μ * z) - 1‖ ≤ ‖cexp (π * I * μ * z)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := by rw [norm_one]; gcongr; exact norm_exp_mu_le hμ.le hz
    _ = 2 := by norm_num

/-- A summable majorant for the terms of the primitives on `|z| ≤ R`. -/
def maj (R : ℝ) (n : ℤ) : ℝ := max R (8 / π) / max 1 ((n : ℝ) ^ 2)

theorem summable_maj (R : ℝ) : Summable (maj R) := by
  have h1 : Summable (fun n : ℤ => 1 / ((n : ℝ) ^ 2) + if n = 0 then 1 else 0) :=
    (Real.summable_one_div_int_pow.mpr one_lt_two).add
      (summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp at hn; simp [hn]))
  have h2 : Summable (fun n : ℤ => 1 / max 1 ((n : ℝ) ^ 2)) := by
    refine h1.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    by_cases hn : n = 0
    · simp [hn]
    · have hn' : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ |(n : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
        nlinarith [sq_abs (n : ℝ), abs_nonneg (n : ℝ)]
      simp only [hn, if_false, add_zero, max_eq_right hn', le_refl]
  exact (h2.mul_left (max R (8 / π))).congr (fun n => by simp only [maj]; ring)

theorem mu_eq_zero (i : Ix) (n : ℤ) (h : mu i n = 0) : n = 0 := by
  cases i
  · simp only [mu] at h
    have : ((n : ℝ) + 1 / 2) = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h
    have h2 : (2 * n + 1 : ℤ) = 0 := by
      have : ((2 * n + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast this
    omega
  · simp only [mu] at h; exact_mod_cast pow_eq_zero_iff two_ne_zero |>.mp h
  · simp only [mu] at h; exact_mod_cast pow_eq_zero_iff two_ne_zero |>.mp h

theorem four_mu_ge (i : Ix) (n : ℤ) : max 1 ((n : ℝ) ^ 2) ≤ 4 * mu i n ∨ mu i n = 0 := by
  cases i
  · left; simp only [mu]
    have h1 : (1 : ℝ) ≤ (2 * n + 1) ^ 2 := by
      have : (1 : ℤ) ≤ (2 * n + 1) ^ 2 := by
        nlinarith [sq_abs (2 * n + 1), Int.one_le_abs (show 2 * n + 1 ≠ 0 by omega),
          abs_nonneg (2 * n + 1)]
      exact_mod_cast this
    have h2 : (n : ℝ) ^ 2 ≤ (2 * n + 1) ^ 2 := by
      have : (n : ℤ) ^ 2 ≤ (2 * n + 1) ^ 2 := by nlinarith
      exact_mod_cast this
    refine max_le (by nlinarith) (by nlinarith)
  all_goals
    by_cases hn : n = 0
    · right; simp [mu, hn]
    · left; simp only [mu]
      have hn' : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ n ^ 2 := by nlinarith [Int.one_le_abs hn, sq_abs n]
        exact_mod_cast this
      exact max_le (by linarith) (by linarith)

theorem norm_term_le_maj (i : Ix) (n : ℤ) {R : ℝ} {z : ℂ} (hR : ‖z‖ ≤ R) (hz : 0 ≤ z.im) :
    ‖sgn i n * expPrim (mu i n) z‖ ≤ maj R n := by
  rw [norm_mul, norm_sgn, one_mul, maj]
  rcases four_mu_ge i n with h | h
  · rcases (mu_nonneg i n).eq_or_lt with h0 | h0
    · exact absurd h (by rw [← h0]; nlinarith [le_max_left (1 : ℝ) ((n : ℝ) ^ 2)])
    · refine (norm_expPrim_le h0 hz).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := le_max_right R (8 / π)
      have hp := Real.pi_pos
      calc 2 * max 1 ((n : ℝ) ^ 2) ≤ 2 * (4 * mu i n) := by gcongr
        _ = 8 / π * (π * mu i n) := by field_simp; ring
        _ ≤ max R (8 / π) * (π * mu i n) := by gcongr
  · have hn := mu_eq_zero i n h
    have e : expPrim (mu i n) z = z := by simp [expPrim, h]
    rw [e, hn, Int.cast_zero, zero_pow two_ne_zero, max_eq_left zero_le_one, div_one]
    exact hR.trans (le_max_left _ _)

/-- The primitive `Fᵢ` of `θᵢ`. -/
def thetaPrim (i : Ix) (z : ℂ) : ℂ := ∑' n : ℤ, sgn i n * expPrim (mu i n) z

theorem thetaPrim_zero (i : Ix) : thetaPrim i 0 = 0 := by
  simp [thetaPrim, expPrim_zero]

/-- The closed upper half-plane. -/
def closedUHP : Set ℂ := {z | 0 ≤ z.im}

theorem continuousOn_thetaPrim (i : Ix) : ContinuousOn (thetaPrim i) closedUHP := by
  refine continuousOn_of_locally_continuousOn (fun z _ => ⟨ball 0 (‖z‖ + 1), isOpen_ball,
    by simp, ?_⟩)
  refine continuousOn_tsum (fun n => ((continuous_expPrim _).const_smul (sgn i n)).continuousOn)
    (summable_maj (‖z‖ + 1)) (fun n w hw => ?_)
  have h1 : ‖w‖ ≤ ‖z‖ + 1 := by
    have := hw.2; rw [mem_ball, dist_zero_right] at this; exact this.le
  simpa using norm_term_le_maj i n h1 hw.1

theorem hasDerivAt_thetaPrim (i : Ix) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (thetaPrim i) (theta i z) z := by
  set U : Set ℂ := {w | 0 < w.im} ∩ ball 0 (‖z‖ + 1) with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_im).inter isOpen_ball
  have hzU : z ∈ U := ⟨hz, by simp⟩
  have hd : ∀ n : ℤ, DifferentiableOn ℂ (fun w => sgn i n * expPrim (mu i n) w) U :=
    fun n w _ => ((hasDerivAt_expPrim _ w).differentiableAt.const_mul _).differentiableWithinAt
  have hb : ∀ (n : ℤ) (w : ℂ), w ∈ U → ‖sgn i n * expPrim (mu i n) w‖ ≤ maj (‖z‖ + 1) n := by
    intro n w hw
    have h1 : ‖w‖ ≤ ‖z‖ + 1 := by
      have := hw.2; rw [mem_ball, dist_zero_right] at this; exact this.le
    exact norm_term_le_maj i n h1 hw.1.le
  have hdiff := differentiableOn_tsum_of_summable_norm (summable_maj _) hd hUo hb
  have hsum := hasSum_deriv_of_summable_norm (summable_maj _) hd hUo hb hzU
  have hderiv : ∀ n : ℤ, deriv (fun w => sgn i n * expPrim (mu i n) w) z = thetaTerm i n z :=
    fun n => ((hasDerivAt_expPrim _ z).const_mul _).deriv
  simp only [hderiv] at hsum
  have heq : deriv (thetaPrim i) z = theta i z := hsum.unique (hasSum_theta i hz)
  have hda : DifferentiableAt ℂ (thetaPrim i) z := (hdiff z hzU).differentiableAt (hUo.mem_nhds hzU)
  rw [← heq]; exact hda.hasDerivAt

end RiemannCurve
