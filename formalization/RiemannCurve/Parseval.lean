import RiemannCurve.Holder
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Parseval's identity for an increment of the curve and the resulting
`L²` bound `∫₀¹ |R(t+u)-R(t)|² dt ≤ C u^{2θ}` for `θ < 3/4`. -/
noncomputable section
namespace RiemannCurve
open Complex Real MeasureTheory Set
open scoped ComplexConjugate

/-- Coefficients of the increment `R(t+u) - R(t)` in the waves `e((n+1)² t)`. -/
def incCoeff (u : ℝ) (n : ℕ) : ℂ := (wave (freq n) u - 1) / (freq n : ℂ)

theorem increment_eq (t u : ℝ) :
    curve (t + u) - curve t = ∑' n, incCoeff u n * wave (freq n) t := by
  rw [curve, curve, ← (summable_term _).tsum_sub (summable_term _)]
  congr 1; funext n
  have hf : (freq n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (freq_pos n).ne'
  rw [term, term, incCoeff, wave_add]; field_simp

theorem norm_incCoeff (u : ℝ) (n : ℕ) : ‖incCoeff u n‖ = ‖wave (freq n) u - 1‖ / freq n := by
  rw [incCoeff, norm_div, Complex.norm_real, Real.norm_of_nonneg (freq_pos n).le]

theorem norm_incCoeff_le (u : ℝ) (n : ℕ) : ‖incCoeff u n‖ ≤ 2 * (1 / freq n) := by
  rw [norm_incCoeff, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right ((norm_wave_sub_one_le _ _).trans (min_le_right _ _))
    (freq_pos n).le

theorem summable_norm_incCoeff (u : ℝ) : Summable (fun n => ‖incCoeff u n‖) :=
  (summable_inv_freq.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_incCoeff_le u)

theorem wave_mul_conj (m n : ℕ) (t : ℝ) :
    wave (freq m) t * conj (wave (freq n) t) =
      Complex.exp ((2 * π * I * ((freq m - freq n : ℝ) : ℂ)) * t) := by
  rw [conj_wave, wave, wave, ← Complex.exp_add]; congr 1; push_cast; ring

theorem freq_sub_int (m n : ℕ) :
    (freq m - freq n : ℝ) = (((m + 1 : ℕ) : ℤ) ^ 2 - ((n + 1 : ℕ) : ℤ) ^ 2 : ℤ) := by
  simp [freq]

theorem integral_wave_mul_conj (m n : ℕ) :
    ∫ t in (0:ℝ)..1, wave (freq m) t * conj (wave (freq n) t) = if m = n then 1 else 0 := by
  simp_rw [wave_mul_conj]
  split_ifs with h
  · subst h; simp
  · set k : ℤ := ((m + 1 : ℕ) : ℤ) ^ 2 - ((n + 1 : ℕ) : ℤ) ^ 2 with hk
    have hk0 : k ≠ 0 := by
      intro h0
      apply h
      have : ((m + 1 : ℕ) : ℤ) ^ 2 = ((n + 1 : ℕ) : ℤ) ^ 2 := by omega
      have := (sq_eq_sq₀ (by positivity) (by positivity)).mp this
      omega
    have hk0' : (((k : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hk0
    have hc : (2 * π * I * ((freq m - freq n : ℝ) : ℂ)) ≠ 0 := by
      rw [freq_sub_int, ← hk]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hk0'
    rw [integral_exp_mul_complex hc]
    have e1 : Complex.exp ((2 * π * I * ((freq m - freq n : ℝ) : ℂ)) * ((1:ℝ) : ℂ)) = 1 := by
      rw [freq_sub_int, ← hk]
      have := Complex.exp_int_mul_two_pi_mul_I k
      rw [← this]; congr 1; push_cast; ring
    rw [e1]; simp

set_option maxHeartbeats 1000000 in
/-- Parseval's identity for the increment. -/
theorem integral_norm_sq_increment (u : ℝ) :
    ∫ t in (0:ℝ)..1, ‖curve (t + u) - curve t‖ ^ 2 = ∑' n, ‖incCoeff u n‖ ^ 2 := by
  set c := incCoeff u
  have hc := summable_norm_incCoeff u
  -- pointwise expansion as a double series
  let F : ℕ × ℕ → ℝ → ℂ := fun p t => (c p.1 * wave (freq p.1) t) * conj (c p.2 * wave (freq p.2) t)
  have hnormw : ∀ (m : ℕ) (t : ℝ), ‖c m * wave (freq m) t‖ = ‖c m‖ := by
    intro m t; rw [norm_mul, norm_wave, mul_one]
  have hnormc : ∀ (m : ℕ) (t : ℝ), ‖conj (c m * wave (freq m) t)‖ = ‖c m‖ := by
    intro m t; rw [RCLike.norm_conj, hnormw]
  have pt : ∀ t, ((‖curve (t + u) - curve t‖ ^ 2 : ℝ) : ℂ) = ∑' p, F p t := by
    intro t
    have s1 : Summable fun m => ‖c m * wave (freq m) t‖ := by simpa only [hnormw] using hc
    have s2 : Summable fun m => ‖conj (c m * wave (freq m) t)‖ := by simpa only [hnormc] using hc
    rw [Complex.ofReal_pow, ← Complex.mul_conj', increment_eq, Complex.conj_tsum,
      tsum_mul_tsum_of_summable_norm s1 s2]
  have cont : ∀ p, Continuous (F p) := by
    intro p
    have h1 := (continuous_wave (freq p.1)).const_smul (c p.1)
    have h2 := (continuous_wave (freq p.2)).const_smul (c p.2)
    exact (h1.mul (Complex.continuous_conj.comp h2))
  have bound : ∀ p t, ‖F p t‖ = ‖c p.1‖ * ‖c p.2‖ := by
    intro p t; simp only [F, norm_mul, hnormw, RCLike.norm_conj]
  have hprod : Summable fun p : ℕ × ℕ => ‖c p.1‖ * ‖c p.2‖ := hc.mul_of_nonneg hc
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have int_eq : ∀ p, ∫ t in (0:ℝ)..1, F p t = c p.1 * conj (c p.2) * (if p.1 = p.2 then 1 else 0) := by
    intro p
    have : ∀ t, F p t = (c p.1 * conj (c p.2)) * (wave (freq p.1) t * conj (wave (freq p.2) t)) := by
      intro t; simp only [F, map_mul]; ring
    simp_rw [this, intervalIntegral.integral_const_mul, integral_wave_mul_conj]
  -- interchange
  have key : ∫ t in (0:ℝ)..1, ((‖curve (t + u) - curve t‖ ^ 2 : ℝ) : ℂ)
      = ∑' p : ℕ × ℕ, c p.1 * conj (c p.2) * (if p.1 = p.2 then 1 else 0) := by
    simp_rw [pt, intervalIntegral.integral_of_le zero_le_one]
    rw [← integral_tsum_of_summable_integral_norm]
    · congr 1; funext p
      rw [← int_eq p, intervalIntegral.integral_of_le zero_le_one]
    · intro p
      exact (cont p).integrableOn_Ioc
    · refine hprod.congr (fun p => ?_)
      simp_rw [bound]
      rw [integral_const]; simp
  have diag : ∑' p : ℕ × ℕ, c p.1 * conj (c p.2) * (if p.1 = p.2 then 1 else 0)
      = ∑' m, ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
    have inj : Function.Injective (fun m : ℕ => (m, m)) := fun a b h => by simpa using h
    rw [← inj.tsum_eq]
    · congr 1; funext m; simp [RCLike.mul_conj]
    · intro p hp
      by_cases h : p.1 = p.2
      · exact ⟨p.1, by ext <;> simp [h]⟩
      · exact absurd (by simp [h]) hp
  have real : ∫ t in (0:ℝ)..1, ‖curve (t + u) - curve t‖ ^ 2 = ∑' m, ‖c m‖ ^ 2 := by
    have := key.trans diag
    rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_tsum] at this
    exact_mod_cast this
  exact real

/-- The `L²` modulus of the curve: for `0 < θ < 3/4`. -/
theorem integral_increment_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 3/4) (u : ℝ) :
    ∫ t in (0:ℝ)..1, ‖curve (t + u) - curve t‖ ^ 2 ≤
      ((2 * π) ^ (2 * θ) * 4 ^ (1 - θ) * ∑' n, freq n ^ (2 * θ - 2)) * |u| ^ (2 * θ) := by
  rw [integral_norm_sq_increment]
  have hs := summable_freq_rpow (p := 2 * θ - 2) (by linarith)
  have hb : ∀ n, ‖incCoeff u n‖ ^ 2 ≤ (2 * π) ^ (2 * θ) * 4 ^ (1 - θ) * |u| ^ (2 * θ) *
      freq n ^ (2 * θ - 2) := by
    intro n
    have hf := freq_pos n
    have h2 : ‖incCoeff u n‖ ^ 2 ≤ min ((2 * π * |u|) ^ 2) (4 / freq n ^ 2) := by
      rw [norm_incCoeff, div_pow]
      have hw := norm_wave_sub_one_le (freq n) u
      rw [abs_of_pos hf] at hw
      refine le_min ?_ ?_
      · rw [div_le_iff₀ (by positivity)]
        have := (pow_le_pow_left₀ (norm_nonneg _) (hw.trans (min_le_left _ _)) 2)
        nlinarith [this]
      · apply div_le_div_of_nonneg_right _ (by positivity)
        have := pow_le_pow_left₀ (norm_nonneg _) (hw.trans (min_le_right _ _)) 2
        norm_num at this ⊢; linarith
    refine h2.trans ((min_le_rpow_mul_rpow (by positivity) (by positivity) h0.le
      (by linarith : θ ≤ 1)).trans (le_of_eq ?_))
    rw [show (2 * π * |u|) ^ 2 = ((2 * π) ^ 2) * |u| ^ 2 by ring,
      Real.mul_rpow (by positivity) (by positivity), Real.div_rpow (by norm_num) (by positivity)]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (|u|), ← Real.rpow_natCast (freq n),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (abs_nonneg u), ← Real.rpow_mul hf.le,
      show (4:ℝ) = 2 ^ (2:ℝ) by norm_num]
    rw [div_eq_mul_inv, ← Real.rpow_neg hf.le, ← Real.rpow_mul (by norm_num)]
    have e : freq n ^ (-(((2:ℕ):ℝ) * (1 - θ))) = freq n ^ (2 * θ - 2) := by
      congr 1; push_cast; ring
    rw [e]; push_cast; ring_nf
  have hsum : Summable fun n => (2 * π) ^ (2 * θ) * 4 ^ (1 - θ) * |u| ^ (2 * θ) *
      freq n ^ (2 * θ - 2) := hs.mul_left _
  calc ∑' n, ‖incCoeff u n‖ ^ 2
      ≤ ∑' n, (2 * π) ^ (2 * θ) * 4 ^ (1 - θ) * |u| ^ (2 * θ) * freq n ^ (2 * θ - 2) :=
        Summable.tsum_le_tsum hb (hsum.of_nonneg_of_le (fun _ => by positivity) hb) hsum
    _ = _ := by rw [tsum_mul_left]; ring

end RiemannCurve
