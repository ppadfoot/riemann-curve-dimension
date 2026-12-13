import RiemannCurve.CuspBound
import RiemannCurve.Words
import RiemannCurve.Curve

/-! # Lemma 9.1

If `0 < p/q < 1` is reduced with `p, q` odd and `q ≥ 3`, then
`|R((p/q + h)/2) - R(p/(2q))| ≤ C q^{-3}` for `0 ≤ h ≤ q^{-3}`. -/
noncomputable section
namespace RiemannCurve
open Complex Set
open scoped ComplexConjugate Real

/-! ## Equation (2.1): `F₃(x) = x + (2/(π i)) (R(x/2) - R(0))` -/

theorem freq_cast (m : ℕ) : mu .three ((m : ℤ) + 1) = freq m := by
  simp [mu, freq]

theorem freq_cast_neg (m : ℕ) : mu .three (-((m : ℤ) + 1)) = freq m := by
  simp [mu, freq]; ring

theorem term_sub_zero (m : ℕ) (x : ℝ) :
    term m (x / 2) - term m 0 = (cexp (π * I * (freq m : ℂ) * x) - 1) / (freq m : ℂ) := by
  simp only [term, wave]
  rw [← sub_div]
  congr 2
  · congr 1; push_cast; ring
  · simp

theorem expPrim_freq (m : ℕ) (x : ℝ) :
    expPrim (freq m) x = (term m (x / 2) - term m 0) / (π * I) := by
  have hf : (freq m : ℂ) ≠ 0 := ofReal_ne_zero.mpr (freq_pos m).ne'
  have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
  rw [term_sub_zero, expPrim, if_neg (freq_pos m).ne']
  field_simp

theorem thetaPrim_three_real (x : ℝ) :
    thetaPrim .three x = x + 2 / (π * I) * (curve (x / 2) - curve 0) := by
  set f : ℤ → ℂ := fun n => sgn .three n * expPrim (mu .three n) x with hf
  have hS := ((hasSum_curve (x / 2)).sub (hasSum_curve 0)).div_const (π * I)
  have h1 : HasSum (fun m : ℕ => f ((m : ℤ) + 1)) ((curve (x / 2) - curve 0) / (π * I)) := by
    refine hS.congr_fun (fun m => ?_)
    simp only [hf, sgn, one_mul, freq_cast, expPrim_freq]
  have h2 : HasSum (fun m : ℕ => f (-((m : ℤ) + 1))) ((curve (x / 2) - curve 0) / (π * I)) := by
    refine hS.congr_fun (fun m => ?_)
    simp only [hf, sgn, one_mul, freq_cast_neg, expPrim_freq]
  have h := h1.of_add_one_of_neg_add_one h2
  have hf0 : f 0 = x := by simp [hf, sgn, mu, expPrim]
  rw [hf0] at h
  rw [thetaPrim, h.tsum_eq]
  ring

theorem curve_half_sub (x : ℝ) : curve (x / 2) - curve 0 = π * I / 2 * (thetaPrim .three x - x) := by
  rw [thetaPrim_three_real]
  have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
  field_simp
  ring

theorem wPrim_three_zero (z : ℂ) : wPrim .three 0 z = thetaPrim .three z := by
  have hw : wt 0 z = 1 := by simp [wt]
  have hQ : ∀ μ, termQ 0 μ z = 0 := by
    intro μ
    have hc : corrIntegrand 0 μ = fun _ => 0 := by funext ζ; simp [corrIntegrand, wt']
    simp [termQ, hc, wedgeIntegral]
  simp [wPrim, hw, hQ]

/-! ## The lemma -/

theorem lemma_odd : ∃ C : ℝ, 0 ≤ C ∧ ∀ p q : ℕ, Odd p → Odd q → 3 ≤ q → p < q →
    Nat.Coprime p q → ∀ h : ℝ, 0 ≤ h → h ≤ 1 / (q : ℝ) ^ 3 →
    ‖curve (((p : ℝ) / q + h) / 2) - curve ((p : ℝ) / q / 2)‖ ≤ C / (q : ℝ) ^ 3 := by
  obtain ⟨Cc, hCc, hcusp⟩ := cusp
  refine ⟨π / 2 * (3 * Cc + 1), by positivity, ?_⟩
  intro p q hp hq hq3 hpq hcop h h0 h1
  obtain ⟨u, hd, hne, hev, hR, hQ⟩ := exists_word p q hp.pos hpq hcop true
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hqpos : (0 : ℝ) < q := by linarith
  have hdet : (mA u : ℝ) * q - p * mB u = 1 := by
    have := det_eq u
    rw [(hev.mpr rfl).neg_one_pow, hR, hQ] at this
    exact_mod_cast this
  have hBq : (mB u : ℝ) ≤ q := by
    have := (mB_le_mQ hd hne).1; rw [hQ] at this; exact_mod_cast this
  have hB0 : (0 : ℝ) ≤ mB u := Nat.cast_nonneg _
  have hq3' : (0 : ℝ) < (q : ℝ) ^ 3 := by positivity
  -- the parameter `t` with `b_u(t) = p/q + h`
  have hqqh : (q : ℝ) ^ 2 * h ≤ 1 / q := by
    have : (q : ℝ) ^ 2 * h ≤ (q : ℝ) ^ 2 * (1 / (q : ℝ) ^ 3) := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc (q : ℝ) ^ 2 * h ≤ (q : ℝ) ^ 2 * (1 / (q : ℝ) ^ 3) := this
      _ = 1 / q := by field_simp
  have hqBh : (q : ℝ) * mB u * h ≤ 1 / 3 := by
    have : (q : ℝ) * mB u * h ≤ (q : ℝ) ^ 2 * h := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBq hqpos.le) h0
    have h13 : 1 / (q : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hqR
    linarith
  have hden : 2 / 3 ≤ 1 - q * mB u * h := by linarith
  set t : ℝ := (q : ℝ) ^ 2 * h / (1 - q * mB u * h) with htdef
  have ht0 : 0 ≤ t := div_nonneg (by positivity) (by linarith)
  have hkey : t * (1 - q * mB u * h) = q ^ 2 * h := by
    rw [htdef, div_mul_cancel₀ _ (by linarith)]
  have ht2 : t ≤ 2 / q := by
    have : t ≤ (q : ℝ) ^ 2 * h * (3 / 2) := by
      rw [htdef, div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg (sq_nonneg (q : ℝ)) h0]
    have h32 : (q : ℝ) ^ 2 * h * (3 / 2) ≤ 2 / q := by
      have : (1 / (q : ℝ)) * (3 / 2) ≤ 2 / q := by rw [div_mul_eq_mul_div, one_mul]; gcongr; norm_num
      nlinarith
    linarith
  have ht1 : t ≤ 1 := ht2.trans (by rw [div_le_one hqpos]; linarith)
  have hbt : bword u t = p / q + h := by
    rw [bword_eq hd ht0, hR, hQ]
    have hd' : (0 : ℝ) < mB u * t + q := by positivity
    rw [div_eq_iff hd'.ne']
    field_simp
    nlinarith [hdet, hkey]
  have hb0 : bword u 0 = p / q := by rw [bword_zero hd, hR, hQ]
  -- the cylinder estimate
  have hcyl := cylinder_norm u hd .three (y := 0) ⟨le_rfl, zero_le_one⟩ (t := t) ⟨ht0, ht1⟩
  rw [idxW_three (by rw [hR]; exact hp) (by rw [hQ]; exact hq), scaleW_eq hd le_rfl, hR, hQ,
    hbt, hb0] at hcyl
  simp only [mul_zero, add_zero] at hcyl
  have hpar := parW_par hd (y := 0) ⟨le_rfl, zero_le_one⟩
  have hc := hcusp hpar ⟨ht0, ht1⟩
  have hF : ‖thetaPrim .three ((p / q + h : ℝ) : ℂ) - thetaPrim .three ((p / q : ℝ) : ℂ)‖
      ≤ 3 * Cc / (q : ℝ) ^ 3 := by
    rw [← wPrim_three_zero, ← wPrim_three_zero, hcyl]
    have htp : t ^ (3 / 2 : ℝ) ≤ (2 / q) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow ht0 ht2 (by norm_num)
    have hq32 : (q : ℝ) ^ (-(3 / 2 : ℝ)) * (2 / q) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) / (q : ℝ) ^ 3 := by
      rw [Real.div_rpow (by norm_num) hqpos.le, Real.rpow_neg hqpos.le]
      have : (q : ℝ) ^ (3 / 2 : ℝ) * (q : ℝ) ^ (3 / 2 : ℝ) = (q : ℝ) ^ 3 := by
        rw [← Real.rpow_add hqpos]; norm_num
      field_simp
      rw [← this]; ring
    have h3 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
      have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (3 / 2 : ℝ)]
    calc (q : ℝ) ^ (-(3 / 2 : ℝ)) * ‖wPrim .four (parW u 0) (t : ℂ)‖
        ≤ (q : ℝ) ^ (-(3 / 2 : ℝ)) * (Cc * (2 / q) ^ (3 / 2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hc.trans (mul_le_mul_of_nonneg_left htp hCc)
      _ = Cc * ((2 : ℝ) ^ (3 / 2 : ℝ) / (q : ℝ) ^ 3) := by rw [← hq32]; ring
      _ ≤ Cc * (3 / (q : ℝ) ^ 3) := by gcongr
      _ = 3 * Cc / (q : ℝ) ^ 3 := by ring
  -- back to the curve
  have e1 := curve_half_sub ((p : ℝ) / q + h)
  have e0 := curve_half_sub ((p : ℝ) / q)
  have ediff : curve (((p : ℝ) / q + h) / 2) - curve ((p : ℝ) / q / 2)
      = π * I / 2 * ((thetaPrim .three ((p / q + h : ℝ) : ℂ) - thetaPrim .three ((p / q : ℝ) : ℂ))
        - (h : ℂ)) := by
    have : curve (((p : ℝ) / q + h) / 2) - curve ((p : ℝ) / q / 2)
        = (curve (((p : ℝ) / q + h) / 2) - curve 0) - (curve ((p : ℝ) / q / 2) - curve 0) := by ring
    rw [this, e1, e0]; push_cast; ring
  rw [ediff, norm_mul]
  have hn : ‖(π : ℂ) * I / 2‖ = π / 2 := by
    rw [norm_div, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le]; norm_num
  rw [hn]
  have hh : ‖(h : ℂ)‖ ≤ 1 / (q : ℝ) ^ 3 := by rw [norm_real, Real.norm_of_nonneg h0]; exact h1
  calc π / 2 * ‖thetaPrim .three ((p / q + h : ℝ) : ℂ) - thetaPrim .three ((p / q : ℝ) : ℂ) - (h : ℂ)‖
      ≤ π / 2 * (3 * Cc / (q : ℝ) ^ 3 + 1 / (q : ℝ) ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (norm_sub_le _ _).trans (add_le_add hF hh)
    _ = π / 2 * (3 * Cc + 1) / (q : ℝ) ^ 3 := by ring

end RiemannCurve
