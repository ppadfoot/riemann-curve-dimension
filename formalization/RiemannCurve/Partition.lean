import RiemannCurve.Parseval
import RiemannCurve.ShiftAverage

/-! Partitions with small sums of squared oscillations:
for `1/2 < θ < 3/4` and `0 < h ≤ 1`, `N` consecutive pieces of length `h`
with `∑ ρ_k² ≤ C (N h + 3) h^{2θ-1}`. -/
noncomputable section
namespace RiemannCurve
open Set MeasureTheory intervalIntegral

/-- Weighted Cauchy–Schwarz with one extra term. -/
theorem sq_sum_add_le {ι : Type*} (s : Finset ι) (x w : ι → ℝ) (y : ℝ)
    (hw : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, x i + y) ^ 2 ≤ (∑ i ∈ s, 1 / w i + 1) * (∑ i ∈ s, w i * x i ^ 2 + y ^ 2) := by
  set a := ∑ i ∈ s, 1 / w i
  set b := ∑ i ∈ s, w i * x i ^ 2
  have ha : 0 ≤ a := Finset.sum_nonneg (fun i hi => (one_div_pos.mpr (hw i hi)).le)
  have hb : 0 ≤ b := Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).le (sq_nonneg _))
  have cs : (∑ i ∈ s, x i) ^ 2 ≤ a * b := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (1 / w i))
      (fun i => Real.sqrt (w i) * x i)
    have e1 : ∀ i ∈ s, Real.sqrt (1 / w i) * (Real.sqrt (w i) * x i) = x i := by
      intro i hi
      rw [← mul_assoc, ← Real.sqrt_mul (one_div_pos.mpr (hw i hi)).le, one_div,
        inv_mul_cancel₀ (hw i hi).ne', Real.sqrt_one, one_mul]
    have e2 : ∀ i ∈ s, Real.sqrt (1 / w i) ^ 2 = 1 / w i :=
      fun i hi => Real.sq_sqrt (one_div_pos.mpr (hw i hi)).le
    have e3 : ∀ i ∈ s, (Real.sqrt (w i) * x i) ^ 2 = w i * x i ^ 2 :=
      fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi).le]
    rwa [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at this
  set P := ∑ i ∈ s, x i
  have key : 2 * (P * y) ≤ a * y ^ 2 + b := by
    have hpos : 0 ≤ a * y ^ 2 + b := by positivity
    have h2 : |2 * (P * y)| ^ 2 ≤ (a * y ^ 2 + b) ^ 2 := by
      rw [sq_abs]
      nlinarith [sq_nonneg (a * y ^ 2 - b), mul_le_mul_of_nonneg_right cs (sq_nonneg y)]
    exact (le_abs_self _).trans ((pow_le_pow_iff_left₀ (abs_nonneg _) hpos two_ne_zero).mp h2)
  nlinarith [key, cs]

theorem curve_holder : ∃ A : ℝ, 0 ≤ A ∧ ∀ x y, ‖curve x - curve y‖ ≤ A * |x - y| ^ (1/4 : ℝ) := by
  refine ⟨(2 * Real.pi) ^ (1/4 : ℝ) * 2 ^ (1 - 1/4 : ℝ) * ∑' n, freq n ^ ((1/4 : ℝ) - 1), ?_, ?_⟩
  · have : 0 ≤ ∑' n, freq n ^ ((1/4 : ℝ) - 1) :=
      tsum_nonneg (fun n => Real.rpow_nonneg (freq_pos n).le _)
    positivity
  · intro x y
    have := norm_curve_increment_le (θ := 1/4) (by norm_num) (by norm_num) y (x - y)
    simpa using this

theorem curve_l2 {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 3/4) : ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, 0 ≤ u →
    ∫ t in (0:ℝ)..1, ‖curve (t + u) - curve t‖ ^ 2 ≤ B * u ^ (2 * θ) := by
  refine ⟨(2 * Real.pi) ^ (2 * θ) * 4 ^ (1 - θ) * ∑' n, freq n ^ (2 * θ - 2), ?_, ?_⟩
  · have : 0 ≤ ∑' n, freq n ^ (2 * θ - 2) := tsum_nonneg (fun n => Real.rpow_nonneg (freq_pos n).le _)
    positivity
  · intro u hu
    simpa [abs_of_nonneg hu] using integral_increment_le h0 h1 u

theorem continuous_dyadicSq_shift {φ : ℝ → ℂ} (hφ : Continuous φ) (h : ℝ) (k j : ℕ) :
    Continuous (fun s : ℝ => dyadicSq φ (s - h + k * h) h j) := by
  unfold dyadicSq
  refine continuous_finsetSum _ (fun i _ => ?_)
  exact ((hφ.comp (by fun_prop)).sub (hφ.comp (by fun_prop))).norm.pow 2

/-- The partition theorem for the curve. -/
theorem curve_partition {θ : ℝ} (h1 : 1/2 < θ) (h2 : θ < 3/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ N : ℕ, ∃ s ∈ Icc 0 h, ∃ ρ : ℕ → ℝ,
      (∀ k, 0 ≤ ρ k) ∧
      (∀ k : ℕ, ∀ x ∈ Icc (s - h + k * h) (s - h + k * h + h),
        ‖curve x - curve (s - h + k * h)‖ ≤ ρ k) ∧
      ∑ k ∈ Finset.range N, ρ k ^ 2 ≤ C * (N * h + 3) * h ^ (2 * θ - 1) := by
  obtain ⟨A, hA, hol⟩ := curve_holder
  obtain ⟨B, hB, l2⟩ := curve_l2 (by linarith : 0 < θ) h2
  set δ : ℝ := (2 * θ - 1) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set q : ℝ := (2:ℝ) ^ (-δ) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set W₀ : ℝ := q / (1 - q)
  have hW₀ : 0 ≤ W₀ := div_nonneg hq0.le (by linarith)
  have geom : ∀ J : ℕ, ∑ j ∈ Finset.range J, q ^ (j + 1) ≤ W₀ := by
    intro J
    have e : ∑ j ∈ Finset.range J, q ^ (j + 1) = q * ∑ j ∈ Finset.range J, q ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    have g := geom_sum_mul q J
    have hqJ : 0 ≤ q ^ J := pow_nonneg hq0.le J
    rw [show W₀ = q / (1 - q) from rfl, le_div_iff₀ (by linarith), e]
    have e2 : q * (∑ j ∈ Finset.range J, q ^ j) * (1 - q) = q - q * q ^ J := by
      have e3 : q * (∑ j ∈ Finset.range J, q ^ j) * (1 - q)
          = -(q * ((∑ j ∈ Finset.range J, q ^ j) * (q - 1))) := by ring
      rw [e3, g]; ring
    rw [e2]; nlinarith [mul_nonneg hq0.le hqJ]
  refine ⟨(W₀ + 1) * (B * W₀ + 1), by positivity, ?_⟩
  intro h hh hh1 N
  -- choice of the depth
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < h ^ (2 * θ - 1) / (N * A ^ 2 + 1) by positivity)
    (show (2:ℝ) ^ (-(2 * (1/4 : ℝ))) < 1 from Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  set ρ : ℝ → ℕ → ℝ := fun s k => (∑ j ∈ Finset.range J,
      Real.sqrt (dyadicSq curve (s - h + k * h) h (j + 1))) + A * (h / 2 ^ J) ^ (1/4 : ℝ)
  set Φ : ℝ → ℝ := fun s => ∑ k ∈ Finset.range N, ρ s k ^ 2
  have rem : (N : ℝ) * (A * (h / 2 ^ J) ^ (1/4 : ℝ)) ^ 2 ≤ h ^ (2 * θ - 1) := by
    have e : (A * (h / 2 ^ J) ^ (1/4 : ℝ)) ^ 2 = A ^ 2 * (h / 2 ^ J) ^ (2 * (1/4 : ℝ)) := by
      rw [mul_pow, mul_comm (2:ℝ) (1/4), Real.rpow_mul (by positivity), Real.rpow_two]
    have h2J : (0:ℝ) < 2 ^ J := by positivity
    have hle : (h / 2 ^ J) ^ (2 * (1/4 : ℝ)) ≤ ((2:ℝ) ^ (-(2 * (1/4 : ℝ)))) ^ J := by
      calc (h / 2 ^ J) ^ (2 * (1/4 : ℝ)) ≤ (1 / 2 ^ J) ^ (2 * (1/4 : ℝ)) := by
            apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
            exact div_le_div_of_nonneg_right hh1 h2J.le
        _ = ((2:ℝ) ^ (-(2 * (1/4 : ℝ)))) ^ J := by
            rw [← Real.rpow_natCast ((2:ℝ) ^ (-(2 * (1/4 : ℝ)))) J, ← Real.rpow_mul (by norm_num),
              one_div, Real.inv_rpow h2J.le, ← Real.rpow_natCast (2:ℝ) J,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
            ring_nf
    rw [e]
    have hN : 0 ≤ (N : ℝ) * A ^ 2 := by positivity
    have hX : 0 ≤ (h / 2 ^ J) ^ (2 * (1/4 : ℝ)) := by positivity
    have := lt_of_le_of_lt hle hJ
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [this, hX]
  have cont : ContinuousOn Φ (Icc 0 h) := by
    refine Continuous.continuousOn ?_
    refine continuous_finsetSum _ (fun k _ => ?_)
    refine Continuous.pow ?_ 2
    refine (continuous_finsetSum _ (fun j _ => ?_)).add continuous_const
    exact (continuous_dyadicSq_shift continuous_curve h k (j + 1)).sqrt
  -- pointwise Cauchy–Schwarz
  have hw : ∀ j ∈ Finset.range J, (0:ℝ) < q ^ (-(j + 1 : ℤ)) := fun j _ => by positivity
  have pw : ∀ s, Φ s ≤ (W₀ + 1) * ∑ k ∈ Finset.range N,
      (∑ j ∈ Finset.range J, q ^ (-(j + 1 : ℤ)) * dyadicSq curve (s - h + k * h) h (j + 1)
        + (A * (h / 2 ^ J) ^ (1/4 : ℝ)) ^ 2) := by
    intro s
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    have := sq_sum_add_le (Finset.range J) (fun j => Real.sqrt (dyadicSq curve (s - h + k * h) h (j + 1)))
      (fun j => q ^ (-(j + 1 : ℤ))) (A * (h / 2 ^ J) ^ (1/4 : ℝ)) hw
    have e1 : ∑ j ∈ Finset.range J, 1 / q ^ (-(j + 1 : ℤ)) = ∑ j ∈ Finset.range J, q ^ (j + 1) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [zpow_neg, one_div, inv_inv]; norm_cast
    have e2 : ∀ j, (Real.sqrt (dyadicSq curve (s - h + k * h) h (j + 1))) ^ 2
        = dyadicSq curve (s - h + k * h) h (j + 1) := fun j => Real.sq_sqrt (dyadicSq_nonneg _ _ _ _)
    simp only [e2, e1] at this
    refine this.trans (mul_le_mul_of_nonneg_right (by linarith [geom J]) ?_)
    exact add_nonneg (Finset.sum_nonneg (fun j hj => mul_nonneg (hw j hj).le (dyadicSq_nonneg _ _ _ _)))
      (sq_nonneg _)
  -- integral bound
  set M : ℕ := ⌈(N : ℝ) * h⌉₊ + 2 with hM
  have hMle : (M : ℝ) ≤ N * h + 3 := by
    rw [hM]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ (N : ℝ) * h by positivity)]
  have hM1 : (1 : ℝ) ≤ M := by rw [hM]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈(N : ℝ) * h⌉₊]
  have avg : ∀ j : ℕ, ∫ s in (0:ℝ)..h, ∑ k ∈ Finset.range N, dyadicSq curve (s - h + k * h) h j
      ≤ M * B * h ^ (2 * θ) * ((2:ℝ) ^ j) ^ (1 - 2 * θ) := by
    intro j
    refine (integral_shift_dyadicSq continuous_curve curve_add_one hh hh1 j N).trans ?_
    have hl := l2 (h / 2 ^ j) (by positivity)
    calc (2:ℝ) ^ j * (M : ℝ) * ∫ t in (0:ℝ)..1, ‖curve (t + h / 2 ^ j) - curve t‖ ^ 2
        ≤ 2 ^ j * M * (B * (h / 2 ^ j) ^ (2 * θ)) := by
          apply mul_le_mul_of_nonneg_left hl (by positivity)
      _ = M * B * h ^ (2 * θ) * ((2:ℝ) ^ j) ^ (1 - 2 * θ) := by
          rw [Real.div_rpow hh.le (by positivity), Real.rpow_sub (by positivity), Real.rpow_one]
          field_simp
  have intΦ : ∫ s in (0:ℝ)..h, Φ s ≤ h * ((W₀ + 1) * (B * W₀ + 1) * (N * h + 3) * h ^ (2 * θ - 1)) := by
    have i1 : ∫ s in (0:ℝ)..h, Φ s ≤ ∫ s in (0:ℝ)..h, (W₀ + 1) * ∑ k ∈ Finset.range N,
        (∑ j ∈ Finset.range J, q ^ (-(j + 1 : ℤ)) * dyadicSq curve (s - h + k * h) h (j + 1)
          + (A * (h / 2 ^ J) ^ (1/4 : ℝ)) ^ 2) := by
      apply intervalIntegral.integral_mono_on hh.le (cont.intervalIntegrable_of_Icc hh.le)
      · refine Continuous.intervalIntegrable ?_ _ _
        refine continuous_const.mul (continuous_finsetSum _ (fun k _ => ?_))
        exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
          (continuous_dyadicSq_shift continuous_curve h k (j + 1)))).add continuous_const
      · exact fun s _ => pw s
    refine i1.trans ?_
    rw [intervalIntegral.integral_const_mul]
    have i2 : ∫ s in (0:ℝ)..h, ∑ k ∈ Finset.range N,
        (∑ j ∈ Finset.range J, q ^ (-(j + 1 : ℤ)) * dyadicSq curve (s - h + k * h) h (j + 1)
          + (A * (h / 2 ^ J) ^ (1/4 : ℝ)) ^ 2)
        = ∑ j ∈ Finset.range J, q ^ (-(j + 1 : ℤ)) *
            (∫ s in (0:ℝ)..h, ∑ k ∈ Finset.range N, dyadicSq curve (s - h + k * h) h (j + 1))
          + h * (N * (A * (h / 2 ^ J) ^ (1/4 : ℝ)) ^ 2) := by
      have pt : ∀ s, ∑ k ∈ Finset.range N,
          (∑ j ∈ Finset.range J, q ^ (-(j + 1 : ℤ)) * dyadicSq curve (s - h + k * h) h (j + 1)
            + (A * (h / 2 ^ J) ^ (1/4 : ℝ)) ^ 2)
          = ∑ j ∈ Finset.range J, q ^ (-(j + 1 : ℤ)) *
              ∑ k ∈ Finset.range N, dyadicSq curve (s - h + k * h) h (j + 1)
            + N * (A * (h / 2 ^ J) ^ (1/4 : ℝ)) ^ 2 := by
        intro s
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        congr 1
        exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
      have hsumJ : IntervalIntegrable (fun s => ∑ j ∈ Finset.range J, q ^ (-(j + 1 : ℤ)) *
          ∑ k ∈ Finset.range N, dyadicSq curve (s - h + k * h) h (j + 1)) volume 0 h :=
        (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_finsetSum _ fun k _ =>
          continuous_dyadicSq_shift continuous_curve h k (j + 1))).intervalIntegrable _ _
      have hJ' : ∀ j ∈ Finset.range J, IntervalIntegrable (fun s => q ^ (-(j + 1 : ℤ)) *
          ∑ k ∈ Finset.range N, dyadicSq curve (s - h + k * h) h (j + 1)) volume 0 h :=
        fun j _ => (continuous_const.mul (continuous_finsetSum _ fun k _ =>
          continuous_dyadicSq_shift continuous_curve h k (j + 1))).intervalIntegrable _ _
      simp_rw [pt]
      rw [intervalIntegral.integral_add hsumJ intervalIntegrable_const,
        intervalIntegral.integral_finsetSum hJ', intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => intervalIntegral.integral_const_mul _ _)
    rw [i2]
    have i3 : ∑ j ∈ Finset.range J, q ^ (-(j + 1 : ℤ)) *
        ∫ s in (0:ℝ)..h, ∑ k ∈ Finset.range N, dyadicSq curve (s - h + k * h) h (j + 1)
        ≤ M * B * h ^ (2 * θ) * W₀ := by
      calc _ ≤ ∑ j ∈ Finset.range J, q ^ (-(j + 1 : ℤ)) *
              (M * B * h ^ (2 * θ) * ((2:ℝ) ^ (j + 1)) ^ (1 - 2 * θ)) :=
            Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (avg (j + 1)) (hw j hj).le)
        _ = M * B * h ^ (2 * θ) * ∑ j ∈ Finset.range J, q ^ (j + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            have e : q ^ (-(j + 1 : ℤ)) * ((2:ℝ) ^ (j + 1)) ^ (1 - 2 * θ) = q ^ (j + 1) := by
              rw [hq, ← Real.rpow_intCast, ← Real.rpow_natCast (2:ℝ) (j + 1), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]
              congr 1; rw [hδ]; push_cast; ring
            rw [← e]; ring
        _ ≤ M * B * h ^ (2 * θ) * W₀ := mul_le_mul_of_nonneg_left (geom J) (by positivity)
    have hh2 : h ^ (2 * θ) = h * h ^ (2 * θ - 1) := by
      rw [← Real.rpow_one_add' hh.le (by linarith)]; ring_nf
    have hpos : 0 ≤ h ^ (2 * θ - 1) := by positivity
    calc (W₀ + 1) * (∑ j ∈ Finset.range J, q ^ (-(j + 1 : ℤ)) *
            (∫ s in (0:ℝ)..h, ∑ k ∈ Finset.range N, dyadicSq curve (s - h + k * h) h (j + 1))
          + h * (N * (A * (h / 2 ^ J) ^ (1/4 : ℝ)) ^ 2))
        ≤ (W₀ + 1) * (M * B * h ^ (2 * θ) * W₀ + h * h ^ (2 * θ - 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add i3 (mul_le_mul_of_nonneg_left rem hh.le)
      _ ≤ _ := by
          rw [hh2]
          have : (M : ℝ) * B * W₀ + 1 ≤ (B * W₀ + 1) * (N * h + 3) := by
            nlinarith [mul_le_mul_of_nonneg_left hMle (mul_nonneg hB hW₀),
              show (0:ℝ) ≤ N * h by positivity]
          nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ (W₀ + 1) * (h * h ^ (2 * θ - 1)) by positivity)]
  obtain ⟨s, hs, hΦ⟩ := exists_le_of_integral_le hh cont intΦ
  refine ⟨s, hs, ρ s, fun k => by positivity, ?_, ?_⟩
  · intro k x hx
    exact chain hA (by norm_num) hol J (s - h + k * h) h hh.le x hx
  · exact hΦ

end RiemannCurve
