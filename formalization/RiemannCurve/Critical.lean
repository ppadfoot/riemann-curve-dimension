import RiemannCurve.CriticalCore
import RiemannCurve.Reduction

/-! # The critical Hausdorff measures vanish (§8)

From `Critical F3r (Icc 0 1)` and the identity
`R(x/2) - R(0) = (πi/2)(F₃(x) - x)` we obtain criticality of every bounded interval for the
curve, by the symmetries `R(-t) = conj R(t)`, `R(t + k) = R(t)`; adding a Lipschitz map and
passing to graphs and scalar projections preserves criticality.  This proves
`CriticalInput`, and Theorem A reduces to `LowerInput`. -/
noncomputable section
namespace RiemannCurve
open Set MeasureTheory Complex Metric
open scoped ENNReal NNReal ComplexConjugate Real

/-- `x ↦ R(x/2)`. -/
def hcurve (x : ℝ) : ℂ := curve (x / 2)

theorem critical_h01 : Critical hcurve (Icc 0 1) := by
  refine critical_F3.of_dist_le (c := π / 2) (K := π / 2) (by positivity) (by positivity)
    fun a b => ?_
  have ha := curve_half_sub a
  have hb := curve_half_sub b
  have e : hcurve a - hcurve b =
      π * I / 2 * ((F3r a - F3r b) - ((a : ℂ) - b)) := by
    unfold hcurve F3r
    linear_combination ha - hb
  rw [dist_eq_norm, dist_eq_norm, Real.dist_eq, e, norm_mul]
  have h1 : ‖(π : ℂ) * I / 2‖ = π / 2 := by
    rw [norm_div, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  have h2 : ‖((a : ℂ) - b)‖ = |a - b| := by
    rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [h1]
  calc π / 2 * ‖F3r a - F3r b - ((a : ℂ) - b)‖ ≤ π / 2 * (‖F3r a - F3r b‖ + |a - b|) := by
        gcongr; rw [← h2]; exact norm_sub_le _ _
    _ = _ := by ring

theorem critical_h11 : Critical hcurve (Icc (-1) 1) := by
  have hneg : Critical hcurve (Icc (-1) 0) := by
    refine (critical_h01.reparam (lam := 1) one_pos (fun x => -x) (fun a b => ?_)
      (fun a b => ?_)).mono ?_
    · rw [one_mul, dist_neg_neg]
    · have : ∀ x, hcurve x = conj (hcurve (-x)) := fun x => by
        unfold hcurve; rw [neg_div, curve_neg, Complex.conj_conj]
      rw [this a, this b, dist_conj_conj]
    · intro x hx; simp only [mem_preimage, mem_Icc] at hx ⊢; constructor <;> linarith [hx.1, hx.2]
  refine (hneg.union critical_h01).mono ?_
  intro x hx
  rcases le_total x 0 with h | h
  exacts [Or.inl ⟨hx.1, h⟩, Or.inr ⟨h, hx.2⟩]

theorem critical_h_shift (k : ℤ) : Critical hcurve (Icc (2 * k - 1) (2 * k + 1)) := by
  refine (critical_h11.reparam (lam := 1) one_pos (fun x => x - 2 * k) (fun a b => ?_)
    (fun a b => ?_)).mono ?_
  · rw [one_mul, dist_sub_right]
  · have : ∀ x, hcurve x = hcurve (x - 2 * k) := fun x => by
      unfold hcurve
      rw [show (x - 2 * k) / 2 = x / 2 + ((-k : ℤ) : ℝ) by push_cast; ring, curve_add_int]
    rw [this a, this b]
  · intro x hx; simp only [mem_preimage, mem_Icc] at hx ⊢; constructor <;> linarith [hx.1, hx.2]

theorem critical_h_big : ∀ N : ℕ, Critical hcurve (Icc (-(2 * N + 1 : ℝ)) (2 * N + 1))
  | 0 => by simpa using critical_h11
  | N + 1 => by
    have h1 := critical_h_shift (N + 1)
    have h2 := critical_h_shift (-(N + 1 : ℤ))
    refine (((critical_h_big N).union h1).union h2).mono ?_
    intro x hx
    simp only [mem_Icc] at hx
    push_cast at hx h1 h2 ⊢
    rcases le_total x (2 * N + 1) with h | h
    · rcases le_total (-(2 * N + 1 : ℝ)) x with h' | h'
      · exact Or.inl (Or.inl ⟨h', h⟩)
      · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)

theorem critical_curve (N : ℕ) : Critical curve (Icc (-(N + 1 / 2 : ℝ)) (N + 1 / 2)) := by
  refine ((critical_h_big N).reparam (lam := 2) two_pos (fun t => 2 * t) (fun a b => ?_)
    (fun a b => ?_)).mono ?_
  · rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_two]
  · unfold hcurve; rw [mul_div_cancel_left₀ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero]
  · intro x hx; simp only [mem_preimage, mem_Icc] at hx ⊢; constructor <;> linarith [hx.1, hx.2]

theorem linear_bound (v : ℂ →ₗ[ℝ] ℝ) (z : ℂ) : |v z| ≤ (|v 1| + |v I|) * ‖z‖ := by
  have hz : v z = z.re * v 1 + z.im * v I := by
    have : z = z.re • (1 : ℂ) + z.im • I := by apply Complex.ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hz]
  have h1 := Complex.abs_re_le_norm z
  have h2 := Complex.abs_im_le_norm z
  calc |z.re * v 1 + z.im * v I| ≤ |z.re| * |v 1| + |z.im| * |v I| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ ‖z‖ * |v 1| + ‖z‖ * |v I| := by gcongr
    _ = _ := by ring

theorem bounded_sub_Icc {E : Set ℝ} (hE : Bornology.IsBounded E) :
    ∃ N : ℕ, E ⊆ Icc (-(N + 1 / 2 : ℝ)) (N + 1 / 2) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hE
  obtain ⟨N, hN⟩ := exists_nat_gt r
  refine ⟨N, fun x hx => ?_⟩
  have := hr hx
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at this
  constructor <;> linarith [this.1, this.2]

/-- **Critical input** (§8): the critical Hausdorff measures vanish. -/
theorem criticalInput : CriticalInput := by
  intro E hE _ _ g K hg v _
  obtain ⟨N, hN⟩ := bounded_sub_Icc hE
  have hf : Critical (curve + g) (Icc (-(N + 1 / 2 : ℝ)) (N + 1 / 2)) := by
    refine (critical_curve N).of_dist_le (c := 1) (K := K) zero_le_one K.2 fun a b => ?_
    rw [one_mul, dist_eq_norm, dist_eq_norm, Pi.add_apply, Pi.add_apply,
      add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (by
      rw [← dist_eq_norm]; exact hg.dist_le_mul a b))
  refine ⟨measure_mono_null (image_mono hN) hf.image_zero, ?_, ?_⟩
  · have hT : Critical (fun x => (x, (curve + g) x)) (Icc (-(N + 1 / 2 : ℝ)) (N + 1 / 2)) :=
      hf.of_dist_le (c := 1) (K := 1) zero_le_one zero_le_one fun a b => by
        rw [Prod.dist_eq, one_mul, one_mul]
        exact max_le (le_add_of_nonneg_left dist_nonneg) (le_add_of_nonneg_right dist_nonneg)
    exact measure_mono_null (image_mono hN) hT.image_zero
  · have hS : Critical (fun x => v ((curve + g) x)) (Icc (-(N + 1 / 2 : ℝ)) (N + 1 / 2)) :=
      hf.of_dist_le (c := |v 1| + |v I|) (K := 0) (by positivity) le_rfl fun a b => by
        rw [Real.dist_eq, ← map_sub, zero_mul, add_zero, dist_eq_norm]
        exact linear_bound v _
    have := hS.scalar_zero
    exact measure_mono_null (image_mono hN) this

/-- Theorem A follows from the lower input alone. -/
theorem theoremA_of_lower (hL : LowerInput) : TheoremA :=
  theoremA_of_inputs hL criticalInput

end RiemannCurve
