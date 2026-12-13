import RiemannCurve.DeBruijn
import Mathlib.MeasureTheory.Integral.Prod

/-! # The Fisher information bound

`fis ν r ≤ d · ν(E)`: by Cauchy–Schwarz `(∂ᵥh)² ≤ h · ∫ gk ⟪z-c,v⟫²/r⁴ dν` and the Gaussian
second moment `∫ gk r w ⟪w,v⟫² dw = r² ‖v‖²`. -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

section Fisher
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem gk_le_env {r : ℝ} (hr : 0 < r) (w : E) :
    gk r w ≤ gc E r * (1 + ‖w‖ ^ 2) ^ 0 * exp (-(1 / (2 * r ^ 2)) * ‖w‖ ^ 2) := by
  rw [pow_zero, mul_one, gk]; apply le_of_eq; congr 2; ring

/-- Gaussian second moment along a direction. -/
theorem integral_gk_inner_sq {r : ℝ} (hr : 0 < r) (v : E) :
    ∫ w, gk r w * ⟪w, v⟫ ^ 2 = r ^ 2 * ‖v‖ ^ 2 := by
  have hb : 0 < 1 / (2 * r ^ 2) := by positivity
  have hg : ∀ w : E, HasFDerivAt (fun w : E => ⟪w, v⟫) (innerSL ℝ v) w := fun w => by
    have := (innerSL ℝ v).hasFDerivAt (x := w)
    convert this using 1; funext w; simp [innerSL_apply_apply, real_inner_comm]
  have hgd : ∀ w, fderiv ℝ (fun w : E => ⟪w, v⟫) w v = ‖v‖ ^ 2 := fun w => by
    rw [(hg w).fderiv, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hfd : ∀ w, fderiv ℝ (gk r) w v = -(gk r w / r ^ 2) * ⟪w, v⟫ := fun w => by
    rw [fderiv_gk, gkD_apply]
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := gk r)
    (g := fun w : E => ⟪w, v⟫) (v := v) ?_ ?_ ?_
    (fun w _ => (hasFDerivAt_gk r w).differentiableAt) (fun w _ => (hg w).differentiableAt)
  · simp only [hgd, hfd] at key
    rw [integral_mul_const, integral_gk hr, one_mul] at key
    have e : (fun w => -(gk r w / r ^ 2) * ⟪w, v⟫ * ⟪w, v⟫) = fun w => -(r ^ 2)⁻¹ * (gk r w * ⟪w, v⟫ ^ 2) := by
      funext w; ring
    rw [e, integral_const_mul] at key
    field_simp at key
    linarith
  · simp only [hfd]
    refine integrable_of_env (by unfold gk; fun_prop) hb 1 (C := gc E r / r ^ 2 * ‖v‖ ^ 2) fun w => ?_
    have hgp := gk_pos hr.ne' w
    have hi := abs_real_inner_le_norm w v
    rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hgp, abs_of_pos (by positivity : 0 < r ^ 2)]
    calc gk r w / r ^ 2 * |⟪w, v⟫| * |⟪w, v⟫| ≤ gk r w / r ^ 2 * (‖w‖ * ‖v‖) * (‖w‖ * ‖v‖) := by
          gcongr
      _ = gc E r / r ^ 2 * ‖v‖ ^ 2 * ‖w‖ ^ 2 * exp (-(1 / (2 * r ^ 2)) * ‖w‖ ^ 2) := by
          rw [gk]; ring_nf
      _ ≤ gc E r / r ^ 2 * ‖v‖ ^ 2 * (1 + ‖w‖ ^ 2) ^ 1 * exp (-(1 / (2 * r ^ 2)) * ‖w‖ ^ 2) := by
          have := gc_pos (E := E) hr.ne'
          gcongr; rw [pow_one]; linarith
  · simp only [hgd]
    exact (integrable_gk hr).mul_const _
  · refine integrable_of_env (by unfold gk; fun_prop) hb 1 (C := gc E r * ‖v‖) fun w => ?_
    have hgp := gk_pos hr.ne' w
    have hi := abs_real_inner_le_norm w v
    rw [abs_mul, abs_of_pos hgp]
    have h1 : ‖w‖ ≤ (1 + ‖w‖ ^ 2) ^ 1 := by rw [pow_one]; nlinarith [sq_nonneg (‖w‖ - 1)]
    calc gk r w * |⟪w, v⟫| ≤ gk r w * (‖w‖ * ‖v‖) := by gcongr
      _ = gc E r * ‖v‖ * ‖w‖ * exp (-(1 / (2 * r ^ 2)) * ‖w‖ ^ 2) := by rw [gk]; ring_nf
      _ ≤ gc E r * ‖v‖ * (1 + ‖w‖ ^ 2) ^ 1 * exp (-(1 / (2 * r ^ 2)) * ‖w‖ ^ 2) := by
          have := gc_pos (E := E) hr.ne'
          gcongr

/-- A weighted Cauchy–Schwarz inequality. -/
theorem sq_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {w a : α → ℝ}
    (hw : 0 ≤ᵐ[μ] w) (hwi : Integrable w μ) (hawi : Integrable (fun x => a x * w x) μ)
    (haawi : Integrable (fun x => a x ^ 2 * w x) μ) :
    (∫ x, a x * w x ∂μ) ^ 2 ≤ (∫ x, w x ∂μ) * ∫ x, a x ^ 2 * w x ∂μ := by
  set W := ∫ x, w x ∂μ
  set X := ∫ x, a x * w x ∂μ
  set Y := ∫ x, a x ^ 2 * w x ∂μ
  have hq : ∀ t : ℝ, 0 ≤ Y - 2 * t * X + t ^ 2 * W := fun t => by
    have h0 : 0 ≤ ∫ x, (a x - t) ^ 2 * w x ∂μ := integral_nonneg_of_ae (by
      filter_upwards [hw] with x hx; exact mul_nonneg (sq_nonneg _) hx)
    have e : (fun x => (a x - t) ^ 2 * w x) = fun x => a x ^ 2 * w x - (2 * t) * (a x * w x) +
        t ^ 2 * w x := by funext x; ring
    have i1 : Integrable (fun x => a x ^ 2 * w x - 2 * t * (a x * w x)) μ :=
      haawi.sub (hawi.const_mul _)
    rw [e, integral_add i1 (hwi.const_mul _), integral_sub haawi (hawi.const_mul _),
      integral_const_mul, integral_const_mul] at h0
    linarith
  have hW : 0 ≤ W := integral_nonneg_of_ae hw
  rcases hW.eq_or_lt with h | h
  · have hw0 : w =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hw hwi).1 h.symm
    have hX : X = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hw0] with x hx; simp [hx]
    rw [hX, ← h]; simp
  · have := hq (X / W)
    have e : Y - 2 * (X / W) * X + (X / W) ^ 2 * W = Y - X ^ 2 / W := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ h] at this
    linarith

theorem integrable_gk_inner_sq {r : ℝ} (hr : 0 < r) (v : E) :
    Integrable fun w : E => gk r w * ⟪w, v⟫ ^ 2 := by
  by_contra h
  have h1 := integral_undef h
  rw [integral_gk_inner_sq hr v] at h1
  by_cases hv : v = 0
  · subst hv; exact h (by simp)
  · exact (by positivity : (0 : ℝ) < r ^ 2 * ‖v‖ ^ 2).ne' h1

/-- Pointwise Cauchy–Schwarz for the gradient of a mixture. -/
theorem mixD_sq_div_le (ν : Measure E) [IsFiniteMeasure ν] [NeZero ν] {r : ℝ} (hr : 0 < r)
    (z v : E) : mixD ν r z v ^ 2 / mix ν r z ≤
      ∫ c, gk r (z - c) * ⟪z - c, v⟫ ^ 2 / r ^ 4 ∂ν := by
  have hm := mix_pos ν hr z
  rw [div_le_iff₀ hm, mul_comm]
  have hw := integrable_gk_shift ν hr z
  have hbd : ∀ c, |gk r (z - c) * ⟪z - c, v⟫ ^ 2| ≤ 2 * gc E r * r ^ 2 * ‖v‖ ^ 2 := fun c => by
    have hi := abs_real_inner_le_norm (z - c) v
    rw [abs_mul, abs_of_pos (gk_pos hr.ne' _), abs_pow]
    calc gk r (z - c) * |⟪z - c, v⟫| ^ 2 ≤ gk r (z - c) * (‖z - c‖ * ‖v‖) ^ 2 := by
          have := gk_pos hr.ne' (z - c); gcongr
      _ = gk r (z - c) * ‖z - c‖ ^ 2 * ‖v‖ ^ 2 := by ring
      _ ≤ 2 * gc E r * r ^ 2 * ‖v‖ ^ 2 := by
          have := gk_mul_sq_le hr (z - c); gcongr
  have key := sq_integral_le (μ := ν) (w := fun c => gk r (z - c))
    (a := fun c => -(⟪z - c, v⟫ / r ^ 2)) (Eventually.of_forall fun c => (gk_pos hr.ne' _).le) hw
    (Integrable.of_bound (by unfold gk; fun_prop) (gc E r / r * ‖v‖) (Eventually.of_forall fun c => by
      rw [Real.norm_eq_abs, show -(⟪z - c, v⟫ / r ^ 2) * gk r (z - c) = gkD r (z - c) v by
        rw [gkD_apply]; ring]
      have h1 := (gkD r (z - c)).le_opNorm v
      have h2 := norm_gkD_le hr (z - c)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))))
    (Integrable.of_bound (by unfold gk; fun_prop) (2 * gc E r * r ^ 2 * ‖v‖ ^ 2 / r ^ 4)
      (Eventually.of_forall fun c => by
        rw [Real.norm_eq_abs, show (-(⟪z - c, v⟫ / r ^ 2)) ^ 2 * gk r (z - c) =
          gk r (z - c) * ⟪z - c, v⟫ ^ 2 / r ^ 4 by ring, abs_div,
          abs_of_pos (by positivity : 0 < r ^ 4)]
        gcongr; exact hbd c))
  have e1 : mixD ν r z v = ∫ c, -(⟪z - c, v⟫ / r ^ 2) * gk r (z - c) ∂ν := by
    rw [mixD_apply ν hr]; congr 1; funext c; rw [gkD_apply]; ring
  have e2 : (fun c => (-(⟪z - c, v⟫ / r ^ 2)) ^ 2 * gk r (z - c)) =
      fun c => gk r (z - c) * ⟪z - c, v⟫ ^ 2 / r ^ 4 := by funext c; ring
  rw [e1]; rw [e2] at key; exact key

/-- **Fisher information bound**: `fis ν r ≤ d · ν(E)`. -/
theorem fis_le {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r : ℝ} (hr : 0 < r) :
    fis ν r ≤ finrank ℝ E * ν.real univ := by
  have := hν.fin; have := NeZero.mk hν.ne
  set b := stdOrthonormalBasis ℝ E
  have hstep : ∀ i, ∫ z, mixD ν r z (b i) ^ 2 / mix ν r z ≤ ν.real univ / r ^ 2 := by
    intro i
    have hv : ‖b i‖ = 1 := b.orthonormal.1 i
    set F : E × E → ℝ := fun p => gk r (p.1 - p.2) * ⟪p.1 - p.2, b i⟫ ^ 2 / r ^ 4
    have hFm : AEStronglyMeasurable F (volume.prod ν) := by
      refine Continuous.aestronglyMeasurable ?_; unfold F gk; fun_prop
    have hFz : ∀ c : E, ∫ z, F (z, c) = r ^ 2 / r ^ 4 := fun c => by
      simp only [F]
      rw [integral_div, integral_sub_right_eq_self (fun z => gk r z * ⟪z, b i⟫ ^ 2) c,
        integral_gk_inner_sq hr, hv]; ring
    have hFi : Integrable F (volume.prod ν) := by
      rw [integrable_prod_iff' hFm]
      refine ⟨Eventually.of_forall fun c => ?_, ?_⟩
      · exact ((integrable_gk_inner_sq hr (b i)).comp_sub_right c).div_const _
      · have : (fun c => ∫ z, ‖F (z, c)‖) = fun _ => r ^ 2 / r ^ 4 := by
          funext c
          rw [← hFz c]; congr 1; funext z
          rw [Real.norm_eq_abs, abs_of_nonneg]
          exact div_nonneg (mul_nonneg (gk_pos hr.ne' _).le (sq_nonneg _)) (by positivity)
        rw [this]; exact integrable_const _
    have hG : Integrable (fun z => ∫ c, F (z, c) ∂ν) := hFi.integral_prod_left
    calc ∫ z, mixD ν r z (b i) ^ 2 / mix ν r z ≤ ∫ z, ∫ c, F (z, c) ∂ν :=
          integral_mono_of_nonneg (Eventually.of_forall fun z =>
            div_nonneg (sq_nonneg _) (mix_nonneg ν hr z)) hG
            (Eventually.of_forall fun z => mixD_sq_div_le ν hr z (b i))
      _ = ∫ c, ∫ z, F (z, c) ∂volume ∂ν := integral_integral_swap hFi
      _ = ν.real univ / r ^ 2 := by
          simp only [hFz, integral_const, smul_eq_mul]; field_simp
  unfold fis
  calc r ^ 2 * ∑ i, ∫ z, mixD ν r z (b i) ^ 2 / mix ν r z ≤ r ^ 2 * ∑ _i : Fin (finrank ℝ E),
        ν.real univ / r ^ 2 := by gcongr with i; exact hstep i
    _ = finrank ℝ E * ν.real univ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

end Fisher
end RiemannCurve
