import RiemannCurve.Fisher
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Operations on Gaussian mixtures

Total mass, scaling of the measure, affine images (with the corresponding change of noise
level) and countable sums. -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

section MixOps
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The total mass of a mixture. -/
theorem integral_mix (ν : Measure E) [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r) :
    ∫ z, mix ν r z = ν.real univ := by
  set F : E × E → ℝ := fun p => gk r (p.1 - p.2)
  have hFm : AEStronglyMeasurable F (volume.prod ν) := by
    refine Continuous.aestronglyMeasurable ?_; unfold F gk; fun_prop
  have hFz : ∀ c : E, ∫ z, F (z, c) = 1 := fun c => integral_gk_sub hr c
  have hFi : Integrable F (volume.prod ν) := by
    rw [integrable_prod_iff' hFm]
    refine ⟨Eventually.of_forall fun c => (integrable_gk hr).comp_sub_right c, ?_⟩
    have : (fun c => ∫ z, ‖F (z, c)‖) = fun _ => 1 := by
      funext c; rw [← hFz c]; congr 1; funext z
      rw [Real.norm_eq_abs, abs_of_pos (gk_pos hr.ne' _)]
    rw [this]; exact integrable_const _
  unfold mix
  rw [show (fun z => ∫ c, gk r (z - c) ∂ν) = fun z => ∫ c, F (z, c) ∂ν from rfl,
    integral_integral_swap hFi]
  simp only [hFz, integral_const, smul_eq_mul, mul_one]

theorem mix_smul (ν : Measure E) (p : ℝ≥0∞) (r : ℝ) (z : E) :
    mix (p • ν) r z = p.toReal * mix ν r z := by
  unfold mix; rw [integral_smul_measure, smul_eq_mul]

/-- Scaling of the kernel: `gk r (λ u) = λ^{-d} gk (r/λ) u`. -/
theorem gk_smul {r l : ℝ} (hr : 0 < r) (hl : 0 < l) (u : E) :
    gk r (l • u) = l ^ (-(finrank ℝ E : ℝ)) * gk (r / l) u := by
  unfold gk gc
  have h1 : 2 * π * r ^ 2 = l ^ 2 * (2 * π * (r / l) ^ 2) := by field_simp
  rw [h1, mul_rpow (by positivity) (by have := pi_pos; positivity), ← rpow_natCast,
    ← rpow_mul hl.le]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]
  have h2 : -(l * ‖u‖) ^ 2 / (2 * r ^ 2) = -‖u‖ ^ 2 / (2 * (r / l) ^ 2) := by field_simp
  rw [h2]
  have h3 : ((2 : ℕ) : ℝ) * (-(finrank ℝ E : ℝ) / 2) = -(finrank ℝ E : ℝ) := by push_cast; ring
  rw [h3]; ring

/-- Mixtures of affine images. -/
theorem mix_map_affine (ν : Measure E) [IsFiniteMeasure ν] {r l : ℝ} (hr : 0 < r) (hl : 0 < l)
    (c z : E) :
    mix (ν.map fun v => c + l • v) r z = l ^ (-(finrank ℝ E : ℝ)) * mix ν (r / l) (l⁻¹ • (z - c)) := by
  unfold mix
  rw [integral_map (by fun_prop) (by unfold gk; fun_prop), ← integral_const_mul]
  congr 1; funext v
  have e : z - (c + l • v) = l • (l⁻¹ • (z - c) - v) := by
    rw [smul_sub, smul_inv_smul₀ hl.ne']; abel
  rw [e, gk_smul hr hl]

theorem integrable_mix {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r : ℝ} (hr : 0 < r) :
    Integrable (mix ν r) := by
  have := hν.fin
  refine integrable_of_env (continuous_mix ν hr).aestronglyMeasurable (by positivity : 0 < 1 / (4 * r ^ 2))
    0 (C := ν.real univ * (gc E r * exp (R ^ 2 / (2 * r ^ 2)))) fun z => ?_
  rw [abs_of_nonneg (mix_nonneg ν hr z), pow_zero, mul_one]
  exact mix_le_env hν hr z

theorem integrable_mix_log {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r : ℝ} (hr : 0 < r) :
    Integrable fun z => mix ν r z * log (mix ν r z) := by
  have := hν.fin; have := NeZero.mk hν.ne
  obtain ⟨A, K, hA, hK, hb⟩ := unif_bounds hν hr
  have hrs : r ∈ Ioo (r / 2) (2 * r) := ⟨by linarith, by linarith⟩
  refine integrable_of_env ((continuous_mix ν hr).mul (continuous_logmix ν hr)).aestronglyMeasurable
    (by positivity : 0 < 1 / (16 * r ^ 2)) 1 (C := A * (K + 1)) fun z => ?_
  obtain ⟨h1, -, h3⟩ := hb r hrs z
  have hm := mix_pos ν hr z
  have hl : |log (mix ν r z)| ≤ (K + 1) * (1 + ‖z‖ ^ 2) := by
    have h1z : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
    calc |log (mix ν r z)| ≤ |log (mix ν r z) + 1| + 1 := by
          have := abs_add_le (log (mix ν r z) + 1) (-1); simp at this; linarith
      _ ≤ K * (1 + ‖z‖ ^ 2) + 1 * (1 + ‖z‖ ^ 2) := by linarith
      _ = (K + 1) * (1 + ‖z‖ ^ 2) := by ring
  rw [abs_mul, abs_of_pos hm, pow_one]
  calc mix ν r z * |log (mix ν r z)| ≤ (A * exp (-(1 / (16 * r ^ 2)) * ‖z‖ ^ 2)) *
        ((K + 1) * (1 + ‖z‖ ^ 2)) := mul_le_mul h1 hl (abs_nonneg _) (by positivity)
    _ = A * (K + 1) * (1 + ‖z‖ ^ 2) * exp (-(1 / (16 * r ^ 2)) * ‖z‖ ^ 2) := by ring

/-- Entropy of a scaled measure. -/
theorem ent_smul {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r : ℝ} (hr : 0 < r) {p : ℝ} (hp : 0 ≤ p) :
    ent (ENNReal.ofReal p • ν) r = p * ent ν r - p * log p * ν.real univ := by
  have := hν.fin; have := NeZero.mk hν.ne
  unfold ent
  simp only [mix_smul, ENNReal.toReal_ofReal hp]
  rcases hp.eq_or_lt with h0 | hpos
  · subst h0; simp
  have e : (fun z => p * mix ν r z * log (p * mix ν r z)) =
      fun z => p * log p * mix ν r z + p * (mix ν r z * log (mix ν r z)) := by
    funext z; rw [log_mul hpos.ne' (mix_pos ν hr z).ne']; ring
  rw [e, integral_add ((integrable_mix hν hr).const_mul _) ((integrable_mix_log hν hr).const_mul _),
    integral_const_mul, integral_const_mul, integral_mix ν hr]
  ring

/-- Entropy of an affine image: `ent (c + l·V) r = ent V (r/l) + d log l`. -/
theorem ent_map_affine {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r l : ℝ} (hr : 0 < r) (hl : 0 < l)
    (c : E) : ent (ν.map fun v => c + l • v) r = ent ν (r / l) + finrank ℝ E * log l * ν.real univ := by
  have := hν.fin; have := NeZero.mk hν.ne
  have hrl : 0 < r / l := div_pos hr hl
  unfold ent
  simp only [mix_map_affine ν hr hl]
  set h := mix ν (r / l)
  set d := (finrank ℝ E : ℝ)
  have hld : l ^ (-d) * l ^ (finrank ℝ E) = 1 := by
    rw [rpow_neg hl.le, rpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hl.ne')]
  have hcv : ∀ g : E → ℝ, ∫ z, g (l⁻¹ • (z - c)) = l ^ (finrank ℝ E) * ∫ u, g u := fun g => by
    have h1 : ∫ z, g (l⁻¹ • (z - c)) = ∫ z, g (l⁻¹ • z) :=
      integral_sub_right_eq_self (fun z => g (l⁻¹ • z)) c
    rw [h1, Measure.integral_comp_smul, smul_eq_mul, inv_pow]
    rw [inv_inv, abs_of_pos (pow_pos hl _)]
  have e : (fun z => l ^ (-d) * h (l⁻¹ • (z - c)) * log (l ^ (-d) * h (l⁻¹ • (z - c)))) =
      fun z => (fun u => l ^ (-d) * (h u * (-d * log l) + h u * log (h u))) (l⁻¹ • (z - c)) := by
    funext z
    have hpos := mix_pos ν hrl (l⁻¹ • (z - c))
    simp only
    rw [log_mul (rpow_pos_of_pos hl _).ne' hpos.ne', log_rpow hl]; ring
  rw [e, hcv (fun u => l ^ (-d) * (h u * (-d * log l) + h u * log (h u))), integral_const_mul, integral_add ((integrable_mix hν hrl).mul_const _)
    (integrable_mix_log hν hrl), integral_mul_const, integral_mix ν hrl]
  rw [← mul_assoc, mul_comm (l ^ (finrank ℝ E)), hld, one_mul]
  ring

end MixOps
end RiemannCurve
