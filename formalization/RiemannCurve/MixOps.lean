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

/-- Gaussian second moment. -/
theorem integral_gk_norm_sq {r : ℝ} (hr : 0 < r) :
    ∫ w : E, gk r w * ‖w‖ ^ 2 = finrank ℝ E * r ^ 2 := by
  set b := stdOrthonormalBasis ℝ E
  have e : (fun w : E => gk r w * ‖w‖ ^ 2) = fun w => ∑ i, gk r w * ⟪w, b i⟫ ^ 2 := by
    funext w
    have := b.sum_inner_mul_inner w w
    rw [real_inner_self_eq_norm_sq] at this
    rw [← Finset.mul_sum, ← this]; congr 1; congr 1; funext i; rw [sq, real_inner_comm]
  rw [e, integral_finsetSum _ fun i _ => integrable_gk_inner_sq hr (b i)]
  simp only [integral_gk_inner_sq hr, b.orthonormal.1 _, one_pow, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem integrable_gk_norm_sq {r : ℝ} (hr : 0 < r) : Integrable fun w : E => gk r w * ‖w‖ ^ 2 := by
  by_contra h
  have h1 := integral_undef h
  rw [integral_gk_norm_sq hr] at h1
  by_cases hd : finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.1 hd
    exact h (by
      have : (fun w : E => gk r w * ‖w‖ ^ 2) = fun _ => 0 := by
        funext w; rw [Subsingleton.elim w 0]; simp
      rw [this]; exact integrable_zero _ _ _)
  · exact (by positivity : (0 : ℝ) < finrank ℝ E * r ^ 2).ne' h1

/-- Second moment of a mixture. -/
theorem integral_mix_norm_sq_le {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r : ℝ} (hr : 0 < r) :
    ∫ z, mix ν r z * ‖z‖ ^ 2 ≤ (2 * finrank ℝ E * r ^ 2 + 2 * R ^ 2) * ν.real univ := by
  have := hν.fin
  set F : E × E → ℝ := fun p => gk r (p.1 - p.2) * ‖p.1‖ ^ 2
  have hFm : AEStronglyMeasurable F (volume.prod ν) := by
    refine Continuous.aestronglyMeasurable ?_; unfold F gk; fun_prop
  have hint2 : ∀ c : E, Integrable fun z : E => gk r (z - c) * ‖z‖ ^ 2 := fun c => by
    have h1 := ((integrable_gk_norm_sq (E := E) hr).const_mul 2).add
      ((integrable_gk (E := E) hr).mul_const (2 * ‖c‖ ^ 2))
    refine (h1.comp_sub_right c).mono' (by unfold gk; fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gk_pos hr.ne' _).le (sq_nonneg _))]
    have h2 := norm_sq_le_two z c
    have hg := gk_pos hr.ne' (z - c)
    simp only [Pi.add_apply]
    nlinarith
  have hFz : ∀ c : E, ‖c‖ ≤ R → ∫ z, F (z, c) ≤ 2 * finrank ℝ E * r ^ 2 + 2 * R ^ 2 := by
    intro c hc
    simp only [F]
    have h1 : ∫ z, gk r (z - c) * ‖z‖ ^ 2 ≤ ∫ z, (2 * (gk r (z - c) * ‖z - c‖ ^ 2) +
        2 * ‖c‖ ^ 2 * gk r (z - c)) := by
      refine integral_mono (hint2 c) ?_ fun z => ?_
      · exact (((integrable_gk_norm_sq hr).comp_sub_right c).const_mul 2).add
          (((integrable_gk hr).comp_sub_right c).const_mul _)
      · have h2 := norm_sq_le_two z c
        have hg := gk_pos hr.ne' (z - c)
        nlinarith
    rw [integral_add ((((integrable_gk_norm_sq hr).comp_sub_right c).const_mul 2))
      (((integrable_gk hr).comp_sub_right c).const_mul _), integral_const_mul, integral_const_mul,
      integral_sub_right_eq_self (fun z => gk r z * ‖z‖ ^ 2) c, integral_gk_sub hr c,
      integral_gk_norm_sq hr] at h1
    have : ‖c‖ ^ 2 ≤ R ^ 2 := by have := norm_nonneg c; nlinarith
    nlinarith
  have hFi : Integrable F (volume.prod ν) := by
    rw [integrable_prod_iff' hFm]
    refine ⟨Eventually.of_forall fun c => hint2 c, ?_⟩
    have hsm : StronglyMeasurable fun p : E × E => ‖F (p.2, p.1)‖ := by
      refine Continuous.stronglyMeasurable ?_; unfold F gk; fun_prop
    refine Integrable.mono' (integrable_const (2 * finrank ℝ E * r ^ 2 + 2 * R ^ 2))
      hsm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hν.supp] with c hc
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
    refine le_trans (le_of_eq ?_) (hFz c hc)
    congr 1; funext z; rw [Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (gk_pos hr.ne' _).le (sq_nonneg _)
  have e : (fun z => mix ν r z * ‖z‖ ^ 2) = fun z => ∫ c, F (z, c) ∂ν := by
    funext z; simp only [mix, F]; rw [integral_mul_const]
  rw [e, integral_integral_swap hFi]
  calc ∫ c, ∫ z, F (z, c) ∂volume ∂ν ≤ ∫ _c, (2 * finrank ℝ E * r ^ 2 + 2 * R ^ 2) ∂ν :=
        integral_mono_ae (Integrable.integral_prod_right hFi) (integrable_const _)
          (by filter_upwards [hν.supp] with c hc using hFz c hc)
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- **Entropy bounds**: `(d/2) log(2πr²) ≤ ent ν r ≤ (d/2) log(2πr²) + 3R²/r² + 2d`
for probability measures supported in the ball of radius `R`. -/
theorem ent_bounds {ν : Measure E} [IsProbabilityMeasure ν] {R : ℝ} (hν : Adm ν R) {r : ℝ}
    (hr : 0 < r) :
    -log (gc E r) ≤ ent ν r ∧ ent ν r ≤ -log (gc E r) + 3 * R ^ 2 / r ^ 2 + 2 * finrank ℝ E := by
  have hR := hν.R_nonneg
  have hu : ν.real univ = 1 := by simp
  have hm := integral_mix ν hr
  rw [hu] at hm
  have hi1 := integrable_mix hν hr
  have hi2 := integrable_mix_log hν hr
  unfold ent
  constructor
  · -- -log h ≥ -log gc
    have : ∫ z, mix ν r z * log (mix ν r z) ≤ ∫ z, mix ν r z * log (gc E r) := by
      refine integral_mono hi2 (hi1.mul_const _) fun z => ?_
      have := hν.fin; have := NeZero.mk hν.ne
      have h1 := log_mix_le hν hr z
      rw [hu, one_mul] at h1
      exact mul_le_mul_of_nonneg_left h1 (mix_nonneg ν hr z)
    rw [integral_mul_const, hm, one_mul] at this
    linarith
  · have hi3 : Integrable fun z => mix ν r z * ‖z‖ ^ 2 := by
      by_contra h
      have := integral_undef h
      have h2 := integral_mix_norm_sq_le hν hr
      -- integrability follows from the envelope
      have hb : 0 < 1 / (4 * r ^ 2) := by positivity
      exact h (integrable_of_env ((continuous_mix ν hr).mul (by fun_prop)).aestronglyMeasurable hb 1
        (C := ν.real univ * (gc E r * exp (R ^ 2 / (2 * r ^ 2)))) fun z => by
          rw [abs_of_nonneg (mul_nonneg (mix_nonneg ν hr z) (sq_nonneg _)), pow_one]
          have hle := mix_le_env hν hr z
          have hgc := gc_pos (E := E) hr.ne'
          have h3 : ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ 2 := by linarith
          calc mix ν r z * ‖z‖ ^ 2 ≤ (ν.real univ * (gc E r * exp (R ^ 2 / (2 * r ^ 2))) *
                exp (-(1 / (4 * r ^ 2)) * ‖z‖ ^ 2)) * (1 + ‖z‖ ^ 2) :=
                mul_le_mul hle h3 (sq_nonneg _) (by positivity)
            _ = _ := by ring)
    have : ∫ z, mix ν r z * (log (gc E r) - (‖z‖ ^ 2 + R ^ 2) / r ^ 2) ≤
        ∫ z, mix ν r z * log (mix ν r z) := by
      refine integral_mono ?_ hi2 fun z => ?_
      · have e : (fun z => mix ν r z * (log (gc E r) - (‖z‖ ^ 2 + R ^ 2) / r ^ 2)) =
            fun z => (log (gc E r) - R ^ 2 / r ^ 2) * mix ν r z - (1 / r ^ 2) * (mix ν r z * ‖z‖ ^ 2) := by
          funext z; ring
        rw [e]; exact (hi1.const_mul _).sub (hi3.const_mul _)
      · have := hν.fin; have := NeZero.mk hν.ne
        have h1 := log_mix_ge hν hr z
        rw [hu, one_mul] at h1
        exact mul_le_mul_of_nonneg_left h1 (mix_nonneg ν hr z)
    have e : (fun z => mix ν r z * (log (gc E r) - (‖z‖ ^ 2 + R ^ 2) / r ^ 2)) =
        fun z => (log (gc E r) - R ^ 2 / r ^ 2) * mix ν r z - (1 / r ^ 2) * (mix ν r z * ‖z‖ ^ 2) := by
      funext z; ring
    rw [e, integral_sub (hi1.const_mul _) (hi3.const_mul _), integral_const_mul, integral_const_mul,
      hm] at this
    have h2 := integral_mix_norm_sq_le hν hr
    rw [hu, mul_one] at h2
    have h4 : (1 / r ^ 2) * ∫ z, mix ν r z * ‖z‖ ^ 2 ≤ (1 / r ^ 2) * (2 * finrank ℝ E * r ^ 2 + 2 * R ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : (1 / r ^ 2) * (2 * finrank ℝ E * r ^ 2 + 2 * R ^ 2) = 2 * finrank ℝ E + 2 * R ^ 2 / r ^ 2 := by
      field_simp
    have h6 : 0 ≤ R ^ 2 / r ^ 2 := by positivity
    set I2 := ∫ z, mix ν r z * ‖z‖ ^ 2
    set I1 := ∫ z, mix ν r z * log (mix ν r z)
    have hA : -I1 ≤ -(log (gc E r) - R ^ 2 / r ^ 2) + 1 / r ^ 2 * I2 := by linarith
    have hB : 1 / r ^ 2 * I2 ≤ 2 * finrank ℝ E + 2 * R ^ 2 / r ^ 2 := h4.trans (le_of_eq h5)
    calc -I1 ≤ -(log (gc E r) - R ^ 2 / r ^ 2) + 1 / r ^ 2 * I2 := hA
      _ ≤ -(log (gc E r) - R ^ 2 / r ^ 2) + (2 * finrank ℝ E + 2 * R ^ 2 / r ^ 2) := by linarith
      _ = -log (gc E r) + 3 * R ^ 2 / r ^ 2 + 2 * finrank ℝ E := by ring

end MixOps
end RiemannCurve
