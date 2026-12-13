import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The Gaussian kernel on a Euclidean space

`gk r z = (2π r²)^{-d/2} exp(-‖z‖²/(2r²))`, its integral, its first and second directional
derivatives and the heat equation `∂_r gk = r Σᵢ D_{eᵢ}² gk`. -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology
open scoped RealInnerProductSpace

section Heat
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The normalising constant `(2π r²)^{-d/2}`. -/
def gc (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℝ) : ℝ :=
  (2 * π * r ^ 2) ^ (-(finrank ℝ E : ℝ) / 2)

/-- The Gaussian density with covariance `r² I`. -/
def gk (r : ℝ) (z : E) : ℝ := gc E r * exp (-‖z‖ ^ 2 / (2 * r ^ 2))

theorem gc_pos {r : ℝ} (hr : r ≠ 0) : 0 < gc E r := by
  unfold gc; apply rpow_pos_of_pos; have := pi_pos; positivity

theorem gk_pos {r : ℝ} (hr : r ≠ 0) (z : E) : 0 < gk r z :=
  mul_pos (gc_pos hr) (exp_pos _)

theorem gk_le {r : ℝ} (hr : r ≠ 0) (z : E) : gk r z ≤ gc E r := by
  unfold gk
  refine mul_le_of_le_one_right (gc_pos hr).le ?_
  rw [exp_le_one_iff]
  have : 0 < 2 * r ^ 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖z‖]) this.le

variable [MeasurableSpace E] [BorelSpace E]

theorem integral_gk {r : ℝ} (hr : 0 < r) : ∫ z : E, gk r z = 1 := by
  have hb : 0 < 1 / (2 * r ^ 2) := by positivity
  have e : (fun z : E => gk r z) = fun z => gc E r * rexp (-(1 / (2 * r ^ 2)) * ‖z‖ ^ 2) := by
    funext z; simp only [gk]; congr 2; ring
  rw [e, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  have h2 : π / (1 / (2 * r ^ 2)) = 2 * π * r ^ 2 := by field_simp
  rw [h2, gc, ← rpow_add (by have := pi_pos; positivity)]
  rw [show -(finrank ℝ E : ℝ) / 2 + (finrank ℝ E : ℝ) / 2 = 0 by ring, rpow_zero]

theorem integrable_gk {r : ℝ} (hr : 0 < r) : Integrable (fun z : E => gk r z) := by
  by_contra h
  have := integral_undef h
  rw [integral_gk hr] at this
  exact one_ne_zero this

theorem integral_gk_sub {r : ℝ} (hr : 0 < r) (c : E) : ∫ z : E, gk r (z - c) = 1 := by
  rw [integral_sub_right_eq_self (fun z => gk r z) c, integral_gk hr]

/-! ### Derivatives in `z` -/

/-- `D gk(z) = -(gk(z)/r²) ⟪z, ·⟫`. -/
def gkD (r : ℝ) (z : E) : E →L[ℝ] ℝ := (-(gk r z / r ^ 2)) • innerSL ℝ z

theorem hasFDerivAt_gk (r : ℝ) (z : E) : HasFDerivAt (gk r) (gkD r z) z := by
  have h1 := HasFDerivAt.norm_sq (hasFDerivAt_id (𝕜 := ℝ) z)
  have h2 := HasFDerivAt.const_mul (HasFDerivAt.exp (HasFDerivAt.const_mul h1
    (-(1 / (2 * r ^ 2))))) (gc E r)
  have e : gk r = fun z : E => gc E r * exp (-(1 / (2 * r ^ 2)) * ‖id z‖ ^ 2) := by
    funext z; simp only [gk, id]; congr 2; ring
  rw [e]
  refine h2.congr_fderiv ?_
  ext v
  simp only [gkD, gk, ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, id, ContinuousLinearMap.id_apply,
    nsmul_eq_mul]
  ring_nf

theorem gkD_apply (r : ℝ) (z v : E) : gkD r z v = -(gk r z / r ^ 2) * ⟪z, v⟫ := by
  simp [gkD, innerSL_apply_apply]

theorem fderiv_gk (r : ℝ) (z : E) : fderiv ℝ (gk r) z = gkD r z := (hasFDerivAt_gk r z).fderiv

/-- The second derivative in direction `v`. -/
theorem hasFDerivAt_gkD (r : ℝ) (v z : E) :
    HasFDerivAt (fun z => gkD r z v)
      ((-(⟪z, v⟫ / r ^ 2)) • gkD r z + (-(gk r z / r ^ 2)) • innerSL ℝ v) z := by
  have e : (fun z => gkD r z v) = fun z => -(gk r z / r ^ 2) * ⟪z, v⟫ := by
    funext z; exact gkD_apply r z v
  have e2 : (fun z => -(gk r z / r ^ 2) * ⟪z, v⟫) = fun z => (-(r ^ 2)⁻¹ * gk r z) * ⟪z, v⟫ := by
    funext z; ring
  rw [e, e2]
  have h1 := HasFDerivAt.const_mul (hasFDerivAt_gk r z) (-(r ^ 2)⁻¹)
  have h2 : HasFDerivAt (fun z : E => ⟪z, v⟫) ((innerSL ℝ v)) z := by
    have := (innerSL ℝ v).hasFDerivAt (x := z)
    convert this using 1; funext z; simp [innerSL_apply_apply, real_inner_comm]
  refine (HasFDerivAt.mul h1 h2).congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    innerSL_apply_apply, gkD_apply]
  ring

theorem gkDD_apply (r : ℝ) (v z : E) :
    ((-(⟪z, v⟫ / r ^ 2)) • gkD r z + (-(gk r z / r ^ 2)) • innerSL ℝ v) v =
      gk r z * (⟪z, v⟫ ^ 2 / r ^ 4 - ‖v‖ ^ 2 / r ^ 2) := by
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    gkD_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  ring

/-! ### The heat equation -/

theorem hasDerivAt_gc {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => gc E r) (-(finrank ℝ E / r) * gc E r) r := by
  have hp : 0 < 2 * π * r ^ 2 := by have := pi_pos; positivity
  have h1 : HasDerivAt (fun r : ℝ => 2 * π * r ^ 2) (2 * π * (2 * r)) r := by
    simpa using ((hasDerivAt_pow 2 r).const_mul (2 * π))
  have h2 := h1.rpow_const (p := -(finrank ℝ E : ℝ) / 2) (Or.inl hp.ne')
  have e : 2 * π * (2 * r) * (-(finrank ℝ E : ℝ) / 2) * (2 * π * r ^ 2) ^ (-(finrank ℝ E : ℝ) / 2 - 1)
      = -(finrank ℝ E / r) * gc E r := by
    rw [gc, rpow_sub_one hp.ne']; field_simp
  exact h2.congr_deriv e

theorem hasDerivAt_gk_r {r : ℝ} (hr : 0 < r) (z : E) :
    HasDerivAt (fun r => gk r z) (gk r z * (‖z‖ ^ 2 / r ^ 3 - finrank ℝ E / r)) r := by
  have h2 : HasDerivAt (fun r : ℝ => -‖z‖ ^ 2 / (2 * r ^ 2)) (‖z‖ ^ 2 / r ^ 3) r := by
    have h3 := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).const_mul (-‖z‖ ^ 2 / 2)
    have e : (fun r : ℝ => -‖z‖ ^ 2 / (2 * r ^ 2)) = fun r => (-‖z‖ ^ 2 / 2) * (r ^ 2)⁻¹ := by
      funext r; ring
    rw [e]; refine h3.congr_deriv ?_; norm_num; field_simp
  refine ((hasDerivAt_gc hr).mul h2.exp).congr_deriv ?_
  simp only [gk]; ring

/-- **Heat equation**: `∂_r gk = r Σᵢ D_{eᵢ}² gk`. -/
theorem heat_eq {r : ℝ} (hr : 0 < r) (z : E) :
    gk r z * (‖z‖ ^ 2 / r ^ 3 - finrank ℝ E / r) =
      r * ∑ i, gk r z * (⟪z, stdOrthonormalBasis ℝ E i⟫ ^ 2 / r ^ 4 -
        ‖stdOrthonormalBasis ℝ E i‖ ^ 2 / r ^ 2) := by
  set b := stdOrthonormalBasis ℝ E
  have hs : ∑ i, ⟪z, b i⟫ ^ 2 = ‖z‖ ^ 2 := by
    have := b.sum_inner_mul_inner z z
    rw [real_inner_self_eq_norm_sq] at this
    rw [← this]; congr 1; funext i; rw [sq, real_inner_comm]
  have hn : ∑ i, ‖b i‖ ^ 2 = (finrank ℝ E : ℝ) := by
    simp only [b.orthonormal.1 _, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hs, hn]
  field_simp

end Heat
end RiemannCurve
