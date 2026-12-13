import RiemannCurve.Noise6

/-! # The noise estimate, part 7: orthogonality relations and the zero-noise limit -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Orthogonality of `A - E[A | m]` to bounded `m`-measurable functions. -/
theorem integral_condExp_orth {α : Type*} {m m0 : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] (hm : m ≤ m0) {A h : α → ℝ} (hA : AB μ A) (hh : StronglyMeasurable[m] h)
    (hhb : AB μ h) : ∫ x, (A x - μ[A|m] x) * h x ∂μ = 0 := by
  have hAc := hA.condExp hm
  have e1 : ∫ x, A x * h x ∂μ = ∫ x, μ[A|m] x * h x ∂μ := by
    have h1 := condExp_mul_left' hh hhb hA
    calc ∫ x, A x * h x ∂μ = ∫ x, (h * A) x ∂μ := by congr 1; funext x; simp [mul_comm]
      _ = ∫ x, μ[h * A|m] x ∂μ := (integral_condExp hm).symm
      _ = ∫ x, (h * μ[A|m]) x ∂μ := integral_congr_ae h1
      _ = ∫ x, μ[A|m] x * h x ∂μ := by congr 1; funext x; simp [mul_comm]
  have hI1 : Integrable (fun x => A x * h x) μ := (hA.mul hhb).integrable
  have hI2 : Integrable (fun x => μ[A|m] x * h x) μ := (hAc.mul hhb).integrable
  simp only [sub_mul]
  rw [integral_sub hI1 hI2, e1, sub_self]

theorem measurable_obsMap_sigV (P : ℂ →L[ℝ] E) : Measurable[sigV P] (obsMap P) :=
  Measurable.of_comap_le le_rfl

theorem sigV_le' (P : ℂ →L[ℝ] E) : sigV P ≤ (inferInstance : MeasurableSpace Om) := sigV_le P

instance (P : ℂ →L[ℝ] E) : SigmaFinite (mS.trim (sigV_le P)) := by
  infer_instance

/-- **Orthogonality under the noisy law**: `E[(A - E[A | s, V]) Ψ(s, V, ζ)] = 0`. -/
theorem nuR_condExp_orth (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) {A : Om → ℝ} (hA : AB mS A)
    {Ψ : St × ℝ × E → E → ℝ} (hΨm : Measurable (Function.uncurry Ψ))
    (hI : Integrable (fun q : Om × E => Ψ (obsMap P q.1) q.2) (nuR E r)) {B : ℝ}
    (hB : ∀ p, |∫ ζ, Ψ p ζ ∂(gaussM E r)| ≤ B) :
    ∫ q, (A q.1 - mS[A|sigV P] q.1) * Ψ (obsMap P q.1) q.2 ∂(nuR E r) = 0 := by
  have := gaussM_prob (E := E) hr
  have hAc := hA.condExp (sigV_le P)
  obtain ⟨hAcm, CA, hCA⟩ := hA.sub hAc
  have hprod : Integrable (fun q : Om × E => (A q.1 - mS[A|sigV P] q.1) * Ψ (obsMap P q.1) q.2)
      (nuR E r) := by
    refine hI.bdd_mul (c := CA) ?_ ?_
    · exact hAcm.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (μ := mS) (ν := gaussM E r))
    · have := (Measure.quasiMeasurePreserving_fst (μ := mS) (ν := gaussM E r)).ae hCA
      filter_upwards [this] with q hq
      rw [Real.norm_eq_abs]; exact hq
  unfold nuR at hprod ⊢
  rw [integral_prod _ hprod]
  set ψ : St × ℝ × E → ℝ := fun p => ∫ ζ, Ψ p ζ ∂(gaussM E r)
  have hψm : Measurable ψ :=
    (hΨm.stronglyMeasurable.integral_prod_right' (ν := gaussM E r)).measurable
  have e : ∀ ω : Om, ∫ ζ, (A ω - mS[A|sigV P] ω) * Ψ (obsMap P ω) ζ ∂(gaussM E r) =
      (A ω - mS[A|sigV P] ω) * ψ (obsMap P ω) := fun ω => integral_const_mul _ _
  simp only [e]
  refine integral_condExp_orth (sigV_le P) hA ?_ ?_
  · exact (hψm.comp (measurable_obsMap_sigV P)).stronglyMeasurable
  · exact AB.of_bound (hψm.comp (measurable_obsMap P)) fun ω => hB _

/-- **The posterior mean is the conditional mean of the noise**: `E[⟪Ψ(s, Q), Z - M⟫] = 0`. -/
theorem nuR_posterior_orth (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) {Ψ : St → ℝ → E → E}
    (hΨm : ∀ k, Measurable (Function.uncurry (Ψ k))) {C : ℝ} {p : ℕ}
    (hΨb : ∀ k, ∀ y ∈ U01, ∀ z, ‖Ψ k y z‖ ≤ C * (1 + ‖z‖) ^ p) :
    ∫ q, ⟪Ψ q.1.1 q.1.2.2 (Qn P q), r⁻¹ • (Qn P q - obsV P q.1) - Mn P q.1.1 r q.1.2.2 (Qn P q)⟫
      ∂(nuR E r) = 0 := by
  have hRb : ∀ k, 0 ≤ Rb P := fun k => (norm_nonneg _).trans (norm_Vf_le P k 0 0)
  set F : Om → E → ℝ := fun ω z => ⟪Ψ ω.1 ω.2.2 z, r⁻¹ • (z - obsV P ω) - Mn P ω.1 r ω.2.2 z⟫
  have hFm : Measurable (Function.uncurry F) := by
    have hΨ := measurable_stateE hΨm
    have hM := measurable_stateE (G := fun k y z => Mn P k r y z) fun k => measurable_Mn2 P k r
    have hV : Measurable fun q : Om × E => obsV P q.1 := (measurable_obsV P).comp measurable_fst
    exact Measurable.inner (𝕜 := ℝ) hΨ (((measurable_snd.sub hV).const_smul r⁻¹).sub hM)
  have hFb : ∀ ω : Om, ω.2.1 ∈ U01 → ω.2.2 ∈ U01 → ∀ z, |F ω z| ≤
      (|C| * (2 * (1 + Rb P) / r)) * (1 + ‖z‖) ^ (p + 1) := by
    intro ω _ hy z
    have h1 := hΨb ω.1 ω.2.2 hy z
    have hw : ‖r⁻¹ • (z - obsV P ω) - Mn P ω.1 r ω.2.2 z‖ ≤ 2 * (1 + Rb P) / r * (1 + ‖z‖) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
      have h2 := norm_sub_Vf_le P ω.1 ω.2.2 ω.2.1 z
      have h3 := norm_Mn_le_crude P ω.1 hr hy z
      have h4 := norm_add_le_poly (Rb P) (hRb ω.1) z
      calc r⁻¹ * ‖z - obsV P ω‖ + ‖Mn P ω.1 r ω.2.2 z‖ ≤ r⁻¹ * (‖z‖ + Rb P) + (‖z‖ + Rb P) / r :=
            add_le_add (mul_le_mul_of_nonneg_left h2 (inv_pos.2 hr).le) h3
        _ = 2 * (‖z‖ + Rb P) / r := by ring
        _ ≤ 2 * ((1 + Rb P) * (1 + ‖z‖)) / r := by gcongr
        _ = _ := by ring
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖Ψ ω.1 ω.2.2 z‖ * ‖r⁻¹ • (z - obsV P ω) - Mn P ω.1 r ω.2.2 z‖
        ≤ (|C| * (1 + ‖z‖) ^ p) * (2 * (1 + Rb P) / r * (1 + ‖z‖)) :=
          mul_le_mul (h1.trans (by gcongr; exact le_abs_self C)) hw (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hconv := integral_nuR_explicit P hr hFm hFb
  have hQ : ∀ q : Om × E, ⟪Ψ q.1.1 q.1.2.2 (Qn P q), r⁻¹ • (Qn P q - obsV P q.1) -
      Mn P q.1.1 r q.1.2.2 (Qn P q)⟫ = F q.1 (Qn P q) := fun q => rfl
  simp only [hQ]
  rw [hconv]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
  obtain ⟨hΦ, hΦy, hΦz⟩ := mu3_slices P k hr (measurable_kernelF P k r hFm) (kernel_bound_of hr hFb)
  unfold mu3 at hΦ ⊢
  rw [integral_prod _ hΦ]
  refine (setIntegral_congr_fun measurableSet_U01 fun y hy => ?_).trans (integral_zero _ _)
  rw [integral_prod_symm _ (hΦy y hy)]
  refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans (integral_zero _ _)
  simp only
  -- the inner `x`-integral vanishes
  have hH := Hn_pos P k hr hy z
  have hint1 : IntegrableOn (fun x => Kn P k r y x z • (r⁻¹ • (z - Vf P k y x) - Mn P k r y z)) U01 := by
    have hN : IntegrableOn (fun x => Kn P k r y x z • (z - Vf P k y x)) U01 := by
      refine Integrable.of_bound ((measurable_Kn_x P k r y z).smul
        (measurable_const.sub (measurable_Vf P k y))).aestronglyMeasurable
        (1 / Real.log 2 * gc E r * (‖z‖ + Rb P)) ?_
      filter_upwards [ae_restrict_mem measurableSet_U01] with x hx
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Kn_pos P k hr hx.1.le hy.1.le z)]
      exact mul_le_mul (Kn_le P k hr hx.1.le hy.1.le z) (norm_sub_Vf_le P k y x z) (norm_nonneg _)
        (by have := gc_pos (E := E) hr.ne'; have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
            have := hRb k; positivity)
    have := (hN.smul (r⁻¹)).sub ((integrableOn_Kn P k hr hy.1.le z).smul_const (Mn P k r y z))
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, Pi.smul_apply]
    rw [smul_comm r⁻¹ (Kn P k r y x z), ← smul_sub]
  have e1 : ∫ x in U01, Kn P k r y x z * F (k, (x, y)) z =
      ⟪Ψ k y z, ∫ x in U01, Kn P k r y x z • (r⁻¹ • (z - Vf P k y x) - Mn P k r y z)⟫ := by
    have := ((innerSL ℝ (Ψ k y z)).integral_comp_comm hint1)
    simp only [innerSL_apply_apply, inner_smul_right] at this
    rw [← this]
    rfl
  have e2 : ∫ x in U01, Kn P k r y x z • (r⁻¹ • (z - Vf P k y x) - Mn P k r y z) = 0 := by
    have hN : IntegrableOn (fun x => Kn P k r y x z • (z - Vf P k y x)) U01 := by
      refine Integrable.of_bound ((measurable_Kn_x P k r y z).smul
        (measurable_const.sub (measurable_Vf P k y))).aestronglyMeasurable
        (1 / Real.log 2 * gc E r * (‖z‖ + Rb P)) ?_
      filter_upwards [ae_restrict_mem measurableSet_U01] with x hx
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Kn_pos P k hr hx.1.le hy.1.le z)]
      exact mul_le_mul (Kn_le P k hr hx.1.le hy.1.le z) (norm_sub_Vf_le P k y x z) (norm_nonneg _)
        (by have := gc_pos (E := E) hr.ne'; have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
            have := hRb k; positivity)
    have e : (fun x => Kn P k r y x z • (r⁻¹ • (z - Vf P k y x) - Mn P k r y z)) =
        fun x => r⁻¹ • (Kn P k r y x z • (z - Vf P k y x)) - Kn P k r y x z • Mn P k r y z := by
      funext x; rw [smul_sub, smul_comm]
    have hA : IntegrableOn (fun x => r⁻¹ • (Kn P k r y x z • (z - Vf P k y x))) U01 := hN.smul _
    have hB : IntegrableOn (fun x => Kn P k r y x z • Mn P k r y z) U01 :=
      (integrableOn_Kn P k hr hy.1.le z).smul_const _
    rw [e, integral_sub hA hB, integral_smul, integral_smul_const]
    change r⁻¹ • Nn P k r y z - Hn P k r y z • Mn P k r y z = 0
    unfold Mn
    rw [smul_smul, sub_eq_zero]
    congr 1
    field_simp
  rw [e1, e2, inner_zero_right]

end RiemannCurve
