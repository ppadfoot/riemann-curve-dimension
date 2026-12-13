import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # Tools for conditional expectations

Transport of conditional expectations under measure preserving maps, invariance under
null modifications of the σ-algebra, conditional variances and the law of total variance
(in the form of an inequality), all for a.e. bounded real functions. -/
noncomputable section
namespace RiemannCurve
open MeasureTheory Filter Set
open scoped ENNReal

section CondTools
variable {α : Type*} {m m' m1 m2 m0 : MeasurableSpace α} {μ : Measure α}

/-- A.e. strongly measurable and a.e. bounded. -/
def AB (μ : Measure α) (f : α → ℝ) : Prop :=
  AEStronglyMeasurable f μ ∧ ∃ C, ∀ᵐ x ∂μ, |f x| ≤ C

theorem AB.integrable [IsFiniteMeasure μ] {f : α → ℝ} (hf : AB μ f) : Integrable f μ := by
  obtain ⟨h1, C, hC⟩ := hf
  exact Integrable.of_bound h1 C (by simpa [Real.norm_eq_abs] using hC)

theorem AB.add {f g : α → ℝ} (hf : AB μ f) (hg : AB μ g) : AB μ (f + g) := by
  obtain ⟨h1, C, hC⟩ := hf; obtain ⟨h2, D, hD⟩ := hg
  refine ⟨h1.add h2, C + D, ?_⟩
  filter_upwards [hC, hD] with x hx hy
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem AB.neg {f : α → ℝ} (hf : AB μ f) : AB μ (-f) := by
  obtain ⟨h1, C, hC⟩ := hf
  exact ⟨h1.neg, C, by filter_upwards [hC] with x hx; simpa using hx⟩

theorem AB.sub {f g : α → ℝ} (hf : AB μ f) (hg : AB μ g) : AB μ (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem AB.mul {f g : α → ℝ} (hf : AB μ f) (hg : AB μ g) : AB μ (f * g) := by
  obtain ⟨h1, C, hC⟩ := hf; obtain ⟨h2, D, hD⟩ := hg
  refine ⟨h1.mul h2, |C| * |D|, ?_⟩
  filter_upwards [hC, hD] with x hx hy
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul (hx.trans (le_abs_self C)) (hy.trans (le_abs_self D)) (abs_nonneg _)
    (abs_nonneg _)

theorem AB.pow2 {f : α → ℝ} (hf : AB μ f) : AB μ (f ^ 2) := by
  rw [sq]; exact hf.mul hf

theorem AB.const (c : ℝ) : AB μ (fun _ => c) :=
  ⟨aestronglyMeasurable_const, |c|, Eventually.of_forall fun _ => le_rfl⟩

theorem AB.of_bound {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : AB μ f :=
  ⟨hf.aestronglyMeasurable, C, Eventually.of_forall hC⟩

theorem AB.congr {f g : α → ℝ} (hf : AB μ f) (h : f =ᵐ[μ] g) : AB μ g := by
  obtain ⟨h1, C, hC⟩ := hf
  exact ⟨h1.congr h, C, by filter_upwards [hC, h] with x hx hx' using hx' ▸ hx⟩

theorem AB.condExp (hm : m ≤ m0) {f : α → ℝ} (hf : AB μ f) :
    AB μ (μ[f|m]) := by
  obtain ⟨-, C, hC⟩ := hf
  refine ⟨(stronglyMeasurable_condExp.mono hm).aestronglyMeasurable, max C 0, ?_⟩
  have hC' : ∀ᵐ x ∂μ, |f x| ≤ (Real.toNNReal C : ℝ) := by
    filter_upwards [hC] with x hx using hx.trans (Real.le_coe_toNNReal C)
  filter_upwards [ae_bdd_condExp_of_ae_bdd (m := m) hC'] with x hx
  exact hx.trans (by simp [Real.coe_toNNReal'])

/-- Pull-out of a bounded `m`-measurable factor. -/
theorem condExp_mul_left' [IsFiniteMeasure μ] {f g : α → ℝ}
    (hf : StronglyMeasurable[m] f) (hfb : AB μ f) (hg : AB μ g) :
    μ[f * g|m] =ᵐ[μ] f * μ[g|m] :=
  condExp_mul_of_stronglyMeasurable_left hf (hfb.mul hg).integrable hg.integrable

/-- Set integrals of `g ∘ T` over preimages, for measure preserving `T`. -/
theorem setIntegral_preimage_mp {T : α → α} (hT : MeasurePreserving T μ μ) {g : α → ℝ}
    (hg : AEStronglyMeasurable g μ) {t : Set α} (ht : MeasurableSet t) :
    ∫ x in T ⁻¹' t, g (T x) ∂μ = ∫ x in t, g x ∂μ := by
  rw [← integral_indicator (hT.measurable ht), ← integral_indicator ht]
  have e : (T ⁻¹' t).indicator (fun x => g (T x)) = fun x => t.indicator g (T x) := by
    funext x; exact indicator_comp_right (g := g) (s := t) T (x := x)
  rw [e, ← integral_map hT.aemeasurable (by rw [hT.map_eq]; exact hg.indicator ht), hT.map_eq]

/-- **Transport of conditional expectations** under a measure preserving map. -/
theorem condExp_comp_mp [IsFiniteMeasure μ] {T : α → α} (hT : MeasurePreserving T μ μ)
    (hm : m ≤ m0) {f : α → ℝ} (hf : Integrable f μ) :
    μ[f ∘ T | m.comap T] =ᵐ[μ] μ[f|m] ∘ T := by
  have hmT : m.comap T ≤ m0 := fun s ⟨t, ht, e⟩ => e ▸ hT.measurable (hm t ht)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hmT (hT.integrable_comp_of_integrable hf)
    (fun s _ _ => (hT.integrable_comp_of_integrable integrable_condExp).integrableOn) ?_ ?_
  · rintro s ⟨t, ht, rfl⟩ _
    simp only [Function.comp_apply]
    rw [setIntegral_preimage_mp hT (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
      (hm t ht), setIntegral_condExp hm hf ht,
      setIntegral_preimage_mp hT hf.aestronglyMeasurable (hm t ht)]
  · exact (stronglyMeasurable_condExp.comp_measurable
      (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

/-- Sets agreeing a.e. with an `m`-measurable set. -/
def aeSigma (m : MeasurableSpace α) (μ : @Measure α m0) : MeasurableSpace α where
  MeasurableSet' s := ∃ t, MeasurableSet[m] t ∧ s =ᵐ[μ] t
  measurableSet_empty := ⟨∅, @MeasurableSet.empty _ m, EventuallyEq.rfl⟩
  measurableSet_compl s := fun ⟨t, ht, hst⟩ => ⟨tᶜ, ht.compl, hst.compl⟩
  measurableSet_iUnion f hf := by
    choose t ht hft using hf
    exact ⟨⋃ i, t i, MeasurableSet.iUnion ht, Filter.EventuallyEq.countable_iUnion hft⟩

theorem le_aeSigma (m : MeasurableSpace α) (μ : @Measure α m0) : m ≤ aeSigma m μ :=
  fun s hs => ⟨s, hs, EventuallyEq.rfl⟩

theorem comap_le_aeSigma {β : Type*} [MeasurableSpace β] {Φ Ψ : α → β}
    (hΨ : Measurable[m] Ψ) (h : Φ =ᵐ[μ] Ψ) :
    MeasurableSpace.comap Φ inferInstance ≤ aeSigma m μ := by
  rintro s ⟨B, hB, rfl⟩
  exact ⟨Ψ ⁻¹' B, hΨ hB, h.preimage B⟩

/-- Conditional expectations do not see null modifications of the σ-algebra. -/
theorem condExp_ae_sigma [IsFiniteMeasure μ] (hm' : m' ≤ m)
    (hm : m ≤ m0) (hle : m ≤ aeSigma m' μ) (f : α → ℝ) : μ[f|m] =ᵐ[μ] μ[f|m'] := by
  by_cases hf : Integrable f μ
  · symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hf
      (fun s _ _ => integrable_condExp.integrableOn) ?_
      (stronglyMeasurable_condExp.mono hm').aestronglyMeasurable
    intro s hs _
    obtain ⟨t, ht, hst⟩ := hle s hs
    rw [setIntegral_congr_set hst, setIntegral_congr_set hst,
      setIntegral_condExp (hm'.trans hm) hf ht]
  · rw [condExp_of_not_integrable hf, condExp_of_not_integrable hf]

/-- Conditional variance. -/
def cvar (μ : Measure α) (m : MeasurableSpace α) (X : α → ℝ) : α → ℝ :=
  μ[(X - μ[X|m]) ^ 2|m]

theorem cvar_nonneg (X : α → ℝ) : 0 ≤ᵐ[μ] cvar μ m X :=
  condExp_nonneg (Eventually.of_forall fun x => by simp only [Pi.zero_apply, Pi.pow_apply]; exact sq_nonneg _)

theorem stronglyMeasurable_cvar (X : α → ℝ) :
    StronglyMeasurable[m] (cvar μ m X) := stronglyMeasurable_condExp

theorem AB.cvar (hm : m ≤ m0) {X : α → ℝ} (hX : AB μ X) :
    AB μ (cvar μ m X) := ((hX.sub (hX.condExp hm)).pow2).condExp hm

/-- Conditional best approximation. -/
theorem cvar_le_sq [IsFiniteMeasure μ] (h12 : m1 ≤ m2) (hm2 : m2 ≤ m0)
    {X : α → ℝ} (hX : AB μ X) :
    cvar μ m2 X ≤ᵐ[μ] μ[(X - μ[X|m1]) ^ 2|m2] := by
  set a := μ[X|m1]
  set b := μ[X|m2]
  have ha := hX.condExp (m := m1) (h12.trans hm2)
  have hb := hX.condExp (m := m2) hm2
  have hsa : StronglyMeasurable[m2] a := stronglyMeasurable_condExp.mono h12
  have hsb : StronglyMeasurable[m2] b := stronglyMeasurable_condExp
  have hdiff : (X - a) ^ 2 - (X - b) ^ 2 = (b - a) * ((X - a) + (X - b)) := by
    funext x; simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, Pi.add_apply]; ring
  have h1 : μ[(X - a) ^ 2|m2] - μ[(X - b) ^ 2|m2] =ᵐ[μ] μ[(X - a) ^ 2 - (X - b) ^ 2|m2] :=
    (condExp_sub (hX.sub ha).pow2.integrable (hX.sub hb).pow2.integrable m2).symm
  have h2 : μ[(b - a) * ((X - a) + (X - b))|m2] =ᵐ[μ] (b - a) * μ[(X - a) + (X - b)|m2] :=
    condExp_mul_left' (hsb.sub hsa) (hb.sub ha) ((hX.sub ha).add (hX.sub hb))
  have h3 : μ[(X - a) + (X - b)|m2] =ᵐ[μ] (b - a) + (b - b) := by
    have e1 : μ[X - a|m2] =ᵐ[μ] b - a := by
      filter_upwards [condExp_sub hX.integrable ha.integrable m2,
        (condExp_of_stronglyMeasurable hm2 hsa ha.integrable).symm.eventuallyEq] with x hx hx'
      simp only [Pi.sub_apply] at hx ⊢; rw [hx, ← hx']
    have e2 : μ[X - b|m2] =ᵐ[μ] b - b := by
      filter_upwards [condExp_sub hX.integrable hb.integrable m2,
        (condExp_of_stronglyMeasurable hm2 hsb hb.integrable).symm.eventuallyEq] with x hx hx'
      simp only [Pi.sub_apply] at hx ⊢; rw [hx, ← hx']
    filter_upwards [condExp_add (hX.sub ha).integrable (hX.sub hb).integrable m2, e1, e2]
      with x hx h1 h2
    simp only [Pi.add_apply] at hx ⊢; rw [hx, h1, h2]
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  have : μ[(X - a) ^ 2|m2] x - μ[(X - b) ^ 2|m2] x = (b x - a x) ^ 2 := by
    have := hx1; simp only [Pi.sub_apply] at this
    rw [this, hdiff, hx2]; simp only [Pi.mul_apply]; rw [hx3]
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  show μ[(X - b) ^ 2|m2] x ≤ μ[(X - a) ^ 2|m2] x
  nlinarith [sq_nonneg (b x - a x)]

/-- **Law of total variance** (inequality form). -/
theorem condExp_cvar_le [IsFiniteMeasure μ] (h12 : m1 ≤ m2)
    (hm2 : m2 ≤ m0) {X : α → ℝ} (hX : AB μ X) :
    μ[cvar μ m2 X|m1] ≤ᵐ[μ] cvar μ m1 X := by
  have ha := hX.condExp (m := m1) (h12.trans hm2)
  have hint : Integrable ((X - μ[X|m1]) ^ 2) μ := (hX.sub ha).pow2.integrable
  have hmono := condExp_mono (m := m1) (hX.cvar hm2).integrable integrable_condExp
    (cvar_le_sq h12 hm2 hX)
  filter_upwards [hmono, condExp_condExp_of_le (f := (X - μ[X|m1]) ^ 2) h12 hm2] with x hx hx'
  exact hx.trans (le_of_eq hx')

/-- Conditional variance of an affine function of `Y` with `m`-measurable coefficients. -/
theorem cvar_affine [IsFiniteMeasure μ] (hm : m ≤ m0)
    {X Y A l : α → ℝ} (hY : AB μ Y) (hA : StronglyMeasurable[m] A) (hAb : AB μ A)
    (hl : StronglyMeasurable[m] l) (hlb : AB μ l) (hX : X =ᵐ[μ] A + l * Y) :
    cvar μ m X =ᵐ[μ] l ^ 2 * cvar μ m Y := by
  have hXb : AB μ X := (hAb.add (hlb.mul hY)).congr hX.symm
  have hmY := hY.condExp (m := m) hm
  have e1 : μ[X|m] =ᵐ[μ] A + l * μ[Y|m] := by
    filter_upwards [condExp_congr_ae (m := m) hX, condExp_add hAb.integrable (hlb.mul hY).integrable m,
      (condExp_of_stronglyMeasurable hm hA hAb.integrable).symm.eventuallyEq,
      condExp_mul_left' hl hlb hY] with x h1 h2 h3 h4
    rw [h1, h2]; simp only [Pi.add_apply] at h3 ⊢; rw [← h3, h4]
  have e2 : (X - μ[X|m]) ^ 2 =ᵐ[μ] l ^ 2 * (Y - μ[Y|m]) ^ 2 := by
    filter_upwards [hX, e1] with x h1 h2
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2]; ring
  have hl2 : StronglyMeasurable[m] (l ^ 2) := hl.pow 2
  filter_upwards [condExp_congr_ae (m := m) e2,
    condExp_mul_left' hl2 hlb.pow2 (hY.sub hmY).pow2] with x h1 h2
  show μ[(X - μ[X|m]) ^ 2|m] x = (l ^ 2 * cvar μ m Y) x
  rw [h1, h2]; rfl

/-- A nonnegative function whose conditional expectation vanishes on an `m`-set vanishes
there a.e. -/
theorem ae_zero_of_condExp_zero [IsFiniteMeasure μ] (hm : m ≤ m0)
    {f : α → ℝ} (hf : AB μ f) (hf0 : 0 ≤ᵐ[μ] f) {s : Set α} (hs : MeasurableSet[m] s)
    (h : ∀ᵐ x ∂μ, x ∈ s → μ[f|m] x = 0) : ∀ᵐ x ∂μ, x ∈ s → f x = 0 := by
  have hint : ∫ x in s, f x ∂μ = 0 := by
    rw [← setIntegral_condExp hm hf.integrable hs]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h] with x hx hxs using hx hxs
  rw [setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hf0) hf.integrable.integrableOn,
    EventuallyEq, ae_restrict_iff' (hm s hs)] at hint
  exact hint

/-- **Kernel transfer.** If `X = A + l Y` with `m₂`-measurable coefficients and `l ≠ 0`, then
`Var(Y | m₂)` vanishes a.e. where `Var(X | m₁)` vanishes. -/
theorem cvar_zero_transfer [IsFiniteMeasure μ] (h12 : m1 ≤ m2)
    (hm2 : m2 ≤ m0) {X Y A l : α → ℝ} (hY : AB μ Y) (hA : StronglyMeasurable[m2] A)
    (hAb : AB μ A) (hl : StronglyMeasurable[m2] l) (hlb : AB μ l) (hl0 : ∀ᵐ x ∂μ, l x ≠ 0)
    (hX : X =ᵐ[μ] A + l * Y) : ∀ᵐ x ∂μ, cvar μ m1 X x = 0 → cvar μ m2 Y x = 0 := by
  have hXb : AB μ X := (hAb.add (hlb.mul hY)).congr hX.symm
  have hf : AB μ (l ^ 2 * cvar μ m2 Y) := hlb.pow2.mul (hY.cvar hm2)
  have hf0 : 0 ≤ᵐ[μ] l ^ 2 * cvar μ m2 Y := by
    filter_upwards [cvar_nonneg (μ := μ) (m := m2) Y] with x hx
    simp only [Pi.zero_apply, Pi.mul_apply, Pi.pow_apply] at hx ⊢; positivity
  have hs : MeasurableSet[m1] {x | cvar μ m1 X x = 0} :=
    (stronglyMeasurable_cvar (μ := μ) (m := m1) X).measurable (measurableSet_singleton 0)
  have hle : μ[l ^ 2 * cvar μ m2 Y|m1] ≤ᵐ[μ] cvar μ m1 X := by
    filter_upwards [condExp_congr_ae (m := m1) (cvar_affine hm2 hY hA hAb hl hlb hX).symm,
      condExp_cvar_le h12 hm2 hXb] with x h1 h2
    rw [h1]; exact h2
  have hz := ae_zero_of_condExp_zero (h12.trans hm2) hf hf0 hs (by
    filter_upwards [hle, condExp_nonneg (m := m1) hf0] with x h1 h2 hx
    exact le_antisymm (h1.trans (le_of_eq hx)) h2)
  filter_upwards [hz, hl0] with x h1 h2 hx
  have := h1 hx
  simp only [Pi.mul_apply, Pi.pow_apply] at this
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) h2
  · exact h

theorem cvar_ae_sigma [IsFiniteMeasure μ] (hm' : m' ≤ m) (hm : m ≤ m0) (hle : m ≤ aeSigma m' μ)
    (X : α → ℝ) : cvar μ m X =ᵐ[μ] cvar μ m' X := by
  have h1 := condExp_ae_sigma hm' hm hle X
  have h2 : (X - μ[X|m]) ^ 2 =ᵐ[μ] (X - μ[X|m']) ^ 2 := by
    filter_upwards [h1] with x hx; simp only [Pi.sub_apply, Pi.pow_apply, hx]
  exact (condExp_congr_ae h2).trans (condExp_ae_sigma hm' hm hle _)

theorem cvar_comp_mp [IsFiniteMeasure μ] {T : α → α} (hT : MeasurePreserving T μ μ)
    (hm : m ≤ m0) {X : α → ℝ} (hX : AB μ X) :
    cvar μ (m.comap T) (X ∘ T) =ᵐ[μ] cvar μ m X ∘ T := by
  have h1 := condExp_comp_mp hT hm hX.integrable
  have h2 : (X ∘ T - μ[X ∘ T|m.comap T]) ^ 2 =ᵐ[μ] ((X - μ[X|m]) ^ 2) ∘ T := by
    filter_upwards [h1] with x hx
    simp only [Pi.sub_apply, Pi.pow_apply, Function.comp_apply, hx]
  exact (condExp_congr_ae h2).trans
    (condExp_comp_mp hT hm (hX.sub (hX.condExp hm)).pow2.integrable)

/-- Conditional covariance. -/
def ccov (μ : Measure α) (m : MeasurableSpace α) (Y Z : α → ℝ) : α → ℝ :=
  μ[(Y - μ[Y|m]) * (Z - μ[Z|m])|m]

theorem cvar_eq_ccov (X : α → ℝ) : cvar μ m X = ccov μ m X X := by
  unfold cvar ccov; rw [sq]

theorem ccov_comm (Y Z : α → ℝ) : ccov μ m Y Z = ccov μ m Z Y := by
  unfold ccov; rw [mul_comm]

theorem stronglyMeasurable_ccov (Y Z : α → ℝ) : StronglyMeasurable[m] (ccov μ m Y Z) :=
  stronglyMeasurable_condExp

theorem AB.ccov (hm : m ≤ m0) {Y Z : α → ℝ} (hY : AB μ Y) (hZ : AB μ Z) :
    AB μ (ccov μ m Y Z) := ((hY.sub (hY.condExp hm)).mul (hZ.sub (hZ.condExp hm))).condExp hm

theorem ccov_ae_sigma [IsFiniteMeasure μ] (hm' : m' ≤ m) (hm : m ≤ m0) (hle : m ≤ aeSigma m' μ)
    (Y Z : α → ℝ) : ccov μ m Y Z =ᵐ[μ] ccov μ m' Y Z := by
  have h2 : (Y - μ[Y|m]) * (Z - μ[Z|m]) =ᵐ[μ] (Y - μ[Y|m']) * (Z - μ[Z|m']) := by
    filter_upwards [condExp_ae_sigma hm' hm hle Y, condExp_ae_sigma hm' hm hle Z] with x hx hx'
    simp only [Pi.sub_apply, Pi.mul_apply, hx, hx']
  exact (condExp_congr_ae h2).trans (condExp_ae_sigma hm' hm hle _)

theorem ccov_comp_mp [IsFiniteMeasure μ] {T : α → α} (hT : MeasurePreserving T μ μ)
    (hm : m ≤ m0) {Y Z : α → ℝ} (hY : AB μ Y) (hZ : AB μ Z) :
    ccov μ (m.comap T) (Y ∘ T) (Z ∘ T) =ᵐ[μ] ccov μ m Y Z ∘ T := by
  have h2 : (Y ∘ T - μ[Y ∘ T|m.comap T]) * (Z ∘ T - μ[Z ∘ T|m.comap T]) =ᵐ[μ]
      ((Y - μ[Y|m]) * (Z - μ[Z|m])) ∘ T := by
    filter_upwards [condExp_comp_mp hT hm hY.integrable, condExp_comp_mp hT hm hZ.integrable]
      with x hx hx'
    simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, hx, hx']
  exact (condExp_congr_ae h2).trans (condExp_comp_mp hT hm
    ((hY.sub (hY.condExp hm)).mul (hZ.sub (hZ.condExp hm))).integrable)

/-- Bilinearity of the conditional covariance with constant coefficients. -/
theorem ccov_bilin [IsFiniteMeasure μ] (hm : m ≤ m0) {Y1 Y2 : α → ℝ} (h1 : AB μ Y1)
    (h2 : AB μ Y2) (a1 a2 b1 b2 : ℝ) :
    ccov μ m (fun x => a1 * Y1 x + a2 * Y2 x) (fun x => b1 * Y1 x + b2 * Y2 x) =ᵐ[μ]
      fun x => a1 * b1 * ccov μ m Y1 Y1 x + a1 * b2 * ccov μ m Y1 Y2 x +
        a2 * b1 * ccov μ m Y2 Y1 x + a2 * b2 * ccov μ m Y2 Y2 x := by
  set d1 := Y1 - μ[Y1|m]
  set d2 := Y2 - μ[Y2|m]
  have hd1 : AB μ d1 := h1.sub (h1.condExp hm)
  have hd2 : AB μ d2 := h2.sub (h2.condExp hm)
  have hlin : ∀ c1 c2 : ℝ, μ[fun x => c1 * Y1 x + c2 * Y2 x|m] =ᵐ[μ]
      fun x => c1 * μ[Y1|m] x + c2 * μ[Y2|m] x := by
    intro c1 c2
    have e : (fun x => c1 * Y1 x + c2 * Y2 x) = c1 • Y1 + c2 • Y2 := by
      funext x; simp [smul_eq_mul]
    rw [e]
    filter_upwards [condExp_add (h1.integrable.smul c1) (h2.integrable.smul c2) m,
      condExp_smul (m := m) (μ := μ) c1 Y1, condExp_smul (m := m) (μ := μ) c2 Y2] with x hx hx1 hx2
    rw [hx, Pi.add_apply, hx1, hx2]; simp [smul_eq_mul]
  have hprod : (fun x => a1 * Y1 x + a2 * Y2 x) - μ[fun x => a1 * Y1 x + a2 * Y2 x|m] =ᵐ[μ]
      fun x => a1 * d1 x + a2 * d2 x := by
    filter_upwards [hlin a1 a2] with x hx
    simp only [Pi.sub_apply, hx, d1, d2]; ring
  have hprod' : (fun x => b1 * Y1 x + b2 * Y2 x) - μ[fun x => b1 * Y1 x + b2 * Y2 x|m] =ᵐ[μ]
      fun x => b1 * d1 x + b2 * d2 x := by
    filter_upwards [hlin b1 b2] with x hx
    simp only [Pi.sub_apply, hx, d1, d2]; ring
  have hexp : ((fun x => a1 * Y1 x + a2 * Y2 x) - μ[fun x => a1 * Y1 x + a2 * Y2 x|m]) *
      ((fun x => b1 * Y1 x + b2 * Y2 x) - μ[fun x => b1 * Y1 x + b2 * Y2 x|m]) =ᵐ[μ]
      (a1 * b1) • (d1 * d1) + (a1 * b2) • (d1 * d2) + (a2 * b1) • (d2 * d1) +
        (a2 * b2) • (d2 * d2) := by
    filter_upwards [hprod, hprod'] with x hx hx'
    simp only [Pi.mul_apply, hx, hx', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have i11 := (hd1.mul hd1).integrable
  have i12 := (hd1.mul hd2).integrable
  have i21 := (hd2.mul hd1).integrable
  have i22 := (hd2.mul hd2).integrable
  refine (condExp_congr_ae hexp).trans ?_
  filter_upwards [condExp_add (((i11.smul (a1 * b1)).add (i12.smul (a1 * b2))).add
      (i21.smul (a2 * b1))) (i22.smul (a2 * b2)) m,
    condExp_add ((i11.smul (a1 * b1)).add (i12.smul (a1 * b2))) (i21.smul (a2 * b1)) m,
    condExp_add (i11.smul (a1 * b1)) (i12.smul (a1 * b2)) m,
    condExp_smul (m := m) (μ := μ) (a1 * b1) (d1 * d1),
    condExp_smul (m := m) (μ := μ) (a1 * b2) (d1 * d2),
    condExp_smul (m := m) (μ := μ) (a2 * b1) (d2 * d1),
    condExp_smul (m := m) (μ := μ) (a2 * b2) (d2 * d2)] with x e1 e2 e3 e4 e5 e6 e7
  rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, Pi.add_apply, e4, e5, e6, e7]
  simp only [Pi.smul_apply, smul_eq_mul, ccov, d1, d2]

theorem condExp_lin3 [IsFiniteMeasure μ] {f g h : α → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hh : Integrable h μ) (a b c : ℝ) :
    μ[fun x => a * f x + b * g x + c * h x|m] =ᵐ[μ]
      fun x => a * μ[f|m] x + b * μ[g|m] x + c * μ[h|m] x := by
  have e : (fun x => a * f x + b * g x + c * h x) = a • f + b • g + c • h := by
    funext x; simp [smul_eq_mul]
  rw [e]
  filter_upwards [condExp_add ((hf.smul a).add (hg.smul b)) (hh.smul c) m,
    condExp_add (hf.smul a) (hg.smul b) m, condExp_smul (m := m) (μ := μ) a f,
    condExp_smul (m := m) (μ := μ) b g, condExp_smul (m := m) (μ := μ) c h] with x e1 e2 e3 e4 e5
  rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, e4, e5]; simp [smul_eq_mul]

end CondTools
end RiemannCurve
