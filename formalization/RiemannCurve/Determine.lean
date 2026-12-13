import RiemannCurve.Rank2
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Rank zero determines the argument

If the parameter derivative `G` is a.e. a function of `(s, V)`, then by Lemma 3.3 the
argument `x` is a.e. a Borel function of `(s, V)`. -/
noncomputable section
namespace RiemannCurve
open Set MeasureTheory Filter Topology
open scoped ENNReal

section General
variable {α : Type*} {m m0 : MeasurableSpace α} {μ : Measure α}

/-- A vanishing conditional variance forces equality with the conditional expectation. -/
theorem eq_condExp_of_cvar_zero [IsFiniteMeasure μ] (hm : m ≤ m0) {X : α → ℝ} (hX : AB μ X)
    (h : ∀ᵐ x ∂μ, cvar μ m X x = 0) : X =ᵐ[μ] μ[X|m] := by
  have hi : Integrable ((X - μ[X|m]) ^ 2) μ := (hX.sub (hX.condExp hm)).pow2.integrable
  have hint : ∫ x, ((X - μ[X|m]) ^ 2) x ∂μ = 0 := by
    rw [← integral_condExp hm]
    exact integral_eq_zero_of_ae h
  have h0 := (integral_eq_zero_iff_of_nonneg (fun x => by
    simp only [Pi.zero_apply, Pi.pow_apply]; exact sq_nonneg _) hi).1 hint
  filter_upwards [h0] with x hx
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.zero_apply] at hx
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)

/-- Functions measurable for `comap Φ` are constant on the fibres of `Φ`. -/
theorem fibre_const {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {Φ : α → β} {g : α → γ}
    (hg : Measurable[MeasurableSpace.comap Φ inferInstance] g) {a b : α} (h : Φ a = Φ b) :
    g a = g b := by
  obtain ⟨B, -, e⟩ := hg (measurableSet_singleton (g a))
  have ha : a ∈ g ⁻¹' {g a} := rfl
  rw [← e] at ha
  have hb : b ∈ Φ ⁻¹' B := by simp only [mem_preimage] at ha ⊢; rw [← h]; exact ha
  rw [e] at hb; exact hb.symm

end General

/-! ### The null set of Lemma 3.3 on the natural extension -/

/-- Points with a second argument of equal value and equal parameter derivative. -/
def BadL (L : ℂ →L[ℝ] ℝ) : Set Om :=
  {ω | ω.2.1 ∈ Icc (0 : ℝ) 1 ∧ ω.2.2 ∈ Icc (0 : ℝ) 1 ∧ ∃ z ∈ Icc (0 : ℝ) 1, z ≠ ω.2.1 ∧
    (L.comp (omapL ω.1)) (Dn 0 ω.1.i ω.2.2 z) = (L.comp (omapL ω.1)) (Dn 0 ω.1.i ω.2.2 ω.2.1) ∧
    (L.comp (omapL ω.1)) (Dn 1 ω.1.i ω.2.2 z) = (L.comp (omapL ω.1)) (Dn 1 ω.1.i ω.2.2 ω.2.1)}

theorem nu_ac : nu ≪ volume := by
  unfold nu
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

theorem mS_BadL {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) : mS (BadL L) = 0 := by
  set N : St → Set (ℝ × ℝ) := fun k => toMeasurable volume {p : ℝ × ℝ | (k, p) ∈ BadL L}
  have hN : ∀ k, nu (N k) = 0 := fun k => nu_ac (by
    rw [measure_toMeasurable]
    exact lemma_tangent k.i (comp_omapL_ne_zero hL k))
  have hsub : BadL L ⊆ ⋃ k, ({k} : Set St) ×ˢ N k := by
    intro ω hω
    exact mem_iUnion.2 ⟨ω.1, ⟨rfl, subset_toMeasurable _ _ (show (ω.1, ω.2) ∈ BadL L from hω)⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
  rw [mS, Measure.prod_prod, hN, mul_zero]

/-! ### Injectivity of the observation and the inverse map -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- **Rank zero determines the argument.** If `G` agrees a.e. with a `σ(s,V)`-measurable
function, then `x` is a.e. a Borel function of `(s, V)`. -/
theorem x_determined (P : ℂ →L[ℝ] E) {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0)
    (hPL : ∀ z z' : ℂ, P z = P z' → L z = L z') {g : Om → E} (hgm : Measurable[sigV P] g)
    (hg : obsG P =ᵐ[mS] g) :
    ∃ ξ : St × ℝ × E → ℝ, Measurable ξ ∧ ∀ᵐ ω ∂mS, ω.2.1 = ξ (obsMap P ω) := by
  -- a measurable good set of full measure
  set Nb := toMeasurable mS (BadL L)
  have hNb : mS Nb = 0 := by rw [measure_toMeasurable]; exact mS_BadL hL
  set A : Set Om := {ω | ω.2.1 ∈ U01 ∧ ω.2.2 ∈ U01 ∧ obsG P ω = g ω} ∩ Nbᶜ
  have hgm' : Measurable g := hgm.mono (sigV_le P) le_rfl
  have hA : MeasurableSet A := by
    refine MeasurableSet.inter ?_ (measurableSet_toMeasurable _ _).compl
    refine (measurable_snd.fst measurableSet_Ioo).inter
      ((measurable_snd.snd measurableSet_Ioo).inter ?_)
    exact measurableSet_eq_fun (measurable_obsG P) hgm'
  have hAfull : ∀ᵐ ω ∂mS, ω ∈ A := by
    have hc : ∀ᵐ ω ∂mS, ω ∉ Nb := by
      rw [ae_iff]; simp only [not_not]; exact hNb
    filter_upwards [ae_U01, hg, hc] with ω ⟨hx, hy⟩ h1 h2 using ⟨⟨hx, hy, h1⟩, h2⟩
  -- injectivity on each state slice
  have hinj : ∀ ω ∈ A, ∀ ω' ∈ A, obsMap P ω = obsMap P ω' → ω = ω' := by
    intro ω hω ω' hω' he
    have hk : ω.1 = ω'.1 := congrArg (fun q : St × ℝ × E => q.1) he
    have hy : ω.2.2 = ω'.2.2 := congrArg (fun q => q.2.1) he
    have hV : obsV P ω = obsV P ω' := congrArg (fun q => q.2.2) he
    have hG : obsG P ω = obsG P ω' := by
      rw [hω.1.2.2, hω'.1.2.2]; exact fibre_const hgm he
    obtain ⟨⟨hx, hy0, -⟩, hgood⟩ := hω
    obtain ⟨⟨hx', -, -⟩, -⟩ := hω'
    by_contra hne
    have hxx : ω'.2.1 ≠ ω.2.1 := by
      intro h; apply hne; exact Prod.ext hk (Prod.ext h.symm hy)
    apply hgood
    apply subset_toMeasurable
    have hxI : ω.2.1 ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    have hx'I : ω'.2.1 ∈ Icc (0 : ℝ) 1 := ⟨hx'.1.le, hx'.2.le⟩
    have hyI : ω.2.2 ∈ Icc (0 : ℝ) 1 := ⟨hy0.1.le, hy0.2.le⟩
    refine ⟨hxI, hyI, ω'.2.1, hx'I, hxx, ?_, ?_⟩
    · have := hPL _ _ hV
      simp only [obsV, Fy, clamp01_of_mem hxI, clamp01_of_mem hx'I, clamp01_of_mem hyI] at this
      rw [hk, hy, clamp01_of_mem (hy ▸ hyI)] at this
      simp only [ContinuousLinearMap.comp_apply, omapL_apply]
      rw [hk, hy]; exact this.symm
    · have := hPL _ _ hG
      simp only [obsG, Fy, clamp01_of_mem hxI, clamp01_of_mem hx'I, clamp01_of_mem hyI] at this
      rw [hk, hy, clamp01_of_mem (hy ▸ hyI)] at this
      simp only [ContinuousLinearMap.comp_apply, omapL_apply]
      rw [hk, hy]; exact this.symm
  -- the inverse map on each slice, via Lusin–Souslin
  have hslice : ∀ k : St, ∃ ξk : ℝ × E → ℝ, Measurable ξk ∧
      ∀ p : ℝ × ℝ, (k, p) ∈ A → ξk (p.2, obsV P (k, p)) = p.1 := by
    intro k
    set Ak : Set (ℝ × ℝ) := {p | (k, p) ∈ A}
    have hAk : MeasurableSet Ak := measurable_prodMk_left hA
    have : StandardBorelSpace Ak := hAk.standardBorel
    set f : Ak → ℝ × E := fun p => (p.1.2, obsV P (k, p.1))
    have hf : Measurable f := by
      refine (measurable_snd.comp measurable_subtype_coe).prodMk ?_
      exact (measurable_obsV P).comp (measurable_prodMk_left.comp measurable_subtype_coe)
    have hfi : Function.Injective f := by
      intro p p' he
      have h1 : p.1.2 = p'.1.2 := congrArg Prod.fst he
      have h2 : obsV P (k, p.1) = obsV P (k, p'.1) := congrArg Prod.snd he
      have := hinj (k, p.1) p.2 (k, p'.1) p'.2 (by simp only [obsMap]; rw [h1, h2])
      exact Subtype.ext (congrArg Prod.snd this)
    obtain ⟨ξk, hξm, hξ⟩ := (hf.measurableEmbedding hfi).exists_measurable_extend
      (g := fun p : Ak => p.1.1) (measurable_fst.comp measurable_subtype_coe)
      (fun _ => ⟨0⟩)
    exact ⟨ξk, hξm, fun p hp => congrFun hξ ⟨p, hp⟩⟩
  choose ξk hξm hξ using hslice
  refine ⟨fun q => ξk q.1 q.2, measurable_from_prod_countable_right hξm, ?_⟩
  filter_upwards [hAfull] with ω hω
  exact (hξ ω.1 ω.2 hω).symm

/-- Rank zero for a real observation determines the argument. -/
theorem x_determined_one {ℓ : ℂ →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    (h0 : ∀ᵐ ω ∂mS, cvar mS (sigV ℓ) (obsG ℓ) ω = 0) :
    ∃ ξ : St × ℝ × ℝ → ℝ, Measurable ξ ∧ ∀ᵐ ω ∂mS, ω.2.1 = ξ (obsMap ℓ ω) :=
  x_determined ℓ hℓ (fun _ _ h => h)
    ((stronglyMeasurable_condExp (m := sigV ℓ) (μ := mS)).measurable)
    (eq_condExp_of_cvar_zero (sigV_le ℓ) (AB_obsG ℓ) h0)

/-- Rank zero for the planar observation determines the argument. -/
theorem x_determined_two (h0 : ∀ᵐ ω ∂mS, C11 ω = 0 ∧ C12 ω = 0 ∧ C22 ω = 0) :
    ∃ ξ : St × ℝ × ℂ → ℝ, Measurable ξ ∧ ∀ᵐ ω ∂mS, ω.2.1 = ξ (obsMap PV ω) := by
  have e1 := eq_condExp_of_cvar_zero (sigV_le PV) AB_G1
    (by filter_upwards [h0] with ω h; rw [cvar_eq_ccov]; exact h.1)
  have e2 := eq_condExp_of_cvar_zero (sigV_le PV) AB_G2
    (by filter_upwards [h0] with ω h; rw [cvar_eq_ccov]; exact h.2.2)
  set g : Om → ℂ := fun ω => (mS[G1|sV] ω : ℂ) + (mS[G2|sV] ω : ℂ) * Complex.I
  have hgm : Measurable[sigV PV] g := by
    have m1 := (stronglyMeasurable_condExp (m := sV) (μ := mS) (f := G1)).measurable
    have m2 := (stronglyMeasurable_condExp (m := sV) (μ := mS) (f := G2)).measurable
    exact (Complex.measurable_ofReal.comp m1).add
      ((Complex.measurable_ofReal.comp m2).mul measurable_const)
  refine x_determined PV (L := Complex.reCLM) ?_ (fun z z' h => by
    simp only [PV, ContinuousLinearMap.id_apply] at h; rw [h]) hgm ?_
  · intro h; have := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h; simp at this
  · filter_upwards [e1, e2] with ω h1 h2
    simp only [g]; rw [← h1, ← h2]; simp only [G1, G2]; exact (Complex.re_add_im _).symm

/-- In the rank-zero case the digit is a Borel function of the observation. -/
theorem digit_of_x {F : Type*} [MeasurableSpace F] {Φ : Om → F} {ξ : F → ℝ} (hξ : Measurable ξ)
    (h : ∀ᵐ ω ∂mS, ω.2.1 = ξ (Φ ω)) :
    ∃ α : F → ℕ, Measurable α ∧ ∀ᵐ ω ∂mS, aOf ω = α (Φ ω) :=
  ⟨fun q => gdig (ξ q), measurable_gdig.comp hξ, by
    filter_upwards [h] with ω hω; simp only [aOf]; rw [hω]⟩

end RiemannCurve
