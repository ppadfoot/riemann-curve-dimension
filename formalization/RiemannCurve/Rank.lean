import RiemannCurve.Observe
import RiemannCurve.Birkhoff

/-! # The rank dichotomy (Proposition 3.4)

`sigV P = σ(s, V)`; the finer σ-algebra `sig2 P = σ(s, V, a) ∨ S⁻¹σ(s, V)` agrees with
`S⁻¹σ(s,V)` modulo null sets.  For a real observation (`d = 1`) the conditional variance of
the parameter derivative is either a.e. zero or a.e. positive. -/
noncomputable section
namespace RiemannCurve
open Set MeasureTheory Filter Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem stepInv_step (a : ℕ) (k : St) : stepInv a (step a k) = k :=
  (stepEquiv a).symm_apply_apply k

/-- The finer σ-algebra `σ(s, V, a) ∨ S⁻¹σ(s,V)`. -/
def sig2 (P : ℂ →L[ℝ] E) : MeasurableSpace Om :=
  sigV P ⊔ MeasurableSpace.comap aOf inferInstance ⊔ (sigV P).comap Smap

theorem sigV_le_sig2 (P : ℂ →L[ℝ] E) : sigV P ≤ sig2 P := le_sup_left.trans le_sup_left

theorem comap_le_sig2 (P : ℂ →L[ℝ] E) : (sigV P).comap Smap ≤ sig2 P := le_sup_right

theorem sig2_le (P : ℂ →L[ℝ] E) : sig2 P ≤ (inferInstance : MeasurableSpace Om) :=
  sup_le (sup_le (sigV_le P) measurable_aOf.comap_le)
    ((MeasurableSpace.comap_mono (sigV_le P)).trans (measurable_SmapG step).comap_le)

theorem measurable_obsMap_S (P : ℂ →L[ℝ] E) :
    Measurable[(sigV P).comap Smap] fun ω => obsMap P (Smap ω) :=
  (comap_measurable (obsMap P)).comp (comap_measurable Smap)

/-- Reconstruction of `(s, V)` from `(s', V')`. -/
def recon (P : ℂ →L[ℝ] E) (a : ℕ) (q : St × ℝ × E) : St × ℝ × E :=
  (stepInv a q.1, 1 / q.2.1 - a,
    P (Fy 0 (stepInv a q.1) (1 / q.2.1 - a) (1 / a)) +
      (((a : ℝ) + (1 / q.2.1 - a)) ^ (-(3 / 2 : ℝ))) • q.2.2)

theorem measurable_recon (P : ℂ →L[ℝ] E) :
    Measurable fun q : St × ℝ × E => recon P ⌊1 / q.2.1⌋₊ q := by
  have h : Measurable fun p : ℕ × (St × ℝ × E) => recon P p.1 p.2 := by
    refine measurable_from_prod_countable_right fun a => ?_
    have hk : Measurable fun q : St × ℝ × E => stepInv a q.1 :=
      (measurable_of_countable (stepInv a)).comp measurable_fst
    have hy : Measurable fun q : St × ℝ × E => 1 / q.2.1 - (a : ℝ) := by fun_prop
    have hF : Measurable fun q : St × ℝ × E => Fy 0 (stepInv a q.1) (1 / q.2.1 - a) (1 / a) :=
      (measurable_Fy3 0).comp (hk.prodMk (hy.prodMk measurable_const))
    have hr : Measurable fun q : St × ℝ × E => ((a : ℝ) + (1 / q.2.1 - a)) ^ (-(3 / 2 : ℝ)) := by
      fun_prop
    have hs : Measurable fun q : St × ℝ × E =>
        (((a : ℝ) + (1 / q.2.1 - a)) ^ (-(3 / 2 : ℝ))) • q.2.2 := hr.smul measurable_snd.snd
    exact hk.prodMk (hy.prodMk ((P.continuous.measurable.comp hF).add hs))
  exact h.comp ((Nat.measurable_floor.comp (by fun_prop)).prodMk measurable_id)

theorem obsMap_recon (P : ℂ →L[ℝ] E) :
    obsMap P =ᵐ[mS] fun ω => recon P ⌊1 / (obsMap P (Smap ω)).2.1⌋₊ (obsMap P (Smap ω)) := by
  filter_upwards [ae_U01, obsV_rel P] with ω ⟨hx, hy⟩ hV
  have ha := gdig_pos' hx
  have hfl : ⌊1 / (obsMap P (Smap ω)).2.1⌋₊ = aOf ω := floor_inv_yb (a := gdig ω.2.1) hy
  rw [hfl]
  simp only [obsMap, recon, Smap, SmapG, aOf, stepInv_step, one_div_one_div, add_sub_cancel_left]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only
  rw [hV]; rfl

theorem aOf_recon (P : ℂ →L[ℝ] E) :
    aOf =ᵐ[mS] fun ω => ⌊1 / (obsMap P (Smap ω)).2.1⌋₊ := by
  filter_upwards [ae_U01] with ω ⟨hx, hy⟩
  exact (floor_inv_yb (a := gdig ω.2.1) hy).symm

theorem sig2_le_ae (P : ℂ →L[ℝ] E) : sig2 P ≤ aeSigma ((sigV P).comap Smap) mS := by
  have hS := measurable_obsMap_S P
  refine sup_le (sup_le ?_ ?_) (le_aeSigma _ _)
  · exact comap_le_aeSigma ((measurable_recon P).comp hS) (obsMap_recon P)
  · have hfl : Measurable fun q : St × ℝ × E => ⌊1 / q.2.1⌋₊ := Nat.measurable_floor.comp (by fun_prop)
    exact comap_le_aeSigma (Ψ := fun ω => ⌊1 / (obsMap P (Smap ω)).2.1⌋₊) (hfl.comp hS)
      (aOf_recon P)

/-! ### Measurability with respect to the σ-algebras -/

theorem meas_k (P : ℂ →L[ℝ] E) : Measurable[sigV P] fun ω : Om => ω.1 :=
  fun _ hs => ⟨Prod.fst ⁻¹' _, measurable_fst hs, rfl⟩

theorem meas_y (P : ℂ →L[ℝ] E) : Measurable[sigV P] fun ω : Om => ω.2.2 :=
  fun _ hs => ⟨(fun q : St × ℝ × E => q.2.1) ⁻¹' _, measurable_snd.fst hs, rfl⟩

theorem meas_V (P : ℂ →L[ℝ] E) : Measurable[sigV P] (obsV P) :=
  fun _ hs => ⟨(fun q : St × ℝ × E => q.2.2) ⁻¹' _, measurable_snd.snd hs, rfl⟩

theorem meas2_k (P : ℂ →L[ℝ] E) : Measurable[sig2 P] fun ω : Om => ω.1 :=
  (meas_k P).mono (sigV_le_sig2 P) le_rfl

theorem meas2_y (P : ℂ →L[ℝ] E) : Measurable[sig2 P] fun ω : Om => ω.2.2 :=
  (meas_y P).mono (sigV_le_sig2 P) le_rfl

theorem meas2_a (P : ℂ →L[ℝ] E) : Measurable[sig2 P] aOf :=
  (comap_measurable aOf).mono (le_sup_right.trans le_sup_left) le_rfl

theorem meas2_VS (P : ℂ →L[ℝ] E) : Measurable[sig2 P] fun ω => obsV P (Smap ω) :=
  (measurable_snd.comp (measurable_snd.comp (measurable_obsMap_S P))).mono (comap_le_sig2 P) le_rfl

theorem meas2_ky_a (P : ℂ →L[ℝ] E) : Measurable[sig2 P] fun ω : Om => (aOf ω, ω.2.2) :=
  (meas2_a P).prodMk (meas2_y P)

theorem meas2_aTerm (P : ℂ →L[ℝ] E) : Measurable[sig2 P] (aTerm P) := by
  have h : Measurable fun q : St × ℝ × ℕ => P (Fy 1 q.1 q.2.1 (1 / (q.2.2 : ℝ))) := by
    have : Measurable fun q : St × ℝ × ℕ => (q.1, q.2.1, 1 / (q.2.2 : ℝ)) := by
      refine measurable_fst.prodMk (measurable_snd.fst.prodMk ?_)
      exact (measurable_of_countable (fun n : ℕ => 1 / (n : ℝ))).comp measurable_snd.snd
    exact P.continuous.measurable.comp ((measurable_Fy3 1).comp this)
  exact h.comp ((meas2_k P).prodMk ((meas2_y P).prodMk (meas2_a P)))

theorem meas2_coef {f : ℕ → ℝ → ℝ} (hf : ∀ a, Measurable (f a)) (P : ℂ →L[ℝ] E) :
    Measurable[sig2 P] fun ω : Om => f (aOf ω) ω.2.2 := by
  have : Measurable fun p : ℕ × ℝ => f p.1 p.2 := measurable_from_prod_countable_right hf
  exact this.comp (meas2_ky_a P)

theorem measurable_c1 (a : ℕ) : Measurable (c1 a) := by unfold c1; fun_prop
theorem measurable_lam (a : ℕ) : Measurable (lam a) := by unfold lam; fun_prop

/-- On the support, the coefficients are bounded by `1`. -/
theorem coef_bound {a : ℕ} (ha : 1 ≤ a) {y : ℝ} (hy : y ∈ U01) :
    |c1 a y| ≤ 2 ∧ |lam a y| ≤ 1 := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h1 : 1 ≤ (a : ℝ) + y := by linarith [hy.1]
  have hp : ∀ p : ℝ, p ≤ 0 → ((a : ℝ) + y) ^ p ≤ 1 := fun p hp =>
    Real.rpow_le_one_of_one_le_of_nonpos h1 hp
  have hpos : ∀ p : ℝ, 0 < ((a : ℝ) + y) ^ p := fun p => Real.rpow_pos_of_pos (by linarith) p
  constructor
  · unfold c1
    rw [abs_mul, abs_of_pos (hpos _)]
    have := hp (-(3 / 2 : ℝ) - 1) (by norm_num)
    rw [show |(-(3 / 2) : ℝ)| = 3 / 2 by norm_num]
    nlinarith [hpos (-(3 / 2 : ℝ) - 1)]
  · unfold lam
    rw [abs_neg, abs_mul, abs_of_pos (hpos _), abs_of_pos (by positivity)]
    have h2 : (((a : ℝ) + y) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    calc ((a : ℝ) + y) ^ (-(3 / 2 : ℝ)) * (((a : ℝ) + y) ^ 2)⁻¹ ≤ 1 * 1 :=
          mul_le_mul (hp _ (by norm_num)) h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1

/-- Invariant sets of the natural extension are null or conull. -/
theorem ae_set_dichotomy {Z : Set Om} (hZ : MeasurableSet Z)
    (h : ∀ᵐ ω ∂mS, ω ∈ Z → Smap ω ∈ Z) : (∀ᵐ ω ∂mS, ω ∈ Z) ∨ (∀ᵐ ω ∂mS, ω ∉ Z) := by
  set B : Om → ℝ := Z.indicator fun _ => 1
  have hBm : Measurable B := measurable_const.indicator hZ
  have hBb : ∀ ω, |B ω| ≤ 1 := fun ω => by
    by_cases hω : ω ∈ Z <;> simp [B, hω]
  have hle : B ≤ᵐ[mS] B ∘ Smap := by
    filter_upwards [h] with ω hω
    by_cases h1 : ω ∈ Z
    · simp [B, h1, hω h1]
    · simp only [B, Function.comp_apply, indicator_of_notMem h1]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hint : Integrable B mS := (AB.of_bound hBm hBb).integrable
  have hint' : Integrable (B ∘ Smap) mS :=
    (AB.of_bound (hBm.comp (measurable_SmapG step)) fun ω => hBb _).integrable
  have heq : B =ᵐ[mS] B ∘ Smap := (integral_eq_iff_of_ae_le hint hint' hle).1
    (integral_comp_mp measurePreserving_Smap hBm).symm
  obtain ⟨c, hc⟩ := inv_const hBm hBb heq.symm
  by_cases hc0 : c = 0
  · right
    filter_upwards [hc] with ω hω hZω
    simp [B, hZω, hc0] at hω
  · left
    filter_upwards [hc] with ω hω
    by_contra hZω
    simp only [B, indicator_of_notMem hZω] at hω
    exact hc0 hω.symm

/-! ### The case `d = 1` -/

section One
variable (ℓ : ℂ →L[ℝ] ℝ)

theorem AB_obsG (P : ℂ →L[ℝ] ℝ) : AB mS (obsG P) := by
  obtain ⟨B, hB⟩ := obsG_bound P
  exact AB.of_bound (measurable_obsG P) fun ω => by simpa [Real.norm_eq_abs] using hB ω

theorem AB_obsV (P : ℂ →L[ℝ] ℝ) : AB mS (obsV P) := by
  obtain ⟨B, hB⟩ := obsV_bound P
  exact AB.of_bound (measurable_obsV P) fun ω => by simpa [Real.norm_eq_abs] using hB ω

theorem AB_aTerm (P : ℂ →L[ℝ] ℝ) : AB mS (aTerm P) := by
  obtain ⟨B, hB⟩ := Fy_bound 1
  refine AB.of_bound ((meas2_aTerm P).mono (sig2_le P) le_rfl) (C := ‖P‖ * B) fun ω => ?_
  rw [← Real.norm_eq_abs]; exact (P.le_opNorm _).trans (by gcongr; exact hB _ _ _)

theorem AB_coef {f : ℕ → ℝ → ℝ} (hf : ∀ a, Measurable (f a)) {C : ℝ}
    (hC : ∀ a, 1 ≤ a → ∀ y ∈ U01, |f a y| ≤ C) : AB mS fun ω : Om => f (aOf ω) ω.2.2 := by
  have hm : Measurable fun p : ℕ × ℝ => f p.1 p.2 := measurable_from_prod_countable_right hf
  refine ⟨(hm.comp (measurable_aOf.prodMk measurable_snd.snd)).aestronglyMeasurable, C, ?_⟩
  filter_upwards [ae_U01] with ω ⟨hx, hy⟩ using hC _ (gdig_pos' hx) _ hy

/-- **Rank dichotomy for a real observation.** -/
theorem rank_dichotomy_one :
    (∀ᵐ ω ∂mS, cvar mS (sigV ℓ) (obsG ℓ) ω = 0) ∨
      (∀ᵐ ω ∂mS, 0 < cvar mS (sigV ℓ) (obsG ℓ) ω) := by
  have hS : MeasurePreserving Smap mS mS := measurePreserving_Smap
  set A : Om → ℝ := fun ω => aTerm ℓ ω + c1 (aOf ω) ω.2.2 * obsV ℓ (Smap ω)
  set l : Om → ℝ := fun ω => lam (aOf ω) ω.2.2
  have hAm : StronglyMeasurable[sig2 ℓ] A :=
    ((meas2_aTerm ℓ).add ((meas2_coef measurable_c1 ℓ).mul (meas2_VS ℓ))).stronglyMeasurable
  have hVS : AB mS fun ω => obsV ℓ (Smap ω) := by
    obtain ⟨B, hB⟩ := obsV_bound ℓ
    exact AB.of_bound ((measurable_obsV ℓ).comp (measurable_SmapG step))
      fun ω => by simpa [Real.norm_eq_abs] using hB (Smap ω)
  have hAb : AB mS A := (AB_aTerm ℓ).add
    ((AB_coef measurable_c1 fun a ha y hy => (coef_bound ha hy).1).mul hVS)
  have hlm : StronglyMeasurable[sig2 ℓ] l := (meas2_coef measurable_lam ℓ).stronglyMeasurable
  have hlb : AB mS l := AB_coef measurable_lam fun a ha y hy => (coef_bound ha hy).2
  have hl0 : ∀ᵐ ω ∂mS, l ω ≠ 0 := by
    filter_upwards [ae_U01] with ω ⟨hx, hy⟩
    have h1 : (1 : ℝ) ≤ gdig ω.2.1 := by exact_mod_cast gdig_pos' hx
    exact lam_ne_zero (by simp only [aOf]; linarith [hy.1])
  have hY : AB mS (obsG ℓ ∘ Smap) := by
    obtain ⟨B, hB⟩ := obsG_bound ℓ
    exact AB.of_bound ((measurable_obsG ℓ).comp (measurable_SmapG step))
      fun ω => by simpa [Real.norm_eq_abs] using hB (Smap ω)
  have hX : obsG ℓ =ᵐ[mS] A + l * (obsG ℓ ∘ Smap) := by
    filter_upwards [obsG_rel ℓ] with ω hω
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, A, l]
    rw [hω, smul_eq_mul, smul_eq_mul]
  have htr := cvar_zero_transfer (sigV_le_sig2 ℓ) (sig2_le ℓ) hY hAm hAb hlm hlb hl0 hX
  have h1 := cvar_ae_sigma (μ := mS) (comap_le_sig2 ℓ) (sig2_le ℓ) (sig2_le_ae ℓ) (obsG ℓ ∘ Smap)
  have h2 := cvar_comp_mp hS (sigV_le ℓ) (AB_obsG ℓ)
  have hinv : ∀ᵐ ω ∂mS, cvar mS (sigV ℓ) (obsG ℓ) ω = 0 →
      cvar mS (sigV ℓ) (obsG ℓ) (Smap ω) = 0 := by
    filter_upwards [htr, h1, h2] with ω ha hb hc hz
    have := ha hz
    rw [hb, hc] at this; exact this
  have hZ : MeasurableSet {ω | cvar mS (sigV ℓ) (obsG ℓ) ω = 0} :=
    ((stronglyMeasurable_cvar (μ := mS) (m := sigV ℓ) (obsG ℓ)).mono (sigV_le ℓ)).measurable
      (measurableSet_singleton 0)
  rcases ae_set_dichotomy hZ hinv with h | h
  · exact Or.inl h
  · right
    filter_upwards [h, cvar_nonneg (μ := mS) (m := sigV ℓ) (obsG ℓ)] with ω hω hω'
    exact lt_of_le_of_ne hω' (Ne.symm hω)

end One
end RiemannCurve
