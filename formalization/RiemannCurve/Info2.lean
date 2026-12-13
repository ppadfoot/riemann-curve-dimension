import RiemannCurve.Info1

/-! # Entropy of the stationary observation: measurability and averaging tools -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem integral_lawXa (y : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (hS01 : S ⊆ Ici 0) (g : ℝ → ℝ) :
    ∫ x, g x ∂(lawXa y S) = ∫ x in S, rho y x * g x := by
  rw [lawXa, integral_withDensity_eq_integral_toReal_smul (measurable_rho y).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun hS fun x hx => ?_
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (rho_pos (hS01 hx)).le]

@[fun_prop] theorem measurable_clamp01 : Measurable clamp01 := continuous_clamp01.measurable

theorem U01_sub_Ici : (U01 : Set ℝ) ⊆ Ici 0 := fun _ hx => hx.1.le

/-- The mixture of the conditional law as an explicit integral. -/
theorem mix_nuS (P : ℂ →L[ℝ] E) (k : St) (y r : ℝ) (z : E) :
    mix (nuS P k y U01) r z = ∫ x in U01, rho y x * gk r (z - Vf P k y x) := by
  unfold mix nuS
  rw [integral_map (measurable_Vf P k y).aemeasurable (by
    have : Continuous fun c : E => gk r (z - c) := by unfold gk; fun_prop
    exact this.aestronglyMeasurable)]
  exact integral_lawXa y measurableSet_U01 U01_sub_Ici _

theorem measurable_gk2 : Measurable fun p : ℝ × E => gk p.1 p.2 := by
  unfold gk gc; fun_prop

theorem measurable_Vf3 (P : ℂ →L[ℝ] E) (k : St) : Measurable fun p : ℝ × ℝ => Vf P k p.1 p.2 :=
  P.continuous.measurable.comp (continuous_Fy 0 k).measurable

/-- Joint measurability of the mixture in `(k, y, r, z)`. -/
theorem measurable_mixS (P : ℂ →L[ℝ] E) :
    Measurable fun p : St × (ℝ × ℝ) × E => mix (nuS P p.1 p.2.1.1 U01) p.2.1.2 p.2.2 := by
  simp only [mix_nuS]
  refine measurable_from_prod_countable_right fun k => ?_
  have h : StronglyMeasurable fun q : ((ℝ × ℝ) × E) × ℝ =>
      rho q.1.1.1 q.2 * gk q.1.1.2 (q.1.2 - Vf P k q.1.1.1 q.2) := by
    refine Measurable.stronglyMeasurable ?_
    refine ((by unfold rho; fun_prop : Measurable fun q : ((ℝ × ℝ) × E) × ℝ => rho q.1.1.1 q.2)).mul ?_
    exact measurable_gk2.comp (measurable_fst.fst.snd.prodMk (measurable_fst.snd.sub
      ((measurable_Vf3 P k).comp (measurable_fst.fst.fst.prodMk measurable_snd))))
  exact (h.integral_prod_right' (ν := volume.restrict U01)).measurable

/-- The entropy of the conditional law, measurable in `(k, y, r)`. -/
def Hs (P : ℂ →L[ℝ] E) (k : St) (y r : ℝ) : ℝ := ent (nuS P k y U01) r

theorem measurable_Hs (P : ℂ →L[ℝ] E) :
    Measurable fun p : St × ℝ × ℝ => Hs P p.1 p.2.1 p.2.2 := by
  set mf : St × (ℝ × ℝ) × E → ℝ := fun p => mix (nuS P p.1 p.2.1.1 U01) p.2.1.2 p.2.2
  have hm : Measurable mf := measurable_mixS P
  have hc : Measurable fun q : (St × ℝ × ℝ) × E => (q.1.1, (q.1.2.1, q.1.2.2), q.2) := by fun_prop
  have h1 : Measurable fun q : (St × ℝ × ℝ) × E => mf (q.1.1, (q.1.2.1, q.1.2.2), q.2) := hm.comp hc
  have h : StronglyMeasurable fun q : (St × ℝ × ℝ) × E =>
      mf (q.1.1, (q.1.2.1, q.1.2.2), q.2) * log (mf (q.1.1, (q.1.2.1, q.1.2.2), q.2)) :=
    (h1.mul h1.log).stronglyMeasurable
  have h2 := (h.integral_prod_right' (ν := volume)).measurable.neg
  exact h2

/-- Uniform entropy bounds for the conditional laws. -/
theorem abs_Hs_le (P : ℂ →L[ℝ] E) (k : St) (y : ℝ) {r : ℝ} (hr : 0 < r) :
    |Hs P k y r| ≤ |log (gc E r)| + 3 * Rb P ^ 2 / r ^ 2 + 2 * finrank ℝ E := by
  obtain ⟨h1, h2⟩ := ent_bounds (adm_nuS P k y) hr
  unfold Hs
  rw [abs_le]
  constructor
  · have := le_abs_self (log (gc E r)); have : 0 ≤ 3 * Rb P ^ 2 / r ^ 2 := by positivity
    have : (0 : ℝ) ≤ 2 * finrank ℝ E := by positivity
    linarith
  · have := le_abs_self (-log (gc E r)); rw [abs_neg] at this; linarith

/-! ### Disintegration of the stationary measure along `y` -/

theorem integral_nu_eq {g : ℝ × ℝ → ℝ} (hg : Integrable g nu) :
    ∫ q, g q ∂nu = ∫ y in U01, ∫ x in U01, dens x y * g (x, y) := by
  have hd : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (dens q.1 q.2) := measurable_dens
  have hlt : ∀ᵐ q ∂(volume.restrict (U01 ×ˢ U01)), ENNReal.ofReal (dens q.1 q.2) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi := (integrable_withDensity_iff_integrable_smul' hd hlt).1 hg
  rw [nu, integral_withDensity_eq_integral_toReal_smul hd hlt]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi ⊢
  rw [integral_prod_symm _ hi]
  refine setIntegral_congr_fun measurableSet_U01 fun y hy => ?_
  refine setIntegral_congr_fun measurableSet_U01 fun x hx => ?_
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (dens_pos hx.1.le hy.1.le).le]

theorem integral_dens_x {y : ℝ} (hy : y ∈ U01) :
    ∫ x in U01, dens x y = 1 / (Real.log 2 * (1 + y)) := by
  have := integral_dens_y hy.1.le
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at this
  rw [show (U01 : Set ℝ) = Ioo 0 1 from rfl]
  simp only [dens_symm _ y]; exact this

theorem dens_eq_rho {x y : ℝ} (hy : y ∈ U01) :
    dens x y = 1 / (Real.log 2 * (1 + y)) * rho y x := by
  unfold dens rho
  rw [clamp01_of_mem ⟨hy.1.le, hy.2.le⟩]
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have : 0 < 1 + y := by linarith [hy.1]
  field_simp

/-- **Disintegration along `y`.** -/
theorem integral_nu_disint {f : ℝ × ℝ → ℝ} (hf : Integrable f nu) {G : ℝ → ℝ}
    (hG : ∀ y ∈ U01, G y = ∫ x in U01, rho y x * f (x, y)) (hGi : Integrable (fun q => G q.2) nu) :
    ∫ q, f q ∂nu = ∫ q, G q.2 ∂nu := by
  rw [integral_nu_eq hf, integral_nu_eq hGi]
  refine setIntegral_congr_fun measurableSet_U01 fun y hy => ?_
  simp only
  rw [integral_mul_const, integral_dens_x hy, hG y hy, ← integral_const_mul]
  congr 1; funext x; rw [dens_eq_rho hy]; ring

theorem integral_unifSt (g : St → ℝ) : ∫ k, g k ∂unifSt = (Fintype.card St : ℝ)⁻¹ * ∑ k, g k := by
  rw [integral_fintype (.of_finite)]
  simp only [unifSt, measureReal_def, Measure.smul_apply, Measure.count_singleton, smul_eq_mul,
    mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [Finset.mul_sum]

/-- Disintegration of `m` along `(k, y)`. -/
theorem integral_mS_disint {F : Om → ℝ} (hF : Integrable F mS) {G : St → ℝ → ℝ}
    (hG : ∀ k, ∀ y ∈ U01, G k y = ∫ x in U01, rho y x * F (k, (x, y)))
    (hGi : Integrable (fun ω : Om => G ω.1 ω.2.2) mS) :
    ∫ ω, F ω ∂mS = ∫ ω, G ω.1 ω.2.2 ∂mS := by
  have hc : ∀ k : St, unifSt {k} ≠ 0 := fun k => by simp [unifSt]
  have hFk : ∀ k, Integrable (fun q => F (k, q)) nu := fun k => by
    have := (integrable_prod_iff (by exact hF.aestronglyMeasurable)).1 hF
    have h1 := this.1
    rw [ae_iff] at h1
    by_contra hk
    exact hc k (measure_mono_null (fun k' hk' => by
      simp only [mem_singleton_iff] at hk'; subst hk'; exact hk) h1)
  have hGk : ∀ k, Integrable (fun q => G k q.2) nu := fun k => by
    have := (integrable_prod_iff (by exact hGi.aestronglyMeasurable)).1 hGi
    have h1 := this.1
    rw [ae_iff] at h1
    by_contra hk
    exact hc k (measure_mono_null (fun k' hk' => by
      simp only [mem_singleton_iff] at hk'; subst hk'; exact hk) h1)
  unfold mS
  rw [integral_prod _ hF, integral_prod _ hGi]
  congr 1; funext k
  exact integral_nu_disint (hFk k) (hG k) (hGk k)

/-! ### Averages of functions of the noisy observation -/

/-- Fubini for mixtures: `E_ν[∫ gk(ζ) F(V+ζ) dζ] = ∫ mix·F`. -/
theorem integral_gk_comp_mix (ν : Measure E) [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r) {F : E → ℝ}
    (hFm : Measurable F) (hFi : Integrable fun z => mix ν r z * F z) :
    ∫ v, (∫ ζ, gk r ζ * F (v + ζ)) ∂ν = ∫ z, mix ν r z * F z := by
  set H : E × E → ℝ := fun p => gk r (p.2 - p.1) * F p.2
  have hHm : AEStronglyMeasurable H (ν.prod volume) :=
    ((measurable_gk2.comp (measurable_const.prodMk (measurable_snd.sub measurable_fst))).mul
      (hFm.comp measurable_snd)).aestronglyMeasurable
  have hHi : Integrable H (ν.prod volume) := by
    rw [integrable_prod_iff' hHm]
    refine ⟨Eventually.of_forall fun z => ?_, ?_⟩
    · exact (integrable_gk_shift ν hr z).mul_const (F z)
    · have : (fun z => ∫ v, ‖H (v, z)‖ ∂ν) = fun z => ‖mix ν r z * F z‖ := by
        funext z
        simp only [H, norm_mul, Real.norm_eq_abs, abs_of_pos (gk_pos hr.ne' _)]
        rw [integral_mul_const, abs_of_nonneg (mix_nonneg ν hr z)]; rfl
      rw [this]; exact hFi.norm
  have e1 : ∀ v, ∫ ζ, gk r ζ * F (v + ζ) = ∫ z, H (v, z) := fun v => by
    rw [← integral_add_left_eq_self (fun z => H (v, z)) v]
    simp only [H, add_sub_cancel_left]
  simp only [e1]
  rw [integral_integral_swap hHi]
  congr 1; funext z
  simp only [H]; rw [integral_mul_const]; rfl

/-- The averaged log-density of the noisy observation. -/
def Phi (P : ℂ →L[ℝ] E) (ρ : ℝ) (ω : Om) : ℝ :=
  ∫ ζ, gk ρ ζ * log (mix (nuS P ω.1 ω.2.2 U01) ρ (obsV P ω + ζ))

theorem measurable_logmixS (P : ℂ →L[ℝ] E) :
    Measurable fun p : St × (ℝ × ℝ) × E => log (mix (nuS P p.1 p.2.1.1 U01) p.2.1.2 p.2.2) :=
  (measurable_mixS P).log

/-- `∫ ρ_y(x) Φ(s,x) dx = -H(Q|s)`. -/
theorem integral_rho_Phi (P : ℂ →L[ℝ] E) (k : St) (y : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x in U01, rho y x * (∫ ζ, gk ρ ζ * log (mix (nuS P k y U01) ρ (Vf P k y x + ζ))) =
      -Hs P k y ρ := by
  have hν := adm_nuS P k y
  have hF : Measurable fun z : E => log (mix (nuS P k y U01) ρ z) :=
    (continuous_logmix (nuS P k y U01) hρ).measurable
  have hΨ : Measurable fun v : E => ∫ ζ, gk ρ ζ * log (mix (nuS P k y U01) ρ (v + ζ)) := by
    have : StronglyMeasurable fun q : E × E => gk ρ q.2 * log (mix (nuS P k y U01) ρ (q.1 + q.2)) :=
      ((measurable_gk2.comp (measurable_const.prodMk measurable_snd)).mul
        (hF.comp (measurable_fst.add measurable_snd))).stronglyMeasurable
    exact (this.integral_prod_right' (ν := volume)).measurable
  rw [← integral_lawXa y measurableSet_U01 U01_sub_Ici
    (fun x => ∫ ζ, gk ρ ζ * log (mix (nuS P k y U01) ρ (Vf P k y x + ζ)))]
  have e : ∫ v, (∫ ζ, gk ρ ζ * log (mix (nuS P k y U01) ρ (v + ζ))) ∂(nuS P k y U01) =
      ∫ x, (∫ ζ, gk ρ ζ * log (mix (nuS P k y U01) ρ (Vf P k y x + ζ))) ∂(lawXa y U01) :=
    integral_map (measurable_Vf P k y).aemeasurable hΨ.aestronglyMeasurable
  rw [← e, integral_gk_comp_mix _ hρ hF (integrable_mix_log hν hρ), Hs, ent, neg_neg]

end RiemannCurve
