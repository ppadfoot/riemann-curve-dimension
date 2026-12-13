import RiemannCurve.Info4

/-! # The Gibbs inequality for the digit posterior

The posterior probability of the digit given `s` and the noisy observation `Q_r = V + rZ` is
`piR P r n k y z`.  The coding cost is the expected value of `-log piR`.  The Gibbs inequality
compares it with the cost of any other measurable sub-probability vector `ψ`. -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The posterior probability of the digit `n + 1` at the state `(k, y)` given `Q_r = z`. -/
def piR (P : ℂ →L[ℝ] E) (r : ℝ) (n : ℕ) (k : St) (y : ℝ) (z : E) : ℝ :=
  mix (nuS P k y (Ia n)) r z / mix (nuS P k y U01) r z

theorem mix_nuS_set (P : ℂ →L[ℝ] E) (k : St) (y r : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (hS0 : S ⊆ Ici 0) (z : E) :
    mix (nuS P k y S) r z = ∫ x in S, rho y x * gk r (z - Vf P k y x) := by
  unfold mix nuS
  rw [integral_map (measurable_Vf P k y).aemeasurable (by
    have : Continuous fun c : E => gk r (z - c) := by unfold gk; fun_prop
    exact this.aestronglyMeasurable)]
  exact integral_lawXa y hS hS0 _

theorem Ia_sub_Ici (n : ℕ) : Ia n ⊆ Ici 0 := fun x hx =>
  le_of_lt (lt_trans (by positivity) hx.1)

/-- Joint measurability of the digit pieces of the mixture. -/
theorem measurable_mixIa (P : ℂ →L[ℝ] E) (n : ℕ) {r : ℝ} :
    Measurable fun p : St × ℝ × E => mix (nuS P p.1 p.2.1 (Ia n)) r p.2.2 := by
  simp only [mix_nuS_set P _ _ r (measurableSet_Ia n) (Ia_sub_Ici n)]
  refine measurable_from_prod_countable_right fun k => ?_
  have h : StronglyMeasurable fun q : (ℝ × E) × ℝ =>
      rho q.1.1 q.2 * gk r (q.1.2 - Vf P k q.1.1 q.2) := by
    refine Measurable.stronglyMeasurable ?_
    refine ((by unfold rho; fun_prop : Measurable fun q : (ℝ × E) × ℝ => rho q.1.1 q.2)).mul ?_
    exact measurable_gk2.comp (measurable_const.prodMk (measurable_fst.snd.sub
      ((measurable_Vf3 P k).comp (measurable_fst.fst.prodMk measurable_snd))))
  exact (h.integral_prod_right' (ν := volume.restrict (Ia n))).measurable

theorem measurable_mixU (P : ℂ →L[ℝ] E) {r : ℝ} :
    Measurable fun p : St × ℝ × E => mix (nuS P p.1 p.2.1 U01) r p.2.2 :=
  (measurable_mixS P).comp (measurable_fst.prodMk ((measurable_snd.fst.prodMk measurable_const).prodMk
    measurable_snd.snd))

theorem measurable_piR (P : ℂ →L[ℝ] E) (r : ℝ) (n : ℕ) :
    Measurable fun p : St × ℝ × E => piR P r n p.1 p.2.1 p.2.2 :=
  (measurable_mixIa P n).div (measurable_mixU P)

theorem mixIa_pos (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (k : St) {y : ℝ} (hy : y ∈ U01) (n : ℕ)
    (z : E) : 0 < mix (nuS P k y (Ia n)) r z := by
  have : IsFiniteMeasure (nuS P k y (Ia n)) := isFiniteMeasure_of_le _ (nuS_Ia_le P _ _ _)
  have : NeZero (nuS P k y (Ia n)) := ⟨nuS_Ia_ne P _ hy _⟩
  exact mix_pos _ hr z

theorem piR_pos (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (n : ℕ) (k : St) {y : ℝ} (hy : y ∈ U01)
    (z : E) : 0 < piR P r n k y z :=
  div_pos (mixIa_pos P hr k hy n z) (mix_pos _ hr z)

theorem piR_le_one (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (n : ℕ) (k : St) (y : ℝ) (z : E) :
    piR P r n k y z ≤ 1 :=
  div_le_one_of_le₀ (integral_mono_measure (nuS_Ia_le P _ _ _)
    (ae_of_all _ fun c => (gk_pos hr.ne' _).le) (integrable_gk_shift _ hr z)) (mix_nonneg _ hr z)

theorem measurable_piR_z (P : ℂ →L[ℝ] E) (r : ℝ) (n : ℕ) (k : St) (y : ℝ) :
    Measurable fun z => piR P r n k y z := by
  have hc : Measurable fun z : E => ((k, (y, z)) : St × ℝ × E) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have h1 := (measurable_mixIa (E := E) P n (r := r)).comp hc
  have h2 := (measurable_mixU (E := E) P (r := r)).comp hc
  unfold piR
  exact h1.div h2

/-- Fubini for a Gaussian average against a finite measure, in `ℝ≥0∞`. -/
theorem lintegral_comp_mix (ν : Measure E) [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r)
    {Ψ : E → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ v, (∫⁻ ζ, ENNReal.ofReal (gk r ζ) * Ψ (v + ζ)) ∂ν = ∫⁻ z, ENNReal.ofReal (mix ν r z) * Ψ z := by
  have hgk : Continuous fun ζ : E => gk r ζ := by unfold gk; fun_prop
  have e1 : ∀ v : E, ∫⁻ ζ, ENNReal.ofReal (gk r ζ) * Ψ (v + ζ) =
      ∫⁻ z, ENNReal.ofReal (gk r (z - v)) * Ψ z := fun v => by
    rw [← lintegral_sub_right_eq_self (fun ζ => ENNReal.ofReal (gk r ζ) * Ψ (v + ζ)) v]
    simp only [add_sub_cancel]
  refine (lintegral_congr fun v => e1 v).trans ?_
  have hm : Measurable (Function.uncurry fun (v z : E) => ENNReal.ofReal (gk r (z - v)) * Ψ z) :=
    (ENNReal.measurable_ofReal.comp (hgk.measurable.comp (measurable_snd.sub measurable_fst))).mul
      (hΨ.comp measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun z => ?_
  have hmz : Measurable fun x : E => ENNReal.ofReal (gk r (z - x)) :=
    ENNReal.measurable_ofReal.comp (hgk.measurable.comp (measurable_const.sub measurable_id))
  rw [lintegral_mul_const _ hmz]
  congr 1
  rw [mix, ofReal_integral_eq_lintegral_ofReal (integrable_gk_shift ν hr z)
    (ae_of_all _ fun c => (gk_pos hr.ne' _).le)]

/-- **Conditional Gibbs bound**: at a fixed state the expected likelihood ratio of any
sub-probability vector against the posterior is at most one. -/
theorem cond_gibbs (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (k : St) {y : ℝ} (hy : y ∈ U01)
    (ψ : ℕ → E → ℝ≥0∞) (hψm : ∀ n, Measurable (ψ n)) (hψs : ∀ z, ∑' n, ψ n z ≤ 1) :
    ∫⁻ x in U01, ENNReal.ofReal (rho y x) * ∫⁻ ζ, ENNReal.ofReal (gk r ζ) *
      (ψ (gdig x - 1) (Vf P k y x + ζ) / ENNReal.ofReal (piR P r (gdig x - 1) k y (Vf P k y x + ζ)))
      ≤ 1 := by
  set ν := nuS P k y U01
  set Ψ : ℕ → E → ℝ≥0∞ := fun n z => ψ n z / ENNReal.ofReal (piR P r n k y z)
  have hpiRm : ∀ n, Measurable fun z => piR P r n k y z := fun n => measurable_piR_z P r n k y
  have hΨm : ∀ n, Measurable (Ψ n) := fun n =>
    (hψm n).div (ENNReal.measurable_ofReal.comp (hpiRm n))
  rw [lintegral_U01_split]
  have hstep : ∀ n, ∫⁻ x in Ia n, ENNReal.ofReal (rho y x) * ∫⁻ ζ, ENNReal.ofReal (gk r ζ) *
      (ψ (gdig x - 1) (Vf P k y x + ζ) / ENNReal.ofReal (piR P r (gdig x - 1) k y (Vf P k y x + ζ)))
      ≤ ∫⁻ z, ψ n z * ENNReal.ofReal (mix ν r z) := by
    intro n
    have : IsFiniteMeasure (nuS P k y (Ia n)) := isFiniteMeasure_of_le _ (nuS_Ia_le P _ _ _)
    have e0 : ∫⁻ x in Ia n, ENNReal.ofReal (rho y x) * ∫⁻ ζ, ENNReal.ofReal (gk r ζ) *
        (ψ (gdig x - 1) (Vf P k y x + ζ) / ENNReal.ofReal (piR P r (gdig x - 1) k y (Vf P k y x + ζ)))
        = ∫⁻ x in Ia n, ENNReal.ofReal (rho y x) * ∫⁻ ζ, ENNReal.ofReal (gk r ζ) *
          Ψ n (Vf P k y x + ζ) := by
      refine setLIntegral_congr_fun (measurableSet_Ia n) fun x hx => ?_
      rw [gdig_of_mem_Ia hx, Nat.add_sub_cancel]
    have hinner : Measurable fun v : E => ∫⁻ ζ, ENNReal.ofReal (gk r ζ) * Ψ n (v + ζ) := by
      have hgk : Continuous fun ζ : E => gk r ζ := by unfold gk; fun_prop
      exact Measurable.lintegral_prod_right' ((ENNReal.measurable_ofReal.comp
        (hgk.measurable.comp measurable_snd)).mul ((hΨm n).comp (measurable_fst.add measurable_snd)))
    have e1 : ∫⁻ x in Ia n, ENNReal.ofReal (rho y x) * ∫⁻ ζ, ENNReal.ofReal (gk r ζ) *
        Ψ n (Vf P k y x + ζ) = ∫⁻ v, (∫⁻ ζ, ENNReal.ofReal (gk r ζ) * Ψ n (v + ζ)) ∂(nuS P k y (Ia n)) := by
      have hcomp : Measurable fun a => ∫⁻ ζ, ENNReal.ofReal (gk r ζ) * Ψ n (Vf P k y a + ζ) :=
        hinner.comp (measurable_Vf P k y)
      rw [nuS, lintegral_map hinner (measurable_Vf P k y), lawXa,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_rho y).ennreal_ofReal hcomp]
      rfl
    rw [e0, e1, lintegral_comp_mix _ hr (hΨm n)]
    refine lintegral_mono fun z => ?_
    have hpc := mixIa_pos P hr k hy n z
    have hm := mix_pos ν hr z
    have hpi : piR P r n k y z = mix (nuS P k y (Ia n)) r z / mix ν r z := rfl
    simp only [Ψ]
    rw [hpi, ENNReal.ofReal_div_of_pos hm, ENNReal.div_eq_inv_mul, ENNReal.inv_div
      (Or.inl ENNReal.ofReal_ne_top) (Or.inl (ENNReal.ofReal_pos.2 hm).ne')]
    rw [← mul_assoc, ENNReal.mul_div_cancel (ENNReal.ofReal_pos.2 hpc).ne' ENNReal.ofReal_ne_top,
      mul_comm]
  calc ∑' n, ∫⁻ x in Ia n, ENNReal.ofReal (rho y x) * ∫⁻ ζ, ENNReal.ofReal (gk r ζ) *
        (ψ (gdig x - 1) (Vf P k y x + ζ) / ENNReal.ofReal (piR P r (gdig x - 1) k y (Vf P k y x + ζ)))
      ≤ ∑' n, ∫⁻ z, ψ n z * ENNReal.ofReal (mix ν r z) := ENNReal.tsum_le_tsum hstep
    _ = ∫⁻ z, (∑' n, ψ n z) * ENNReal.ofReal (mix ν r z) := by
        simp_rw [← ENNReal.tsum_mul_right]
        exact (lintegral_tsum fun n => ((hψm n).mul
          (ENNReal.measurable_ofReal.comp (continuous_mix ν hr).measurable)).aemeasurable).symm
    _ ≤ ∫⁻ z, ENNReal.ofReal (mix ν r z) := lintegral_mono fun z => by
        calc (∑' n, ψ n z) * ENNReal.ofReal (mix ν r z) ≤ 1 * ENNReal.ofReal (mix ν r z) :=
              mul_le_mul_left (hψs z) _
          _ = ENNReal.ofReal (mix ν r z) := one_mul _
    _ = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_mix (adm_nuS P k y) hr)
          (ae_of_all _ fun z => mix_nonneg ν hr z), integral_mix ν hr, probReal_univ,
          ENNReal.ofReal_one]

theorem lintegral_rho_U01 (y : ℝ) : ∫⁻ x in U01, ENNReal.ofReal (rho y x) = 1 := by
  have h := lawX_univ y
  rwa [lawXa, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

/-- Disintegration bound: a function whose conditional averages are at most one has
`nu`-integral at most one. -/
theorem lintegral_nu_le_one {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g)
    (hc : ∀ y ∈ U01, ∫⁻ x in U01, ENNReal.ofReal (rho y x) * g (x, y) ≤ 1) :
    ∫⁻ q, g q ∂nu ≤ 1 := by
  have hd : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (dens q.1 q.2) := measurable_dens
  rw [lintegral_nu hg]
  have hsw : ∀ h : ℝ × ℝ → ℝ≥0∞, Measurable h → ∫⁻ x in U01, ∫⁻ y in U01, ENNReal.ofReal (dens x y) * h (x, y) =
      ∫⁻ y in U01, ∫⁻ x in U01, ENNReal.ofReal (dens x y) * h (x, y) := fun h hh =>
    lintegral_lintegral_swap ((hd.mul hh).aemeasurable)
  rw [hsw g hg]
  have hle : ∀ y ∈ U01, ∫⁻ x in U01, ENNReal.ofReal (dens x y) * g (x, y) ≤
      ∫⁻ x in U01, ENNReal.ofReal (dens x y) * 1 := by
    intro y hy
    have e : ∀ h : ℝ → ℝ≥0∞, ∫⁻ x in U01, ENNReal.ofReal (dens x y) * h x =
        ENNReal.ofReal (1 / (Real.log 2 * (1 + y))) * ∫⁻ x in U01, ENNReal.ofReal (rho y x) * h x := by
      intro h
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_U01 fun x hx => ?_
      rw [dens_eq_rho hy, ENNReal.ofReal_mul (by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        have : 0 < 1 + y := by linarith [hy.1]
        positivity), mul_assoc]
    rw [e (fun x => g (x, y)), e (fun _ => 1)]
    simp only [mul_one]
    rw [lintegral_rho_U01]
    exact mul_le_mul_right (hc y hy) _
  calc ∫⁻ y in U01, ∫⁻ x in U01, ENNReal.ofReal (dens x y) * g (x, y)
      ≤ ∫⁻ y in U01, ∫⁻ x in U01, ENNReal.ofReal (dens x y) * 1 :=
        setLIntegral_mono' measurableSet_U01 hle
    _ = ∫⁻ q, 1 ∂nu := by rw [lintegral_nu measurable_const, hsw (fun _ => 1) measurable_const]
    _ = 1 := by rw [lintegral_const, one_mul, nu_univ]

/-- Measurability of a function of `ω` that depends on the digit through a countable index. -/
theorem measurable_digit_index {G : ℕ → Om × E → ℝ≥0∞} (hG : ∀ n, Measurable (G n)) :
    Measurable fun q : Om × E => G (aOf q.1 - 1) q := by
  have h : Measurable fun p : ℕ × (Om × E) => G p.1 p.2 :=
    measurable_from_prod_countable_right fun n => hG n
  exact h.comp (((measurable_aOf.comp measurable_fst).sub_const 1).prodMk measurable_id)

theorem measurable_piR_comp (P : ℂ →L[ℝ] E) (r : ℝ) (n : ℕ) {α : Type*} [MeasurableSpace α]
    {f : α → St × ℝ × E} (hf : Measurable f) :
    Measurable fun a => piR P r n (f a).1 (f a).2.1 (f a).2.2 :=
  (measurable_piR P r n).comp hf

theorem measurable_noisy (P : ℂ →L[ℝ] E) :
    Measurable fun q : Om × E => ((q.1.1, q.1.2.2, obsV P q.1 + q.2) : St × ℝ × E) :=
  measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk
    (((measurable_obsV P).comp measurable_fst).add measurable_snd))

/-- The integrand of the Gibbs bound at a fixed digit index. -/
def gibbsG (P : ℂ →L[ℝ] E) (r : ℝ) (ψ : ℕ → St × ℝ × E → ℝ≥0∞) (n : ℕ) (q : Om × E) : ℝ≥0∞ :=
  ENNReal.ofReal (gk r q.2) * (ψ n (q.1.1, q.1.2.2, obsV P q.1 + q.2) /
    ENNReal.ofReal (piR P r n q.1.1 q.1.2.2 (obsV P q.1 + q.2)))

theorem measurable_gibbsG (P : ℂ →L[ℝ] E) (r : ℝ) {ψ : ℕ → St × ℝ × E → ℝ≥0∞}
    (hψm : ∀ n, Measurable (ψ n)) (n : ℕ) : Measurable (gibbsG P r ψ n) := by
  have hgk : Continuous fun ζ : E => gk r ζ := by unfold gk; fun_prop
  have h1 : Measurable fun q : Om × E => ENNReal.ofReal (gk r q.2) :=
    ENNReal.measurable_ofReal.comp (hgk.measurable.comp measurable_snd)
  have h2 := (hψm n).comp (measurable_noisy P)
  have h3 := ENNReal.measurable_ofReal.comp (measurable_piR_comp P r n (measurable_noisy P))
  exact h1.mul (h2.div h3)

/-- **Gibbs bound**, averaged over the stationary law. -/
theorem lintegral_gibbs (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (ψ : ℕ → St × ℝ × E → ℝ≥0∞)
    (hψm : ∀ n, Measurable (ψ n)) (hψs : ∀ p, ∑' n, ψ n p ≤ 1) :
    ∫⁻ ω, (∫⁻ ζ, gibbsG P r ψ (aOf ω - 1) (ω, ζ)) ∂mS ≤ 1 := by
  have hFm : Measurable fun ω : Om => ∫⁻ ζ, gibbsG P r ψ (aOf ω - 1) (ω, ζ) :=
    (measurable_digit_index (measurable_gibbsG P r hψm)).lintegral_prod_right'
  rw [lintegral_mS hFm]
  have hk : ∀ k : St, ∫⁻ q, (∫⁻ ζ, gibbsG P r ψ (aOf (k, q) - 1) ((k, q), ζ)) ∂nu ≤ 1 := by
    intro k
    refine lintegral_nu_le_one (hFm.comp measurable_prodMk_left) fun y hy => ?_
    exact cond_gibbs P hr k hy (fun n z => ψ n (k, y, z))
      (fun n => (hψm n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      (fun z => hψs _)
  calc (Fintype.card St : ℝ≥0∞)⁻¹ * ∑ k, ∫⁻ q, (∫⁻ ζ, gibbsG P r ψ (aOf (k, q) - 1) ((k, q), ζ)) ∂nu
      ≤ (Fintype.card St : ℝ≥0∞)⁻¹ * ∑ _k : St, 1 := by gcongr with k; exact hk k
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact ENNReal.inv_mul_cancel (by simp) (by simp)

theorem integrable_ccost (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) : Integrable (ccost P r) mS := by
  have hae : ccost P r =ᵐ[mS] fun ω => Phi P r ω - (log (pΩ ω) + finrank ℝ E * Lω ω +
      (fun ω' => Phi P (ρS r ω') ω') (Smap ω)) := by
    filter_upwards [ae_U01] with ω ⟨hx, hy⟩
    rw [ccost_eq P hx hy hr]
    simp only [ρS_Smap hx hy]
  have hS : Integrable (fun ω => (fun ω' => Phi P (ρS r ω') ω') (Smap ω)) mS :=
    measurePreserving_Smap.integrable_comp_of_integrable (integrable_Phi_ρS P hr)
  exact ((integrable_Phi_r P hr).sub ((integrable_log_pΩ.add (integrable_Lω.const_mul _)).add hS)).congr
    hae.symm

/-- The integrand of the coding cost is integrable in the noise. -/
theorem integrable_ccost_integrand (P : ℂ →L[ℝ] E) {ω : Om} (hx : ω.2.1 ∈ U01) (hy : ω.2.2 ∈ U01)
    {r : ℝ} (hr : 0 < r) : Integrable fun ζ => gk r ζ * (log (mix (nuS P ω.1 ω.2.2 U01) r (obsV P ω + ζ)) -
      log (mixPc P r ω (obsV P ω + ζ))) := by
  have hsc := sclΩ_pos hx hy
  have hrs : 0 < r / sclΩ ω := div_pos hr hsc
  have hp : 0 < pΩ ω := pdig_pos _ hy.1.le
  set ν' := nuS P (Smap ω).1 (Smap ω).2.2 U01
  have hν' := adm_nuS P (Smap ω).1 (Smap ω).2.2
  have hlogpc : ∀ ζ : E, log (mixPc P r ω (obsV P ω + ζ)) = (log (pΩ ω) + finrank ℝ E * Lω ω) +
      log (mix ν' (r / sclΩ ω) (obsV P (Smap ω) + (sclΩ ω)⁻¹ • ζ)) := fun ζ => by
    have hm := mix_pos ν' hrs (obsV P (Smap ω) + (sclΩ ω)⁻¹ • ζ)
    rw [mixPc_eq P hx hy hr ζ, log_mul hp.ne' (by positivity), log_mul (by positivity) hm.ne',
      log_rpow hsc, sclΩ, log_rpow (by linarith [hy.1]), Lω]
    ring
  have hfull := integrable_gk_logmix (adm_nuS P ω.1 ω.2.2) hr (obsV P ω)
  have hsc_int : Integrable fun ζ : E => gk r ζ *
      log (mix ν' (r / sclΩ ω) (obsV P (Smap ω) + (sclΩ ω)⁻¹ • ζ)) := by
    have h := integrable_gk_logmix hν' hrs (obsV P (Smap ω))
    have h2 := (h.comp_smul (R := (sclΩ ω)⁻¹) (inv_ne_zero hsc.ne')).const_mul
      (sclΩ ω ^ (-(finrank ℝ E : ℝ)))
    refine h2.congr (Eventually.of_forall fun ζ => ?_)
    simp only
    rw [show gk r ζ = gk r (sclΩ ω • (sclΩ ω)⁻¹ • ζ) by rw [smul_inv_smul₀ hsc.ne'],
      gk_smul hr hsc]
    ring
  refine (hfull.sub (integrable_gk_const_add (c := log (pΩ ω) + finrank ℝ E * Lω ω) hr
    hsc_int)).congr (Eventually.of_forall fun ζ => ?_)
  simp only [Pi.sub_apply, hlogpc]; ring

theorem ofReal_ccost (P : ℂ →L[ℝ] E) {ω : Om} (hx : ω.2.1 ∈ U01) (hy : ω.2.2 ∈ U01) {r : ℝ}
    (hr : 0 < r) : ENNReal.ofReal (ccost P r ω) =
      ∫⁻ ζ, ENNReal.ofReal (gk r ζ * -log (piR P r (aOf ω - 1) ω.1 ω.2.2 (obsV P ω + ζ))) := by
  have e : ∀ ζ, gk r ζ * (log (mix (nuS P ω.1 ω.2.2 U01) r (obsV P ω + ζ)) -
      log (mixPc P r ω (obsV P ω + ζ))) =
      gk r ζ * -log (piR P r (aOf ω - 1) ω.1 ω.2.2 (obsV P ω + ζ)) := fun ζ => by
    unfold piR mixPc
    rw [log_div (mixIa_pos P hr ω.1 hy _ _).ne' (mix_pos _ hr _).ne']; ring
  have hi := integrable_ccost_integrand P hx hy hr
  simp only [e] at hi
  unfold ccost
  simp only [e]
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ζ => mul_nonneg
    (gk_pos hr.ne' _).le (neg_nonneg.2 (log_nonpos (piR_pos P hr _ _ hy _).le (piR_le_one P hr _ _ _ _))))]

theorem measurable_gibbsA (P : ℂ →L[ℝ] E) (r : ℝ) {ψ : ℕ → St × ℝ × E → ℝ}
    (hψm : ∀ n, Measurable (ψ n)) :
    Measurable fun ω : Om => ∫⁻ ζ, ENNReal.ofReal (gk r ζ * -log (ψ (aOf ω - 1) (ω.1, ω.2.2, obsV P ω + ζ))) := by
  have hgk : Continuous fun ζ : E => gk r ζ := by unfold gk; fun_prop
  have hH : ∀ n, Measurable fun q : Om × E =>
      ENNReal.ofReal (gk r q.2 * -log (ψ n (q.1.1, q.1.2.2, obsV P q.1 + q.2))) := fun n =>
    ENNReal.measurable_ofReal.comp ((hgk.measurable.comp measurable_snd).mul
      ((Real.measurable_log.comp ((hψm n).comp (measurable_noisy P))).neg))
  exact (measurable_digit_index hH).lintegral_prod_right'

/-- **Gibbs inequality** for the coding cost, in `ℝ≥0∞`. -/
theorem lintegral_ccost_le (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (ψ : ℕ → St × ℝ × E → ℝ)
    (hψm : ∀ n, Measurable (ψ n)) (hψ0 : ∀ n p, 0 < ψ n p)
    (hψs : ∀ p, ∑' n, ENNReal.ofReal (ψ n p) ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (ccost P r ω) ∂mS ≤
      ∫⁻ ω, (∫⁻ ζ, ENNReal.ofReal (gk r ζ * -log (ψ (aOf ω - 1) (ω.1, ω.2.2, obsV P ω + ζ)))) ∂mS := by
  have hgk : Continuous fun ζ : E => gk r ζ := by unfold gk; fun_prop
  set ψ' : ℕ → St × ℝ × E → ℝ≥0∞ := fun n p => ENNReal.ofReal (ψ n p)
  have hψ'm : ∀ n, Measurable (ψ' n) := fun n => ENNReal.measurable_ofReal.comp (hψm n)
  have hψ1 : ∀ n p, ψ n p ≤ 1 := fun n p => by
    have h := (ENNReal.le_tsum n).trans (hψs p)
    exact (ENNReal.ofReal_le_one).1 h
  have hgkint : ∫⁻ ζ : E, ENNReal.ofReal (gk r ζ) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gk hr)
      (Eventually.of_forall fun ζ => (gk_pos hr.ne' _).le), integral_gk hr, ENNReal.ofReal_one]
  have hpt : ∀ᵐ ω ∂mS, ENNReal.ofReal (ccost P r ω) + 1 ≤
      (∫⁻ ζ, ENNReal.ofReal (gk r ζ * -log (ψ (aOf ω - 1) (ω.1, ω.2.2, obsV P ω + ζ)))) +
      ∫⁻ ζ, gibbsG P r ψ' (aOf ω - 1) (ω, ζ) := by
    filter_upwards [ae_U01] with ω ⟨hx, hy⟩
    have m1 : Measurable fun ζ : E => ENNReal.ofReal (gk r ζ) :=
      ENNReal.measurable_ofReal.comp hgk.measurable
    have m2 : Measurable fun ζ : E => gibbsG P r ψ' (aOf ω - 1) (ω, ζ) :=
      (measurable_gibbsG P r hψ'm _).comp measurable_prodMk_left
    rw [ofReal_ccost P hx hy hr, ← hgkint, ← lintegral_add_right _ m1, ← lintegral_add_right _ m2]
    refine lintegral_mono fun ζ => ?_
    set pp := piR P r (aOf ω - 1) ω.1 ω.2.2 (obsV P ω + ζ)
    set q := ψ (aOf ω - 1) (ω.1, ω.2.2, obsV P ω + ζ)
    have hpp : 0 < pp := piR_pos P hr _ _ hy _
    have hq : 0 < q := hψ0 _ _
    have hg : 0 ≤ gk r ζ := (gk_pos hr.ne' _).le
    have hlpp : 0 ≤ -log pp := neg_nonneg.2 (log_nonpos hpp.le (piR_le_one P hr _ _ _ _))
    have hlq : 0 ≤ -log q := neg_nonneg.2 (log_nonpos hq.le (hψ1 _ _))
    have hG : gibbsG P r ψ' (aOf ω - 1) (ω, ζ) = ENNReal.ofReal (gk r ζ * (q / pp)) := by
      simp only [gibbsG, ψ']
      rw [ENNReal.ofReal_mul hg, ENNReal.ofReal_div_of_pos hpp]
    rw [hG, ← ENNReal.ofReal_add (mul_nonneg hg hlpp) hg,
      ← ENNReal.ofReal_add (mul_nonneg hg hlq) (mul_nonneg hg (div_nonneg hq.le hpp.le))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog : log (q / pp) ≤ q / pp - 1 := log_le_sub_one_of_pos (div_pos hq hpp)
    rw [log_div hq.ne' hpp.ne'] at hlog
    nlinarith
  have hA := measurable_gibbsA P r hψm
  have hB : Measurable fun ω : Om => ∫⁻ ζ, gibbsG P r ψ' (aOf ω - 1) (ω, ζ) :=
    (measurable_digit_index (measurable_gibbsG P r hψ'm)).lintegral_prod_right'
  have h1 := lintegral_mono_ae hpt
  rw [lintegral_add_right _ measurable_const, lintegral_add_left hA, lintegral_const,
    measure_univ, mul_one] at h1
  have h2 := lintegral_gibbs P hr ψ' hψ'm hψs
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 (h1.trans (add_le_add le_rfl h2))

end RiemannCurve
