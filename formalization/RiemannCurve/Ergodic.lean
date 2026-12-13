import RiemannCurve.Dynamics
import RiemannCurve.CriticalCore
import Mathlib.Dynamics.Ergodic.Ergodic

/-! # Ergodicity of the natural extension (Lemma 3.1) -/
noncomputable section
namespace RiemannCurve
open Set MeasureTheory Filter Topology intervalIntegral
open scoped ENNReal BoundedContinuousFunction

/-! ### `m` is a probability measure -/

theorem integral_dens_y {x : ℝ} (hx : 0 ≤ x) :
    ∫ y in (0 : ℝ)..1, dens x y = 1 / (Real.log 2 * (1 + x)) := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hd : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y => y / (Real.log 2 * (1 + x * y)))
      (dens x y) y := by
    intro y hy
    rw [uIcc_of_le zero_le_one] at hy
    have hpos : 0 < 1 + x * y := by nlinarith [hy.1]
    have h := (hasDerivAt_id y).div ((((hasDerivAt_id y).const_mul x).const_add 1).const_mul
      (Real.log 2)) (mul_pos hl hpos).ne'
    refine h.congr_deriv ?_
    unfold dens; simp only [id]; field_simp; ring
  have hc : ContinuousOn (fun y => dens x y) (uIcc 0 1) := by
    intro y hy
    rw [uIcc_of_le zero_le_one] at hy
    have hpos : 0 < 1 + x * y := by nlinarith [hy.1]
    unfold dens
    exact (continuousAt_const.div (continuousAt_const.mul ((continuousAt_const.add
      (continuousAt_const.mul continuousAt_id)).pow 2)) (mul_pos hl (pow_pos hpos 2)).ne').continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp

theorem lintegral_dens_y {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ y in U01, ENNReal.ofReal (dens x y) = ENNReal.ofReal (1 / (Real.log 2 * (1 + x))) := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hc : ContinuousOn (fun y => dens x y) (Icc 0 1) := by
    intro y hy
    have hpos : 0 < 1 + x * y := by nlinarith [hy.1]
    unfold dens
    exact (continuousAt_const.div (continuousAt_const.mul ((continuousAt_const.add
      (continuousAt_const.mul continuousAt_id)).pow 2)) (mul_pos hl (pow_pos hpos 2)).ne').continuousWithinAt
  rw [← integral_dens_y hx, intervalIntegral.integral_of_le zero_le_one,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [show U01 = Ioo (0 : ℝ) 1 from rfl, integral_Ioc_eq_integral_Ioo]
  · exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  · exact ae_restrict_of_forall_mem measurableSet_U01 fun y hy => (dens_pos hx hy.1.le).le

theorem nu_univ : nu univ = 1 := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [← lintegral_one, lintegral_nu measurable_const]
  simp only [mul_one]
  rw [setLIntegral_congr_fun measurableSet_U01 fun x hx => lintegral_dens_y hx.1.le]
  have hc : ContinuousOn (fun x : ℝ => 1 / (Real.log 2 * (1 + x))) (Icc 0 1) := by
    intro x hx
    exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
      (mul_pos hl (show (0 : ℝ) < 1 + id x by simp only [id]; linarith [hx.1])).ne').continuousWithinAt
  rw [show U01 = Ioo (0 : ℝ) 1 from rfl]
  rw [← ofReal_integral_eq_lintegral_ofReal ((hc.integrableOn_compact isCompact_Icc).mono_set
    Ioo_subset_Icc_self) (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => by
      have := hx.1; exact (div_pos one_pos (mul_pos hl (by linarith))).le)]
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x => Real.log (1 + x) / Real.log 2)
      (1 / (Real.log 2 * (1 + x))) x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hpos : 0 < 1 + x := by linarith [hx.1]
    have h := (((hasDerivAt_id x).const_add 1).log hpos.ne').div_const (Real.log 2)
    refine h.congr_deriv ?_
    simp only [id]; field_simp
  rw [integral_eq_sub_of_hasDerivAt hd (hc.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable]
  norm_num [div_self hl.ne']

instance : IsProbabilityMeasure nu := ⟨nu_univ⟩

instance : Nonempty St := ⟨⟨.three, false, 0⟩⟩

instance : IsProbabilityMeasure unifSt := by
  constructor
  simp only [unifSt, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
  rw [ENat.card_eq_coe_fintype_card]; push_cast
  rw [ENNReal.inv_mul_cancel] <;> simp [Fintype.card_ne_zero]

instance : IsProbabilityMeasure mS := by unfold mS; infer_instance

/-! ### Iterates -/

/-- The state reached along a word, for general state maps. -/
def kWG (φ : ℕ → St → St) : List ℕ → St → St
  | [], k => k
  | a :: u, k => kWG φ u (φ a k)

theorem SmapG_iterate (φ : ℕ → St → St) : ∀ (n : ℕ) (k : St) (x y : ℝ),
    (SmapG φ)^[n] (k, (x, y)) = (kWG φ (wordOf n x) k, (gauss^[n] x, bword (wordOf n x).reverse y))
  | 0, k, x, y => rfl
  | n + 1, k, x, y => by
    rw [Function.iterate_succ_apply]
    show (SmapG φ)^[n] (φ (gdig x) k, (gauss x, 1 / ((gdig x : ℝ) + y))) = _
    rw [SmapG_iterate φ n]
    simp only [wordOf, kWG, Function.iterate_succ_apply, List.reverse_cons, bword_append]
    rfl

theorem digits_reverse {u : List ℕ} (h : Digits u) : Digits u.reverse :=
  fun a ha => h a (List.mem_reverse.1 ha)

theorem bword_contract {n : ℕ} {x : ℝ} (hx : Irr x) {y y' : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hy' : y' ∈ Icc (0 : ℝ) 1) :
    |bword (wordOf n x).reverse y - bword (wordOf n x).reverse y'| ≤ 2 / ((n : ℝ) + 1) := by
  have hd := digits_reverse (digits_wordOf n hx)
  have h := dist_le_clen hd zero_le_one ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
  have h2 := clen_le_inv hd zero_le_one le_rfl
  rw [List.length_reverse, length_wordOf] at h2
  exact h.trans h2

theorem ae_irr : ∀ᵐ x ∂(volume.restrict U01), Irr x := by
  have h : ∀ᵐ x ∂(volume : Measure ℝ), Irrational x := by
    have := countable_rat.measure_zero (volume : Measure ℝ)
    rw [ae_iff]; simpa using this
  filter_upwards [ae_restrict_mem measurableSet_U01, ae_restrict_of_ae h] with x hx hirr
  exact ⟨hx, hirr⟩

/-! ### Independence of the second coordinate -/

/-- Lebesgue measure on `(0,1)`. -/
def lam1 : Measure ℝ := volume.restrict U01

instance : IsProbabilityMeasure lam1 :=
  ⟨by simp [lam1, U01, Real.volume_Ioo]⟩

/-- `λ ⊗ λ`. -/
def lam2 : Measure (ℝ × ℝ) := lam1.prod lam1

theorem dens_ge {x y : ℝ} (hx : x ∈ U01) (hy : y ∈ U01) : 1 / (4 * Real.log 2) ≤ dens x y := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold dens
  apply one_div_le_one_div_of_le (by have := hx.1; have := hy.1; positivity)
  have hxy : x * y < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hxy0 : 0 < x * y := mul_pos hx.1 hy.1
  have : (1 + x * y) ^ 2 ≤ 4 := by nlinarith
  nlinarith

theorem lintegral_lam2_le {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ q, h q ∂lam2 ≤ ENNReal.ofReal (4 * Real.log 2) * ∫⁻ q, h q ∂nu := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have e : nu = lam2.withDensity (fun q => ENNReal.ofReal (dens q.1 q.2)) := by
    rw [nu, lam2, lam1, Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [e, lintegral_withDensity_eq_lintegral_mul _ measurable_dens hh, ← lintegral_const_mul _
    (measurable_dens.mul hh)]
  have hU : ∀ᵐ q ∂lam2, q.1 ∈ U01 ∧ q.2 ∈ U01 := by
    have h1 : ∀ᵐ q ∂lam2, q ∈ U01 ×ˢ U01 := by
      rw [lam2, lam1, Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_U01.prod measurableSet_U01)
    exact h1
  refine lintegral_mono_ae (hU.mono fun q hq => ?_)
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  conv_lhs => rw [← one_mul (h q)]
  gcongr
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have := dens_ge hq.1 hq.2
  rw [div_le_iff₀ (by positivity)] at this
  linarith

theorem lintegral_slice_le {h : St × (ℝ × ℝ) → ℝ≥0∞} (hh : Measurable h) (k : St) :
    ∫⁻ q, h (k, q) ∂lam2 ≤
      ENNReal.ofReal (4 * Real.log 2) * Fintype.card St * ∫⁻ ω, h ω ∂mS := by
  refine (lintegral_lam2_le (hh.comp measurable_prodMk_left)).trans ?_
  rw [lintegral_mS hh, mul_assoc]
  gcongr
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (by simp), one_mul]
  exact Finset.single_le_sum (f := fun k => ∫⁻ q, h (k, q) ∂nu) (fun _ _ => bot_le) (Finset.mem_univ k)

/-- `λ ⊗ λ ⊗ λ` on `(x, (y, y'))`. -/
def lam3 : Measure (ℝ × (ℝ × ℝ)) := lam1.prod lam2

instance : IsProbabilityMeasure lam2 := by unfold lam2; infer_instance
instance : IsProbabilityMeasure lam3 := by unfold lam3; infer_instance

theorem lintegral_lam3_fst {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p, h (p.1, p.2.1) ∂lam3 = ∫⁻ q, h q ∂lam2 := by
  have e := Measure.map_prod_map lam1 lam2 measurable_id measurable_fst
  rw [Measure.map_id, show lam2.map Prod.fst = lam1 by simp [lam2]] at e
  have := lintegral_map hh (measurable_id.prodMap measurable_fst) (μ := lam3)
  rw [lam3, ← e] at this
  exact this.symm

theorem lintegral_lam3_snd {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p, h (p.1, p.2.2) ∂lam3 = ∫⁻ q, h q ∂lam2 := by
  have e := Measure.map_prod_map lam1 lam2 measurable_id measurable_snd
  rw [Measure.map_id, show lam2.map Prod.snd = lam1 by simp [lam2]] at e
  have := lintegral_map hh (measurable_id.prodMap measurable_snd) (μ := lam3)
  rw [lam3, ← e] at this
  exact this.symm

theorem ae_lam3_good : ∀ᵐ p ∂lam3, Irr p.1 ∧ p.2.1 ∈ U01 ∧ p.2.2 ∈ U01 := by
  have hU : ∀ᵐ y ∂lam1, y ∈ U01 := ae_restrict_mem measurableSet_U01
  have h1 : ∀ᵐ p ∂lam3, Irr p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := lam1) (ν := lam2)).ae ae_irr
  have h2 : ∀ᵐ p ∂lam3, p.2.1 ∈ U01 :=
    (Measure.quasiMeasurePreserving_snd (μ := lam1) (ν := lam2)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := lam1) (ν := lam1)).ae hU)
  have h3 : ∀ᵐ p ∂lam3, p.2.2 ∈ U01 :=
    (Measure.quasiMeasurePreserving_snd (μ := lam1) (ν := lam2)).ae
      ((Measure.quasiMeasurePreserving_snd (μ := lam1) (ν := lam1)).ae hU)
  filter_upwards [h1, h2, h3] with p a b c using ⟨a, b, c⟩

theorem iterate_ae_inv {T : St × (ℝ × ℝ) → St × (ℝ × ℝ)} (hT : MeasurePreserving T mS mS)
    {B : St × (ℝ × ℝ) → ℝ} (hinv : B ∘ T =ᵐ[mS] B) : ∀ n : ℕ, B ∘ T^[n] =ᵐ[mS] B
  | 0 => by simp
  | n + 1 => by
    have ih := iterate_ae_inv hT hinv n
    have h2 : (B ∘ T^[n]) ∘ T =ᵐ[mS] B ∘ T := hT.quasiMeasurePreserving.ae_eq_comp ih
    rw [Function.iterate_succ, ← Function.comp_assoc]
    exact h2.trans hinv

/-- **Independence of `y`.** An invariant bounded function does not depend on `y`. -/
theorem indep_y (φ : ℕ → St → St) (hφ : ∀ a, Function.Bijective (φ (a + 1)))
    {B : St × (ℝ × ℝ) → ℝ} (hBm : Measurable B) {M : ℝ} (hBb : ∀ ω, |B ω| ≤ M)
    (hinv : B ∘ SmapG φ =ᵐ[mS] B) (k0 : St) :
    ∀ᵐ p ∂lam3, B (k0, (p.1, p.2.1)) = B (k0, (p.1, p.2.2)) := by
  set T := SmapG φ
  have hT : MeasurePreserving T mS mS := measurePreserving_SmapG φ hφ
  have hBF : ∀ q, Measurable fun q' => B (q, q') := fun q => hBm.comp measurable_prodMk_left
  set F : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p => ENNReal.ofReal |B (k0, (p.1, p.2.1)) - B (k0, (p.1, p.2.2))|
  have hFm : Measurable F := by
    refine ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp <| Measurable.sub ?_ ?_))
    · exact hBm.comp (measurable_const.prodMk (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    · exact hBm.comp (measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  suffices h0 : ∫⁻ p, F p ∂lam3 = 0 by
    have := (lintegral_eq_zero_iff hFm).1 h0
    filter_upwards [this] with p hp
    simp only [F, Pi.zero_apply, ENNReal.ofReal_eq_zero] at hp
    have := abs_nonneg (B (k0, (p.1, p.2.1)) - B (k0, (p.1, p.2.2)))
    linarith [abs_le.1 (le_antisymm hp this ▸ le_refl _ : |B (k0, (p.1, p.2.1)) - B (k0, (p.1, p.2.2))| ≤ 0)]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set c0 : ℝ := 4 * Real.log 2 * Fintype.card St
  have hc0 : 0 < c0 := by
    have h1 : (0 : ℝ) < Fintype.card St := by exact_mod_cast Fintype.card_pos
    exact mul_pos (mul_pos (by norm_num) hl) h1
  have hC : ENNReal.ofReal (4 * Real.log 2) * (Fintype.card St : ℝ≥0∞) = ENNReal.ofReal c0 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  set e : ℝ := ε / (4 * c0)
  have he : 0 < e := by have : (0 : ℝ) < ε := hε; positivity
  -- approximation on each slice
  have happ : ∀ k : St, ∃ g : ℝ × ℝ →ᵇ ℝ, ∫⁻ q, ‖B (k, q) - g q‖ₑ ∂nu ≤ ENNReal.ofReal e := by
    intro k
    have hint : Integrable (fun q => B (k, q)) nu :=
      (integrable_const M).mono' (hBF k).aestronglyMeasurable
        (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hBb (k, q))
    obtain ⟨g, hg, -⟩ := hint.exists_boundedContinuous_lintegral_sub_le
      (ENNReal.ofReal_pos.2 he).ne'
    exact ⟨g, hg⟩
  choose g hg using happ
  set G : St × (ℝ × ℝ) → ℝ := fun ω => g ω.1 ω.2
  have hGm : Measurable G := measurable_from_prod_countable_right fun k => (g k).continuous.measurable
  have hBG : ∫⁻ ω, ENNReal.ofReal |B ω - G ω| ∂mS ≤ ENNReal.ofReal e := by
    rw [lintegral_mS (g := fun ω => ENNReal.ofReal |B ω - G ω|)
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hBm.sub hGm)))]
    calc (Fintype.card St : ℝ≥0∞)⁻¹ * ∑ k, ∫⁻ q, ENNReal.ofReal |B (k, q) - G (k, q)| ∂nu
        ≤ (Fintype.card St : ℝ≥0∞)⁻¹ * ∑ _k : St, ENNReal.ofReal e := by
          gcongr with k
          have := hg k
          simp only [Real.enorm_eq_ofReal_abs] at this
          exact this
      _ = ENNReal.ofReal e := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel (by simp [Fintype.card_ne_zero]) (by simp), one_mul]
  -- uniform continuity on `[0,1]²`
  have huc : ∀ k : St, ∃ δ > 0, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, dist p q < δ → dist (g k p) (g k q) < ε / 4 := by
    intro k
    have := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      ).uniformContinuousOn_of_continuous (g k).continuous.continuousOn
    exact Metric.uniformContinuousOn_iff.1 this (ε / 4) (by have : (0 : ℝ) < ε := hε; positivity)
  choose δ hδ hδg using huc
  set δ0 := Finset.univ.inf' Finset.univ_nonempty δ
  have hδ0 : 0 < δ0 := (Finset.lt_inf'_iff _).2 fun k _ => hδ k
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ0)
  have hNδ : 2 / ((N : ℝ) + 1) < δ0 := by
    rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hδ0] at hN; nlinarith
  -- the three terms
  set A1 : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal |B (k0, (p.1, p.2.1)) - G (T^[N] (k0, (p.1, p.2.1)))|
  set A2 : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal |G (T^[N] (k0, (p.1, p.2.1))) - G (T^[N] (k0, (p.1, p.2.2)))|
  set A3 : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal |G (T^[N] (k0, (p.1, p.2.2))) - B (k0, (p.1, p.2.2))|
  have hTN : Measurable (T^[N]) := (measurable_SmapG φ).iterate N
  have hA1m : Measurable A1 := ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp <| Measurable.sub
    (hBm.comp (measurable_const.prodMk (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
    ((hGm.comp hTN).comp (measurable_const.prodMk (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd))))))
  have hA2m : Measurable A2 := ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp <| Measurable.sub
    ((hGm.comp hTN).comp (measurable_const.prodMk (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd))))
    ((hGm.comp hTN).comp (measurable_const.prodMk (measurable_fst.prodMk
      (measurable_snd.comp measurable_snd))))))
  have htri : ∀ p, F p ≤ A1 p + A2 p + A3 p := by
    intro p
    simp only [F, A1, A2, A3]
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have := abs_sub_le (B (k0, (p.1, p.2.1))) (G (T^[N] (k0, (p.1, p.2.1)))) (B (k0, (p.1, p.2.2)))
    have := abs_sub_le (G (T^[N] (k0, (p.1, p.2.1)))) (G (T^[N] (k0, (p.1, p.2.2))))
      (B (k0, (p.1, p.2.2)))
    linarith
  -- bound on the first and third terms
  have hside : ∀ h : ℝ × ℝ → ℝ≥0∞,
      h = (fun q => ENNReal.ofReal |B (k0, q) - G (T^[N] (k0, q))|) →
      ∫⁻ q, h q ∂lam2 ≤ ENNReal.ofReal (ε / 4) := by
    rintro h rfl
    have hm : Measurable fun ω => ENNReal.ofReal |B ω - G (T^[N] ω)| :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hBm.sub (hGm.comp hTN)))
    refine (lintegral_slice_le hm k0).trans ?_
    have e1 : ∫⁻ ω, ENNReal.ofReal |B ω - G (T^[N] ω)| ∂mS =
        ∫⁻ ω, ENNReal.ofReal |B ω - G ω| ∂mS := by
      have hinvN := iterate_ae_inv hT hinv N
      rw [lintegral_congr_ae (hinvN.mono fun ω hω => by
        show ENNReal.ofReal |B ω - G (T^[N] ω)| = ENNReal.ofReal |(B ∘ T^[N]) ω - G (T^[N] ω)|
        rw [hω])]
      exact (hT.iterate N).lintegral_comp (f := fun ω => ENNReal.ofReal |B ω - G ω|)
        (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hBm.sub hGm)))
    rw [e1, hC]
    calc ENNReal.ofReal c0 * ∫⁻ ω, ENNReal.ofReal |B ω - G ω| ∂mS ≤ ENNReal.ofReal c0 * ENNReal.ofReal e :=
          by gcongr
      _ = ENNReal.ofReal (ε / 4) := by
          rw [← ENNReal.ofReal_mul hc0.le]; congr 1; simp only [e]; field_simp
  have hI1 : ∫⁻ p, A1 p ∂lam3 ≤ ENNReal.ofReal (ε / 4) := by
    rw [lintegral_lam3_fst (h := fun q => ENNReal.ofReal |B (k0, q) - G (T^[N] (k0, q))|)
      (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp <| Measurable.sub (hBF k0)
        ((hGm.comp hTN).comp measurable_prodMk_left))))]
    exact hside _ rfl
  have hI3 : ∫⁻ p, A3 p ∂lam3 ≤ ENNReal.ofReal (ε / 4) := by
    have e3 : (fun p => A3 p) = fun p => ENNReal.ofReal |B (k0, (p.1, p.2.2)) - G (T^[N] (k0, (p.1, p.2.2)))| := by
      funext p; simp only [A3]; rw [abs_sub_comm]
    rw [e3, lintegral_lam3_snd (h := fun q => ENNReal.ofReal |B (k0, q) - G (T^[N] (k0, q))|)
      (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp <| Measurable.sub (hBF k0)
        ((hGm.comp hTN).comp measurable_prodMk_left))))]
    exact hside _ rfl
  -- the middle term
  have hI2 : ∫⁻ p, A2 p ∂lam3 ≤ ENNReal.ofReal (ε / 4) := by
    calc ∫⁻ p, A2 p ∂lam3 ≤ ∫⁻ _p, ENNReal.ofReal (ε / 4) ∂lam3 := by
          refine lintegral_mono_ae (ae_lam3_good.mono fun p hp => ?_)
          obtain ⟨hx, hy, hy'⟩ := hp
          simp only [A2]
          apply ENNReal.ofReal_le_ofReal
          simp only [T, SmapG_iterate, G]
          set w := wordOf N p.1
          have hxN := iterate_irr N hx
          have m1 : (gauss^[N] p.1, bword w.reverse p.2.1) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
            ⟨⟨hxN.1.1.le, hxN.1.2.le⟩, bword_mem (digits_reverse (digits_wordOf N hx))
              ⟨hy.1.le, hy.2.le⟩⟩
          have m2 : (gauss^[N] p.1, bword w.reverse p.2.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
            ⟨⟨hxN.1.1.le, hxN.1.2.le⟩, bword_mem (digits_reverse (digits_wordOf N hx))
              ⟨hy'.1.le, hy'.2.le⟩⟩
          have hd : dist (gauss^[N] p.1, bword w.reverse p.2.1) (gauss^[N] p.1, bword w.reverse p.2.2)
              < δ (kWG φ w k0) := by
            rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
            refine lt_of_le_of_lt (bword_contract (n := N) hx ⟨hy.1.le, hy.2.le⟩
              ⟨hy'.1.le, hy'.2.le⟩) ?_
            exact hNδ.trans_le (Finset.inf'_le _ (Finset.mem_univ _))
          have := hδg _ _ m1 _ m2 hd
          rw [Real.dist_eq] at this
          exact this.le
      _ = ENNReal.ofReal (ε / 4) := by rw [lintegral_const, measure_univ, mul_one]
  calc ∫⁻ p, F p ∂lam3 ≤ ∫⁻ p, A1 p + A2 p + A3 p ∂lam3 := lintegral_mono htri
    _ = ∫⁻ p, A1 p ∂lam3 + ∫⁻ p, A2 p ∂lam3 + ∫⁻ p, A3 p ∂lam3 := by
        have e1 : ∫⁻ p, A1 p + A2 p + A3 p ∂lam3 = ∫⁻ p, A1 p + A2 p ∂lam3 + ∫⁻ p, A3 p ∂lam3 :=
          lintegral_add_left (hA1m.add hA2m) _
        have e2 : ∫⁻ p, A1 p + A2 p ∂lam3 = ∫⁻ p, A1 p ∂lam3 + ∫⁻ p, A2 p ∂lam3 :=
          lintegral_add_left hA1m _
        rw [e1, e2]
    _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := by
        gcongr
    _ ≤ ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        rw [show (ε : ℝ≥0∞) = ENNReal.ofReal ε by simp]
        apply ENNReal.ofReal_le_ofReal
        have : (0 : ℝ) ≤ ε := ε.2
        linarith

/-! ### The inverse map -/

/-- Exchange of `x` and `y`. -/
def swapΩ (ω : St × (ℝ × ℝ)) : St × (ℝ × ℝ) := (ω.1, (ω.2.2, ω.2.1))

theorem measurable_swapΩ : Measurable swapΩ :=
  measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))

theorem dens_symm (x y : ℝ) : dens x y = dens y x := by unfold dens; ring

theorem measurePreserving_swapΩ : MeasurePreserving swapΩ mS mS := by
  refine ⟨measurable_swapΩ, ?_⟩
  ext A hA
  rw [Measure.map_apply measurable_swapΩ hA, ← lintegral_indicator_one hA,
    ← lintegral_indicator_one (measurable_swapΩ hA),
    lintegral_mS (measurable_one.indicator (measurable_swapΩ hA)),
    lintegral_mS (measurable_one.indicator hA)]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  have hm1 : Measurable fun q : ℝ × ℝ => (swapΩ ⁻¹' A).indicator (1 : St × (ℝ × ℝ) → ℝ≥0∞) (k, q) :=
    (measurable_one.indicator (measurable_swapΩ hA)).comp measurable_prodMk_left
  have hm2 : Measurable fun q : ℝ × ℝ => A.indicator (1 : St × (ℝ × ℝ) → ℝ≥0∞) (k, q) :=
    (measurable_one.indicator hA).comp measurable_prodMk_left
  rw [lintegral_nu hm1, lintegral_nu hm2]
  have hsw : ∀ x y : ℝ, (swapΩ ⁻¹' A).indicator (1 : St × (ℝ × ℝ) → ℝ≥0∞) (k, (x, y)) =
      A.indicator 1 (k, (y, x)) := fun x y => by
    by_cases h : (k, (y, x)) ∈ A <;> simp [swapΩ, h]
  simp_rw [hsw]
  rw [lintegral_lintegral_swap]
  · simp_rw [dens_symm]
  · have : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (dens q.1 q.2) * A.indicator 1 (k, (q.2, q.1)) :=
      measurable_dens.mul ((measurable_one.indicator hA).comp (measurable_const.prodMk measurable_swap))
    exact this.aemeasurable

/-- The inverse state maps. -/
def stepInv (a : ℕ) : St → St := (stepEquiv a).symm

theorem stepInv_bijective (a : ℕ) : Function.Bijective (stepInv a) := (stepEquiv a).symm.bijective

theorem step_stepInv (a : ℕ) (k : St) : step a (stepInv a k) = k := (stepEquiv a).apply_symm_apply k

/-- The inverse of the natural extension. -/
def Sinv (ω : St × (ℝ × ℝ)) : St × (ℝ × ℝ) := swapΩ (SmapG stepInv (swapΩ ω))

theorem measurePreserving_Sinv : MeasurePreserving Sinv mS mS :=
  measurePreserving_swapΩ.comp ((measurePreserving_SmapG stepInv fun a => stepInv_bijective _).comp
    measurePreserving_swapΩ)

theorem Smap_Sinv {ω : St × (ℝ × ℝ)} (hx : ω.2.1 ∈ U01) (hy : ω.2.2 ∈ U01) : Smap (Sinv ω) = ω := by
  obtain ⟨k, x, y⟩ := ω
  simp only at hx hy
  have hy0 := hy.1
  set a := gdig y
  have hdig : gdig (1 / ((a : ℝ) + x)) = a := by
    unfold gdig
    rw [one_div_one_div, Nat.floor_eq_iff (by have := hx.1; positivity)]
    constructor <;> linarith [hx.1, hx.2]
  have hgauss : gauss (1 / ((a : ℝ) + x)) = x := by
    unfold gauss; rw [hdig, one_div_one_div]; ring
  have hinv : 1 / ((a : ℝ) + gauss y) = y := by
    unfold gauss; rw [show (a : ℝ) + (1 / y - (gdig y : ℝ)) = 1 / y by simp only [a]; ring,
      one_div_one_div]
  simp only [Sinv, swapΩ, SmapG, Smap]
  rw [hdig, hgauss, step_stepInv]
  simp only [a] at hinv ⊢
  rw [hinv]

theorem ae_U01 : ∀ᵐ ω ∂mS, ω.2.1 ∈ U01 ∧ ω.2.2 ∈ U01 := by
  have h : ∀ᵐ q ∂nu, q.1 ∈ U01 ∧ q.2 ∈ U01 := by
    have : ∀ᵐ q ∂(volume.restrict (U01 ×ˢ U01)), q ∈ U01 ×ˢ U01 :=
      ae_restrict_mem (measurableSet_U01.prod measurableSet_U01)
    exact (withDensity_absolutelyContinuous _ _).ae_le this
  exact (Measure.quasiMeasurePreserving_snd (μ := unifSt) (ν := nu)).ae h

theorem inv_of_Sinv {B : St × (ℝ × ℝ) → ℝ} (hinv : B ∘ Smap =ᵐ[mS] B) : B ∘ Sinv =ᵐ[mS] B := by
  have h1 : (B ∘ Smap) ∘ Sinv =ᵐ[mS] B ∘ Sinv :=
    measurePreserving_Sinv.quasiMeasurePreserving.ae_eq_comp hinv
  refine h1.symm.trans ?_
  filter_upwards [ae_U01] with ω hω
  simp only [Function.comp_apply, Smap_Sinv hω.1 hω.2]

/-- **Independence of `x`.** -/
theorem indep_x {B : St × (ℝ × ℝ) → ℝ} (hBm : Measurable B) {M : ℝ} (hBb : ∀ ω, |B ω| ≤ M)
    (hinv : B ∘ Smap =ᵐ[mS] B) (k0 : St) :
    ∀ᵐ p ∂lam3, B (k0, (p.2.1, p.1)) = B (k0, (p.2.2, p.1)) := by
  have hS := inv_of_Sinv hinv
  have h2 : (B ∘ Sinv) ∘ swapΩ =ᵐ[mS] B ∘ swapΩ :=
    measurePreserving_swapΩ.quasiMeasurePreserving.ae_eq_comp hS
  have hcomp : (B ∘ swapΩ) ∘ SmapG stepInv = (B ∘ Sinv) ∘ swapΩ := by
    funext ω; simp [Sinv, swapΩ]
  have := indep_y stepInv (fun a => stepInv_bijective _) (B := B ∘ swapΩ)
    (hBm.comp measurable_swapΩ) (fun ω => hBb _) (by rw [hcomp]; exact h2) k0
  simpa [swapΩ] using this

/-! ### Constancy -/

theorem lintegral_lam2_eq {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂lam2 = ∫⁻ x, ∫⁻ y, F (x, y) ∂lam1 ∂lam1 :=
  lintegral_prod _ hF.aemeasurable

theorem lintegral_lam3_eq {F : ℝ × (ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂lam3 = ∫⁻ x, ∫⁻ y, ∫⁻ z, F (x, (y, z)) ∂lam1 ∂lam1 ∂lam1 := by
  rw [lam3, lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun x => ?_
  exact lintegral_lam2_eq (hF.comp measurable_prodMk_left)

/-- `λ²` on pairs of points. -/
def lam4 : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := lam2.prod lam2

instance : IsProbabilityMeasure lam4 := by unfold lam4; infer_instance

/-- `((x,y),(x',y')) ↦ (x,(y,y'))` preserves the measures. -/
theorem mp_pi1 : MeasurePreserving (fun Q : (ℝ × ℝ) × (ℝ × ℝ) => (Q.1.1, (Q.1.2, Q.2.2))) lam4 lam3 := by
  have h1 := measurePreserving_prodAssoc lam1 lam1 lam2
  have h2 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (Prod.map (id : ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ)))
      (lam1.prod (lam1.prod lam2)) lam3 :=
    (MeasurePreserving.id lam1).prod ((MeasurePreserving.id lam1).prod
      (measurePreserving_snd (μ := lam1) (ν := lam1)))
  exact h2.comp h1

/-- `((x,y),(x',y')) ↦ (y',(x,x'))` preserves the measures. -/
theorem mp_pi2 : MeasurePreserving (fun Q : (ℝ × ℝ) × (ℝ × ℝ) => (Q.2.2, (Q.1.1, Q.2.1))) lam4 lam3 := by
  have h0 : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) lam2 lam1 := measurePreserving_fst
  have h1 : MeasurePreserving (Prod.map (Prod.fst : ℝ × ℝ → ℝ) (id : ℝ × ℝ → ℝ × ℝ)) lam4
      (lam1.prod lam2) := h0.prod (MeasurePreserving.id lam2)
  have h2 := (measurePreserving_prodAssoc lam1 lam1 lam1).symm
  have h3 := Measure.measurePreserving_swap (μ := lam2) (ν := lam1)
  exact h3.comp (h2.comp h1)

theorem slice_const {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (h1 : ∀ᵐ p ∂lam3, f (p.1, p.2.1) = f (p.1, p.2.2))
    (h2 : ∀ᵐ p ∂lam3, f (p.2.1, p.1) = f (p.2.2, p.1)) :
    ∃ c, ∀ᵐ q ∂lam2, f q = c := by
  set d : ℝ → ℝ → ℝ≥0∞ := fun a b => ENNReal.ofReal |a - b|
  have hdm : Measurable fun p : ℝ × ℝ => d p.1 p.2 :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
  set G1 : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p => d (f (p.1, p.2.1)) (f (p.1, p.2.2))
  set G2 : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p => d (f (p.2.1, p.1)) (f (p.2.2, p.1))
  have hG1 : Measurable G1 :=
    hdm.comp ((hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have hG2 : Measurable G2 :=
    hdm.comp ((hf.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).prodMk
      (hf.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)))
  have I1 : ∫⁻ p, G1 p ∂lam3 = 0 := (lintegral_eq_zero_iff hG1).2 (h1.mono fun p hp => by simp [G1, d, hp])
  have I2 : ∫⁻ p, G2 p ∂lam3 = 0 := (lintegral_eq_zero_iff hG2).2 (h2.mono fun p hp => by simp [G2, d, hp])
  set H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun Q => d (f Q.1) (f Q.2)
  have hH : Measurable H := hdm.comp ((hf.comp measurable_fst).prodMk (hf.comp measurable_snd))
  have hD : ∫⁻ Q, H Q ∂lam4 = 0 := by
    refine le_antisymm ?_ bot_le
    calc ∫⁻ Q, H Q ∂lam4 ≤ ∫⁻ Q, (G1 (Q.1.1, (Q.1.2, Q.2.2)) + G2 (Q.2.2, (Q.1.1, Q.2.1))) ∂lam4 := by
          refine lintegral_mono fun Q => ?_
          simp only [H, G1, G2, d]
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_sub_le _ (f (Q.1.1, Q.2.2)) _)
      _ = ∫⁻ Q, G1 (Q.1.1, (Q.1.2, Q.2.2)) ∂lam4 + ∫⁻ Q, G2 (Q.2.2, (Q.1.1, Q.2.1)) ∂lam4 :=
          lintegral_add_left (hG1.comp mp_pi1.measurable) _
      _ = 0 := by
          rw [mp_pi1.lintegral_comp hG1, mp_pi2.lintegral_comp hG2, I1, I2, add_zero]
  -- conclude
  have hae := (lintegral_eq_zero_iff hH).1 hD
  rw [lam4] at hae
  have hae2 := Measure.ae_ae_of_ae_prod hae
  obtain ⟨q0, hq0⟩ := hae2.exists
  refine ⟨f q0, hq0.mono fun q hq => ?_⟩
  simp only [H, d, Pi.zero_apply, ENNReal.ofReal_eq_zero] at hq
  have := abs_nonneg (f q0 - f q)
  have h0 : |f q0 - f q| = 0 := le_antisymm hq this
  linarith [abs_eq_zero.1 h0]

/-! ### Ergodicity -/

def stepsAll (k : St) : List St := (List.range 8).map (fun j => step (j + 1) k)

def orbClos : ℕ → List St → List St
  | 0, l => l
  | n + 1, l => orbClos n ((l ++ l.flatMap stepsAll).dedup)

set_option maxRecDepth 100000 in
theorem allReach : ∀ k : St, k ∈ orbClos 6 [⟨.three, false, 0⟩] := by decide

theorem const_of_inv {c : St → ℝ} (hc : ∀ a k, c (step (a + 1) k) = c k) :
    ∀ n (l : List St), (∀ k ∈ l, c k = c ⟨.three, false, 0⟩) →
      ∀ k ∈ orbClos n l, c k = c ⟨.three, false, 0⟩
  | 0, l, hl => hl
  | n + 1, l, hl => by
    refine const_of_inv hc n _ fun k hk => ?_
    rw [List.mem_dedup, List.mem_append] at hk
    rcases hk with hk | hk
    · exact hl k hk
    · obtain ⟨k', hk', hkk⟩ := List.mem_flatMap.1 hk
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hkk
      rw [hc j k']; exact hl k' hk'

theorem nu_slab_pos (a : ℕ) : 0 < nu (Ia a ×ˢ univ) := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hm : MeasurableSet (Ia a ×ˢ (univ : Set ℝ)) := (measurableSet_Ia a).prod MeasurableSet.univ
  have h := lintegral_lam2_le (h := (Ia a ×ˢ univ).indicator 1) (measurable_one.indicator hm)
  rw [lintegral_indicator_one hm, lintegral_indicator_one hm] at h
  have hlam : 0 < lam2 (Ia a ×ˢ univ) := by
    rw [lam2, Measure.prod_prod, measure_univ, mul_one, lam1, Measure.restrict_apply (measurableSet_Ia a)]
    have hsub : Ia a ⊆ U01 := by
      intro x hx
      refine ⟨lt_trans (by positivity) hx.1, ?_⟩
      have := hx.2
      have : 1 / ((a : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(a.cast_nonneg : (0 : ℝ) ≤ a)]
      linarith
    rw [inter_eq_left.2 hsub, Ia, Real.volume_Ioo, ENNReal.ofReal_pos, sub_pos]
    apply one_div_lt_one_div_of_lt (by positivity); linarith
  by_contra h0
  push Not at h0
  rw [nonpos_iff_eq_zero] at h0
  rw [h0, mul_zero] at h
  exact absurd (hlam.trans_le h) (lt_irrefl 0)

/-- Invariant bounded functions are almost surely constant. -/
theorem inv_const {B : St × (ℝ × ℝ) → ℝ} (hBm : Measurable B) {M : ℝ} (hBb : ∀ ω, |B ω| ≤ M)
    (hinv : B ∘ Smap =ᵐ[mS] B) : ∃ c : ℝ, B =ᵐ[mS] fun _ => c := by
  -- constancy on each slice
  have hslice : ∀ k : St, ∃ c, ∀ᵐ q ∂nu, B (k, q) = c := by
    intro k
    obtain ⟨c, hc⟩ := slice_const (f := fun q => B (k, q)) (hBm.comp measurable_prodMk_left)
      (indep_y step (fun a => (step_injective (a + 1)).bijective_of_finite) hBm hBb hinv k)
      (indep_x hBm hBb hinv k)
    refine ⟨c, ?_⟩
    have hac : nu ≪ lam2 := by
      have e : nu = lam2.withDensity (fun q => ENNReal.ofReal (dens q.1 q.2)) := by
        rw [nu, lam2, lam1, Measure.volume_eq_prod, ← Measure.prod_restrict]
      rw [e]; exact withDensity_absolutelyContinuous _ _
    exact hac.ae_le hc
  choose c hc using hslice
  have hBc : B =ᵐ[mS] fun ω => c ω.1 := by
    have hmeas : MeasurableSet {ω : St × (ℝ × ℝ) | B ω ≠ c ω.1} :=
      (measurableSet_eq_fun hBm ((measurable_of_countable c).comp measurable_fst)).compl
    rw [Filter.EventuallyEq, ae_iff, ← lintegral_indicator_one hmeas,
      lintegral_mS (measurable_one.indicator hmeas)]
    simp only [mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, false_or]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hm2 : MeasurableSet {q : ℝ × ℝ | B (k, q) ≠ c k} :=
      (measurableSet_eq_fun (hBm.comp measurable_prodMk_left) measurable_const).compl
    have : (fun q => {ω : St × (ℝ × ℝ) | B ω ≠ c ω.1}.indicator (1 : St × (ℝ × ℝ) → ℝ≥0∞) (k, q)) =
        {q : ℝ × ℝ | B (k, q) ≠ c k}.indicator 1 := by
      funext q; by_cases h : B (k, q) = c k <;> simp [h]
    rw [this, lintegral_indicator_one hm2]
    exact (ae_iff.1 (hc k))
  -- invariance of the constants
  have hstep : ∀ a k, c (step (a + 1) k) = c k := by
    intro a k
    by_contra hne
    have h1 : (fun ω => c ω.1) ∘ Smap =ᵐ[mS] B ∘ Smap :=
      measurePreserving_Smap.quasiMeasurePreserving.ae_eq_comp hBc.symm
    set E : Set (St × (ℝ × ℝ)) := {k} ×ˢ (Ia a ×ˢ univ)
    have hE : 0 < mS E := by
      rw [mS, Measure.prod_prod]
      refine ENNReal.mul_pos ?_ (nu_slab_pos a).ne'
      simp [unifSt, Fintype.card_ne_zero]
    have hnull : mS E = 0 := by
      refine measure_mono_null (t := {ω | ¬ (((fun ω => c ω.1) ∘ Smap) ω = (B ∘ Smap) ω ∧
        (B ∘ Smap) ω = B ω ∧ B ω = c ω.1)}) ?_ ?_
      · rintro ω ⟨hk, hx, -⟩ ⟨e1, e2, e3⟩
        simp only [mem_singleton_iff] at hk
        obtain ⟨k', x, y⟩ := ω
        simp only at hk hx
        subst hk
        simp only [Function.comp_apply, Smap, SmapG, gdig_of_mem_Ia hx] at e1 e2 e3
        exact hne (e1.trans (e2.trans e3))
      · rw [← ae_iff]
        filter_upwards [h1, hinv, hBc] with ω a1 a2 a3 using ⟨a1, a2, a3⟩
    exact absurd hnull hE.ne'
  have hconst : ∀ k, c k = c ⟨.three, false, 0⟩ := fun k =>
    const_of_inv hstep 6 _ (by simp) k (allReach k)
  exact ⟨c ⟨.three, false, 0⟩, hBc.trans (Eventually.of_forall fun ω => hconst ω.1)⟩

/-- **Lemma 3.1.** The natural extension is ergodic. -/
theorem ergodic_Smap : Ergodic Smap mS := by
  refine ⟨measurePreserving_Smap, ⟨fun s hs hinv => ?_⟩⟩
  set B : St × (ℝ × ℝ) → ℝ := s.indicator 1
  have hBm : Measurable B := measurable_one.indicator hs
  have hBb : ∀ ω, |B ω| ≤ 1 := fun ω => by
    by_cases h : ω ∈ s <;> simp [B, h]
  have hinvB : B ∘ Smap =ᵐ[mS] B := Eventually.of_forall fun ω => by
    show s.indicator 1 (Smap ω) = s.indicator 1 ω
    have : Smap ω ∈ s ↔ ω ∈ s := by
      rw [← mem_preimage, hinv]
    by_cases h : ω ∈ s
    · rw [indicator_of_mem (this.2 h), indicator_of_mem h]; rfl
    · rw [indicator_of_notMem (fun h' => h (this.1 h')), indicator_of_notMem h]
  obtain ⟨c, hc⟩ := inv_const hBm hBb hinvB
  rw [Filter.eventuallyConst_set]
  by_cases hc0 : c = 0
  · right
    filter_upwards [hc] with ω hω hmem
    simp [B, hmem, hc0] at hω
  · left
    filter_upwards [hc] with ω hω
    by_contra hmem
    simp [B, hmem] at hω
    exact hc0 hω.symm

end RiemannCurve
