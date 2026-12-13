import RiemannCurve.Transfer6
import RiemannCurve.Critical

/-! # Returning to the given normalization (§6.3): the lower input and Theorem A

On `[j, j + 1/2]` the curve is `R(t) = R(0) + (πi/2)(F₃(2t - 2j) - (2t - 2j))`, and on
`[j - 1/2, j]` it is the conjugate of the same expression at `2j - 2t`.  Hence on each half
period `R + g` is a similarity image of the base curve `f_{(3,Id),0} + h` with Lipschitz `h`,
after an affine change of the time, and the scalar track of `R + g` is a bi-Lipschitz image of
the graph of a nonzero real observation of the base curve.  Small balls pass through these
operations and through finite covers, which proves `LowerInput` and hence Theorem A. -/
noncomputable section
namespace RiemannCurve
open MeasureTheory Set Metric Filter Real Finset
open scoped ENNReal NNReal Topology ComplexConjugate

/-! ### Small balls under absolute continuity, bi-Lipschitz maps and finite covers -/

section Generic

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X]

theorem SmallBalls.of_ac {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {d : ℝ} (H : SmallBalls μ d) (h : ν ≪ μ) : SmallBalls ν d :=
  fun _ _ ht => h.ae_le (H.compare ν ht)

/-- Small balls from a finite family of measures dominating a multiple of the measure. -/
theorem smallBalls_of_cover {ν : Measure X} [IsFiniteMeasure ν] {ι : Type*} (s : Finset ι)
    (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)] {d : ℝ} (H : ∀ i ∈ s, SmallBalls (μ i) d)
    {c : ℝ≥0∞} (hcov : ∀ A, MeasurableSet A → ν A ≤ c * ∑ i ∈ s, μ i A) : SmallBalls ν d := by
  intro t ht0 htd
  set S : Set X := {x | ¬ ∀ᶠ r : ℝ in 𝓝[>] 0, (ν (ball x r)).toReal ≤ r ^ t}
  have hS : ∀ i ∈ s, μ i S = 0 := fun i hi => by
    have := (H i hi).compare ν htd
    rw [ae_iff] at this; exact this
  set T : Set X := ⋂ i ∈ s, toMeasurable (μ i) S
  have hTm : MeasurableSet T := MeasurableSet.biInter s.countable_toSet fun i _ =>
    measurableSet_toMeasurable _ _
  have hST : S ⊆ T := subset_iInter₂ fun i _ => subset_toMeasurable _ _
  have hT0 : ∀ i ∈ s, μ i T = 0 := fun i hi =>
    measure_mono_null (biInter_subset_of_mem hi) (by rw [measure_toMeasurable]; exact hS i hi)
  have hνT : ν T = 0 := by
    have := hcov T hTm
    rw [Finset.sum_eq_zero hT0, mul_zero] at this
    exact le_antisymm this (zero_le')
  rw [ae_iff]
  exact measure_mono_null hST hνT

end Generic

section Maps

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Small balls pass to images under maps with a Lipschitz left inverse. -/
theorem SmallBalls.map_inv {μ : Measure X} [IsFiniteMeasure μ] {d : ℝ} (H : SmallBalls μ d)
    {Ψ : X → Y} (hΨ : Measurable Ψ) {Ψ' : Y → X} {K : ℝ≥0} (hΨ' : LipschitzWith K Ψ')
    (hinv : ∀ x, Ψ' (Ψ x) = x) : SmallBalls (μ.map Ψ) d := by
  refine SmallBalls.pullback hΨ'.locallyLipschitz ?_
  rw [Measure.map_map hΨ'.continuous.measurable hΨ, show Ψ' ∘ Ψ = id from funext hinv, Measure.map_id]
  exact H

end Maps

theorem volume_U01_lt_top : volume U01 < ⊤ := by
  rw [U01, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top

instance : IsFiniteMeasure (volume.restrict U01) := ⟨by
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact volume_U01_lt_top⟩

/-- Affine images of a set mapped into `[0,1]` are absolutely continuous to length on `(0,1)`. -/
theorem piece_ac {I : Set ℝ} {a b : ℝ} (ha : a ≠ 0) (hI : ∀ t ∈ I, a * t + b ∈ Icc (0 : ℝ) 1) :
    (volume.restrict I).map (fun t => a * t + b) ≪ volume.restrict U01 := by
  have hσ : Measurable fun t : ℝ => a * t + b := by fun_prop
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  rw [Measure.restrict_apply hS] at h0
  rw [Measure.map_apply hσ hS, Measure.restrict_apply (hσ hS)]
  have h1 : volume (S ∩ Icc (0 : ℝ) 1) = 0 := by
    refine measure_mono_null (t := (S ∩ U01) ∪ {0, 1}) ?_
      (measure_union_null h0 ((Set.toFinite _).measure_zero _))
    rintro x ⟨hxS, hx0, hx1⟩
    rcases eq_or_lt_of_le hx0 with h | h
    · right; simp [h.symm]
    rcases eq_or_lt_of_le hx1 with h' | h'
    · right; simp [h']
    · left; exact ⟨hxS, h, h'⟩
  have h2 : (fun t => a * t + b) ⁻¹' S ∩ I ⊆
      (fun t => a * t) ⁻¹' ((fun u => u + b) ⁻¹' (S ∩ Icc (0 : ℝ) 1)) :=
    fun t ⟨htS, htI⟩ => ⟨htS, hI t htI⟩
  refine measure_mono_null h2 ?_
  rw [Real.volume_preimage_mul_left ha, measure_preimage_add_right, h1, mul_zero]

/-- **Small balls on a piece** from the base curve. -/
theorem piece_smallBalls {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X]
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {G : ℝ → Z} (hG : Continuous G) {d : ℝ} (H : SmallBalls ((volume.restrict U01).map G) d)
    {Ψ : Z → X} (hΨ : Continuous Ψ) {Ψ' : X → Z} {K : ℝ≥0} (hΨ' : LipschitzWith K Ψ')
    (hinv : ∀ z, Ψ' (Ψ z) = z) {I : Set ℝ} (hIm : MeasurableSet I) (hIb : Bornology.IsBounded I)
    {a b : ℝ} (ha : a ≠ 0) (hI : ∀ t ∈ I, a * t + b ∈ Icc (0 : ℝ) 1) {F : ℝ → X}
    (hF : ∀ t ∈ I, F t = Ψ (G (a * t + b))) : SmallBalls ((volume.restrict I).map F) d := by
  have : IsFiniteMeasure (volume.restrict I) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hIb.measure_lt_top⟩
  have H1 : SmallBalls (((volume.restrict U01).map G).map Ψ) d := H.map_inv hΨ.measurable hΨ' hinv
  have hσ : Measurable fun t : ℝ => a * t + b := by fun_prop
  have e : (volume.restrict I).map F = (((volume.restrict I).map (fun t => a * t + b)).map G).map Ψ := by
    rw [Measure.map_map hG.measurable hσ, Measure.map_map hΨ.measurable (hG.measurable.comp hσ)]
    exact Measure.map_congr ((ae_restrict_mem hIm).mono fun t ht => hF t ht)
  rw [e]
  exact H1.of_ac (((piece_ac ha hI).map hG.measurable).map hΨ.measurable)

/-! ### The curve on half periods -/

/-- The constant `πi/2`. -/
def cI : ℂ := π * Complex.I / 2

theorem cI_ne : cI ≠ 0 := by
  unfold cI
  exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero) two_ne_zero

theorem curve_plus (j : ℤ) (t : ℝ) :
    curve t = curve 0 + cI * (F3r (2 * t + -2 * j) - ((2 * t + -2 * j : ℝ) : ℂ)) := by
  have h1 : curve t = curve ((2 * t + -2 * j) / 2) := by
    rw [show (2 * t + -2 * j) / 2 = t + ((-j : ℤ) : ℝ) by push_cast; ring, curve_add_int]
  rw [h1]
  have := curve_half_sub (2 * t + -2 * j)
  rw [cI, F3r]
  linear_combination this

theorem curve_minus (j : ℤ) (t : ℝ) :
    curve t = conj (curve 0 + cI * (F3r (-2 * t + 2 * j) - ((-2 * t + 2 * j : ℝ) : ℂ))) := by
  have h1 : curve t = conj (curve ((-2 * t + 2 * j) / 2)) := by
    rw [← curve_neg, show -((-2 * t + 2 * j) / 2) = t + ((-j : ℤ) : ℝ) by push_cast; ring, curve_add_int]
  rw [h1]
  congr 1
  have := curve_half_sub (-2 * t + 2 * j)
  rw [cI, F3r]
  linear_combination this

theorem F3r_eq_Fy {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : F3r x = Fy 0 k0 0 x := by
  rw [Fy0_eq_fS ⟨le_rfl, zero_le_one⟩ hx, k0, fS_zero_state]; rfl

/-! ### Lipschitz bookkeeping -/

theorem lip_comb {f : ℝ → ℂ} {K : ℝ≥0} (hf : LipschitzWith K f) (A B C : ℂ) (α β : ℝ) :
    ∃ K' : ℝ≥0, LipschitzWith K' (fun x : ℝ => A * (B + C * (x : ℂ) + f (α * x + β))) := by
  refine ⟨Real.toNNReal (‖A‖ * (‖C‖ + K * |α|)), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have hf' := hf.dist_le_mul (α * x + β) (α * y + β)
  rw [dist_eq_norm, Real.dist_eq] at hf'
  have e : A * (B + C * (x : ℂ) + f (α * x + β)) - A * (B + C * (y : ℂ) + f (α * y + β)) =
      A * (C * ((x - y : ℝ) : ℂ) + (f (α * x + β) - f (α * y + β))) := by push_cast; ring
  rw [e, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖C * ((x - y : ℝ) : ℂ) + (f (α * x + β) - f (α * y + β))‖
      ≤ ‖C‖ * |x - y| + K * |α * x + β - (α * y + β)| := by
        refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) hf')
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ = (‖C‖ + K * |α|) * |x - y| := by
        rw [show α * x + β - (α * y + β) = α * (x - y) by ring, abs_mul]; ring

theorem lip_conj {f : ℝ → ℂ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith K (fun x => conj (f x)) :=
  LipschitzWith.of_dist_le_mul fun x y => by rw [Complex.dist_conj_conj]; exact hf.dist_le_mul x y

theorem lip_v (v : ℂ →ₗ[ℝ] ℝ) {f : ℝ → ℂ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∃ K', LipschitzWith K' (fun x => v (f x)) := by
  set vL := LinearMap.toContinuousLinearMap v
  refine ⟨‖vL‖₊ * K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq, NNReal.coe_mul, coe_nnnorm, mul_assoc]
  have e : v (f x) - v (f y) = vL (f x - f y) := by
    simp only [vL, map_sub, LinearMap.coe_toContinuousLinearMap']
  rw [e, ← Real.norm_eq_abs]
  refine (vL.le_opNorm _).trans ?_
  rw [← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (norm_nonneg _)

theorem lip_mul_inv : LipschitzWith ‖cI⁻¹‖₊ (fun w : ℂ => cI⁻¹ * w) :=
  LipschitzWith.of_dist_le_mul fun w w' => by
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, coe_nnnorm]

theorem lip_mul_inv_conj : LipschitzWith ‖cI⁻¹‖₊ (fun w : ℂ => cI⁻¹ * conj w) :=
  LipschitzWith.of_dist_le_mul fun w w' => by
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, coe_nnnorm, ← map_sub, Complex.norm_conj]

theorem lip_affine_pair (a c : ℝ) : LipschitzWith (Real.toNNReal (max |a| 1))
    (fun p : ℝ × ℝ => (a * p.1 + c, p.2)) :=
  LipschitzWith.of_dist_le_mul fun p q => by
    have hm : (0 : ℝ) ≤ max |a| 1 := le_trans zero_le_one (le_max_right _ _)
    simp only [Prod.dist_eq, Real.dist_eq]
    rw [Real.coe_toNNReal _ hm]
    have e : a * p.1 + c - (a * q.1 + c) = a * (p.1 - q.1) := by ring
    rw [e, abs_mul]
    refine max_le ?_ ?_
    · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (abs_nonneg _) hm
    · calc |p.2 - q.2| = 1 * |p.2 - q.2| := (one_mul _).symm
        _ ≤ max |a| 1 * max |p.1 - q.1| |p.2 - q.2| :=
          mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) hm

/-! ### The four kinds of pieces -/

section Pieces

variable {g : ℝ → ℂ} {K : ℝ≥0} (hg : LipschitzWith K g) (j : ℤ)

theorem mem_plus {t : ℝ} (ht : t ∈ Icc (j : ℝ) (j + 1 / 2)) : 2 * t + -2 * (j : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem mem_minus {t : ℝ} (ht : t ∈ Icc ((j : ℝ) - 1 / 2) j) : -2 * t + 2 * (j : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

include hg in
theorem image_plus : SmallBalls ((volume.restrict (Icc (j : ℝ) (j + 1 / 2))).map (curve + g)) (4 / 3) := by
  set h : ℝ → ℂ := fun x => cI⁻¹ * (curve 0 + (-cI) * (x : ℂ) + g ((1 / 2) * x + j))
  obtain ⟨Kh, hh⟩ := lip_comb hg cI⁻¹ (curve 0) (-cI) (1 / 2) j
  refine piece_smallBalls (continuous_Fc PV hh.continuous) (smallBalls_two hh)
    (continuous_const_mul cI) lip_mul_inv (fun z => by rw [← mul_assoc, inv_mul_cancel₀ cI_ne, one_mul])
    measurableSet_Icc (Metric.isBounded_Icc _ _) (by norm_num : (2 : ℝ) ≠ 0) (fun t ht => mem_plus j ht)
    (fun t ht => ?_)
  have hx := mem_plus j ht
  have ht' : (1 / 2) * (2 * t + -2 * (j : ℝ)) + j = t := by ring
  simp only [Pi.add_apply, Fobs, PV, ContinuousLinearMap.id_apply, h, ht']
  rw [curve_plus j t, F3r_eq_Fy hx]
  field_simp [cI_ne]
  ring

include hg in
theorem image_minus : SmallBalls ((volume.restrict (Icc ((j : ℝ) - 1 / 2) j)).map (curve + g)) (4 / 3) := by
  set h : ℝ → ℂ := fun x => cI⁻¹ * (curve 0 + (-cI) * (x : ℂ) + conj (g ((-1 / 2) * x + j)))
  obtain ⟨Kh, hh⟩ := lip_comb (lip_conj hg) cI⁻¹ (curve 0) (-cI) (-1 / 2) j
  refine piece_smallBalls (continuous_Fc PV hh.continuous) (smallBalls_two hh)
    (Complex.continuous_conj.comp (continuous_const_mul cI)) lip_mul_inv_conj
    (fun z => by
      show cI⁻¹ * conj (conj (cI * z)) = z
      rw [Complex.conj_conj, ← mul_assoc, inv_mul_cancel₀ cI_ne, one_mul])
    measurableSet_Icc (Metric.isBounded_Icc _ _) (by norm_num : (-2 : ℝ) ≠ 0) (fun t ht => mem_minus j ht)
    (fun t ht => ?_)
  have hx := mem_minus j ht
  have ht' : (-1 / 2) * (-2 * t + 2 * (j : ℝ)) + j = t := by ring
  simp only [Pi.add_apply, Fobs, PV, ContinuousLinearMap.id_apply, h, ht', Function.comp]
  rw [curve_minus j t, F3r_eq_Fy hx]
  have e : cI * (Fy 0 k0 0 (-2 * t + 2 * j) + cI⁻¹ * (curve 0 + -cI * ((-2 * t + 2 * j : ℝ) : ℂ) +
      conj (g t))) = curve 0 + cI * (Fy 0 k0 0 (-2 * t + 2 * j) - ((-2 * t + 2 * j : ℝ) : ℂ)) + conj (g t) := by
    field_simp [cI_ne]; ring
  rw [e]; simp only [map_add, Complex.conj_conj]

/-- A real observation composed with a complex scaling. -/
def ellP (v : ℂ →ₗ[ℝ] ℝ) : ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (v ∘ₗ (LinearMap.mulLeft ℂ cI).restrictScalars ℝ)

def ellM (v : ℂ →ₗ[ℝ] ℝ) : ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (v ∘ₗ Complex.conjCLE.toLinearMap ∘ₗ (LinearMap.mulLeft ℂ cI).restrictScalars ℝ)

theorem ellP_apply (v : ℂ →ₗ[ℝ] ℝ) (w : ℂ) : ellP v w = v (cI * w) := rfl

theorem ellM_apply (v : ℂ →ₗ[ℝ] ℝ) (w : ℂ) : ellM v w = v (conj (cI * w)) := rfl

theorem exists_ne_v {v : ℂ →ₗ[ℝ] ℝ} (hv : v ≠ 0) : ∃ w, v w ≠ 0 := by
  by_contra h; push Not at h; exact hv (LinearMap.ext h)

theorem ellP_ne {v : ℂ →ₗ[ℝ] ℝ} (hv : v ≠ 0) : ellP v ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_ne_v hv
  intro h
  have := congrArg (fun L : ℂ →L[ℝ] ℝ => L (cI⁻¹ * w)) h
  simp only [ellP_apply, ContinuousLinearMap.zero_apply, ← mul_assoc, mul_inv_cancel₀ cI_ne, one_mul] at this
  exact hw this

theorem ellM_ne {v : ℂ →ₗ[ℝ] ℝ} (hv : v ≠ 0) : ellM v ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_ne_v hv
  intro h
  have := congrArg (fun L : ℂ →L[ℝ] ℝ => L (cI⁻¹ * conj w)) h
  simp only [ellM_apply, ContinuousLinearMap.zero_apply, ← mul_assoc, mul_inv_cancel₀ cI_ne, one_mul,
    Complex.conj_conj] at this
  exact hw this

include hg in
theorem graph_plus {v : ℂ →ₗ[ℝ] ℝ} (hv : v ≠ 0) :
    SmallBalls ((volume.restrict (Icc (j : ℝ) (j + 1 / 2))).map (scalarTrack v (curve + g))) (5 / 4) := by
  set h : ℝ → ℝ := fun x => v (curve 0 + (-cI) * (x : ℂ) + g ((1 / 2) * x + j))
  obtain ⟨Kc, hc⟩ := lip_comb hg 1 (curve 0) (-cI) (1 / 2) j
  obtain ⟨Kh, hh⟩ := lip_v v hc
  have hfun : h = fun x : ℝ => v (1 * (curve 0 + (-cI) * (x : ℂ) + g ((1 / 2) * x + j))) :=
    funext fun x => by simp only [h, one_mul]
  have hh' : LipschitzWith Kh h := hfun ▸ hh
  refine piece_smallBalls (continuous_Fg (ellP v) hh'.continuous) (smallBalls_graph (ellP v) (ellP_ne hv) hh')
    (Ψ := fun p : ℝ × ℝ => ((1 / 2) * p.1 + j, p.2)) (by fun_prop) (lip_affine_pair 2 (-2 * j))
    (fun p => by simp only; ext <;> simp only <;> ring)
    measurableSet_Icc (Metric.isBounded_Icc _ _) (by norm_num : (2 : ℝ) ≠ 0) (fun t ht => mem_plus j ht)
    (fun t ht => ?_)
  have hx := mem_plus j ht
  have ht' : (1 / 2) * (2 * t + -2 * (j : ℝ)) + j = t := by ring
  simp only [scalarTrack, Fg, Fobs, ht', h, Pi.add_apply]
  rw [curve_plus j t, F3r_eq_Fy hx, ellP_apply, ← map_add]
  congr 2
  ring

include hg in
theorem graph_minus {v : ℂ →ₗ[ℝ] ℝ} (hv : v ≠ 0) :
    SmallBalls ((volume.restrict (Icc ((j : ℝ) - 1 / 2) j)).map (scalarTrack v (curve + g))) (5 / 4) := by
  set h : ℝ → ℝ := fun x => v (conj (curve 0 + (-cI) * (x : ℂ) + conj (g ((-1 / 2) * x + j))))
  obtain ⟨Kc, hc⟩ := lip_comb (lip_conj hg) 1 (curve 0) (-cI) (-1 / 2) j
  obtain ⟨Kh, hh⟩ := lip_v v (lip_conj hc)
  have hfun : h = fun x : ℝ => v (conj (1 * (curve 0 + (-cI) * (x : ℂ) + conj (g ((-1 / 2) * x + j))))) :=
    funext fun x => by simp only [h, one_mul]
  have hh' : LipschitzWith Kh h := hfun ▸ hh
  refine piece_smallBalls (continuous_Fg (ellM v) hh'.continuous) (smallBalls_graph (ellM v) (ellM_ne hv) hh')
    (Ψ := fun p : ℝ × ℝ => ((-1 / 2) * p.1 + j, p.2)) (by fun_prop) (lip_affine_pair (-2) (2 * j))
    (fun p => by simp only; ext <;> simp only <;> ring)
    measurableSet_Icc (Metric.isBounded_Icc _ _) (by norm_num : (-2 : ℝ) ≠ 0) (fun t ht => mem_minus j ht)
    (fun t ht => ?_)
  have hx := mem_minus j ht
  have ht' : (-1 / 2) * (-2 * t + 2 * (j : ℝ)) + j = t := by ring
  simp only [scalarTrack, Fg, Fobs, ht', h, Pi.add_apply]
  rw [curve_minus j t, F3r_eq_Fy hx, ellM_apply, ← map_add, ← map_add]
  congr 2
  simp only [map_add, map_sub, map_mul, map_neg, Complex.conj_conj]
  ring

end Pieces

/-! ### Assembly -/

/-- The half periods. -/
def Ipc (j : ℤ) (b : Bool) : Set ℝ := if b then Icc (j : ℝ) (j + 1 / 2) else Icc ((j : ℝ) - 1 / 2) j

theorem cover_Ipc {E : Set ℝ} {m : ℕ} (hE : E ⊆ Icc (-(m : ℝ)) m) :
    E ⊆ ⋃ i ∈ (Finset.Icc (-(m : ℤ)) m ×ˢ (Finset.univ : Finset Bool)), Ipc i.1 i.2 := by
  intro t ht
  have hb := hE ht
  have hr := abs_sub_round t
  rw [abs_le] at hr
  set j := round t
  have hj1 : (j : ℝ) ≤ m := by
    have : (j : ℝ) < m + 1 := by linarith [hb.2]
    have h' : j < (m : ℤ) + 1 := by exact_mod_cast this
    exact_mod_cast (by omega : j ≤ (m : ℤ))
  have hj2 : -(m : ℝ) ≤ j := by
    have : -(m : ℝ) - 1 < j := by linarith [hb.1]
    have h' : -(m : ℤ) - 1 < j := by exact_mod_cast this
    exact_mod_cast (by omega : -(m : ℤ) ≤ j)
  have hjs : j ∈ Finset.Icc (-(m : ℤ)) m := Finset.mem_Icc.2 ⟨by exact_mod_cast hj2, by exact_mod_cast hj1⟩
  rcases le_total (j : ℝ) t with h | h
  · exact mem_iUnion₂.2 ⟨(j, true), Finset.mem_product.2 ⟨hjs, Finset.mem_univ _⟩,
      by simp only [Ipc, if_true]; exact ⟨h, by linarith⟩⟩
  · exact mem_iUnion₂.2 ⟨(j, false), Finset.mem_product.2 ⟨hjs, Finset.mem_univ _⟩,
      by simp only [Ipc, Bool.false_eq_true, if_false]; exact ⟨by linarith, h⟩⟩

theorem lower_assembly {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X] {F : ℝ → X} (hF : Continuous F)
    {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) {d : ℝ}
    (H : ∀ j b, SmallBalls ((volume.restrict (Ipc j b)).map F) d) : SmallBalls (observed F E) d := by
  have := observed_probability hF hE hp
  obtain ⟨m, hm⟩ := exists_nat_subset_Icc hE
  have hEm : E ⊆ Icc (-(m : ℝ)) m := subset_closure.trans hm
  set s := Finset.Icc (-(m : ℤ)) m ×ˢ (Finset.univ : Finset Bool)
  have hfin : ∀ i : ℤ × Bool, IsFiniteMeasure ((volume.restrict (Ipc i.1 i.2)).map F) := fun i => by
    have : IsFiniteMeasure (volume.restrict (Ipc i.1 i.2)) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      unfold Ipc; split_ifs
      · exact measure_Icc_lt_top
      · exact measure_Icc_lt_top⟩
    infer_instance
  refine smallBalls_of_cover s (fun i => (volume.restrict (Ipc i.1 i.2)).map F) (fun i _ => H i.1 i.2)
    (c := (volume E)⁻¹) fun A hA => ?_
  have hIm : ∀ i : ℤ × Bool, MeasurableSet (Ipc i.1 i.2) := fun i => by
    unfold Ipc; split_ifs <;> exact measurableSet_Icc
  rw [observed, lengthLaw, Measure.map_apply hF.measurable hA, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hF.measurable hA)]
  refine mul_le_mul' le_rfl ?_
  calc volume (F ⁻¹' A ∩ E) ≤ volume (⋃ i ∈ s, F ⁻¹' A ∩ Ipc i.1 i.2) := by
        refine measure_mono fun t ht => ?_
        obtain ⟨i, hi, hti⟩ := mem_iUnion₂.1 (cover_Ipc hEm ht.2)
        exact mem_iUnion₂.2 ⟨i, hi, ht.1, hti⟩
    _ ≤ ∑ i ∈ s, volume (F ⁻¹' A ∩ Ipc i.1 i.2) := measure_biUnion_finset_le _ _
    _ = ∑ i ∈ s, (volume.restrict (Ipc i.1 i.2)).map F A := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Measure.map_apply hF.measurable hA, Measure.restrict_apply (hF.measurable hA)]

/-- **The lower input** (§§3–6). -/
theorem lowerInput : LowerInput := by
  intro E hE _ hp g K hg v hv
  have hf : Continuous (curve + g) := continuous_curve.add hg.continuous
  refine ⟨lower_assembly hf hE hp fun j b => ?_, lower_assembly (continuous_scalarTrack v hf) hE hp
    fun j b => ?_⟩
  · cases b
    · exact image_minus hg j
    · exact image_plus hg j
  · cases b
    · exact graph_minus hg j hv
    · exact graph_plus hg j hv

/-- **Theorem A.** -/
theorem theoremA : TheoremA := theoremA_of_lower lowerInput

end RiemannCurve
