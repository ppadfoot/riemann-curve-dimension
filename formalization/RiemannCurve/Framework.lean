import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! # Dimension framework

This file is copied verbatim (apart from the namespace, the section structure and
the omission of Weierstrass-specific results) from the verified companion
formalization `ppadfoot/complex-weierstrass-real-bases`, revision
`f2892777ecc835d29a05f5b60cbf58aeb2917853`, files `Dimension.lean` (definition of
`LocalRate`), `Covers.lean`, `Local.lean`, `Mass.lean`, `Box.lean`, `Targets.lean`,
`SliceCover.lean`, `Comparison.lean`, `Projection.lean` and `Curve.lean`, together with
two lemmas of `Weierstrass/LocalDimension.lean` from `ppadfoot/weierstrass-real-bases`
(revision `f120e6bcef`).
It is vendored so that this project does not have to compile the whole real
Weierstrass formalization, which the companion modules import. All definitions
are identical to the companion's. -/
noncomputable section
namespace RiemannCurve
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

def LocalRate {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (z : Z) (a : ℝ) : Prop :=
  Tendsto (fun r : ℝ => Real.log (μ (ball z r)).toReal / Real.log r) (𝓝[>] 0) (𝓝 a)

def spaceGraph (f : ℝ → ℂ) (E : Set ℝ) := (fun x => (x,f x)) '' E

section LocalDimension
theorem le_dimH_from_uniform_mass {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    {E : Set X} (hE : μ E ≠ 0) (s : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε)
    (hmass : ∀ x ∈ E, ∀ r : ℝ≥0∞, r ≤ ε →
      μ (Metric.closedEBall x r) ≤ r ^ (s : ℝ)) : (s : ℝ≥0∞) ≤ dimH E := by
  have dominated : μ.restrict E ≤ μH[(s:ℝ)] := by
    apply Measure.le_hausdorffMeasure _ _ ε hε
    intro A hA
    calc
      μ.restrict E A ≤ μ.restrict E (closure A) := measure_mono subset_closure
      _ = μ (closure A ∩ E) := Measure.restrict_apply isClosed_closure.measurableSet
      _ ≤ (Metric.ediam A) ^ (s:ℝ) := by
        by_cases h : (closure A ∩ E).Nonempty
        · obtain ⟨x,hx,hxE⟩ := h
          apply le_trans (measure_mono (t := Metric.closedEBall x (Metric.ediam A)) ?_)
            (hmass x hxE _ hA)
          intro y hy
          change edist y x ≤ Metric.ediam A
          rw [← Metric.ediam_closure]
          exact Metric.edist_le_ediam_of_mem hy.1 hx
        · simp [Set.not_nonempty_iff_eq_empty.mp h]
  apply le_dimH_of_hausdorffMeasure_ne_zero
  have hd := dominated E
  rw [Measure.restrict_apply_self] at hd
  exact ne_of_gt ((pos_iff_ne_zero.mpr hE).trans_le hd)

/-- Applying the preceding argument on one of countably many scales allows
the starting threshold to depend on the center. -/
theorem le_dimH_from_ae_eventual_mass {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    {G : Set X} (hG : μ G ≠ 0) (s : ℝ≥0)
    (eps : ℕ → ℝ≥0∞) (hpos : ∀ n, 0 < eps n)
    (hmass : ∀ᵐ x ∂μ, x ∈ G → ∃ n, ∀ r : ℝ≥0∞, r ≤ eps n →
      μ (Metric.closedEBall x r) ≤ r ^ (s : ℝ)) :
    (s : ℝ≥0∞) ≤ dimH G := by
  let E (n : ℕ) := {x ∈ G | ∀ r : ℝ≥0∞, r ≤ eps n →
    μ (Metric.closedEBall x r) ≤ r ^ (s : ℝ)}
  have cover : G ≤ᵐ[μ] (⋃ n, E n) := by
    filter_upwards [hmass] with x hx
    intro hxG
    obtain ⟨n,hn⟩ := hx hxG
    exact mem_iUnion.mpr ⟨n, hxG, hn⟩
  have hu : μ (⋃ n, E n) ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hG).trans_le (measure_mono_ae cover))
  obtain ⟨n,hn⟩ : ∃ n, μ (E n) ≠ 0 := by
    by_contra! h
    exact hu (measure_iUnion_null h)
  exact (le_dimH_from_uniform_mass μ hn s (hpos n) fun _ hx => hx.2).trans
    (dimH_mono fun _ hx => hx.1)
end LocalDimension

section Covers
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def PowerCover (T : Set X) (d : ℝ) : Prop :=
  ∃ D K : ℝ, 1 ≤ D ∧ 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∃ (ι : Type) (_ : Fintype ι) (cover : ι → Set X), T ⊆ ⋃ i, cover i ∧
      (∀ i, ediam (cover i) ≤ ENNReal.ofReal (D*r)) ∧ (Fintype.card ι : ℝ) ≤ K * r ^ (-d)

theorem PowerCover.mono {T U : Set X} {d : ℝ} (H : PowerCover T d) (sub : U ⊆ T) :
    PowerCover U d := by
  obtain ⟨D,K,hD,hK,H⟩ := H
  refine ⟨D,K,hD,hK,?_⟩
  intro r hr hr'
  obtain ⟨ι,fi,c,hc,hd,hN⟩ := H r hr hr'
  exact ⟨ι,fi,c,sub.trans hc,hd,hN⟩

theorem PowerCover.image {T : Set X} {d : ℝ} (H : PowerCover T d)
    {f : X → Y} (hf : LipschitzWith 1 f) : PowerCover (f '' T) d := by
  obtain ⟨D,K,hD,hK,H⟩ := H
  refine ⟨D,K,hD,hK,?_⟩
  intro r hr hr'
  obtain ⟨ι,fi,c,hc,hd,hN⟩ := H r hr hr'
  refine ⟨ι,fi,fun i => f '' c i,?_,?_,hN⟩
  · rw [← Set.image_iUnion]
    exact image_mono hc
  · intro i
    exact (hf.ediam_image_le _).trans (by simpa using hd i)

theorem PowerCover.min {T : Set X} {a b : ℝ} (H : PowerCover T a) (H' : PowerCover T b) :
    PowerCover T (min a b) := by
  rcases le_total a b with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]
end Covers

section Local
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

def LocalUpper (μ : Measure X) (x : X) (d : ℝ) : Prop :=
  ∀ s : ℝ, d < s → ∀ᶠ r : ℝ in 𝓝[>] 0,
    Real.log (μ (ball x r)).toReal / Real.log r ≤ s

private theorem light_centers_of_cover {X ι : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [Fintype ι] (μ : Measure X) (T : Set X) (cover : ι → Set X)
    {R : ℝ} (τ : ℝ≥0∞) (coverT : T ⊆ ⋃ i, cover i)
    (diam : ∀ i, ediam (cover i) < ENNReal.ofReal R) :
    μ {x ∈ T | μ (ball x R) < τ} ≤ Fintype.card ι • τ := by
  classical
  let B := {x ∈ T | μ (ball x R) < τ}
  have hsub : B ⊆ ⋃ i, B ∩ cover i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (coverT hx.1)
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  have hcell (i : ι) : μ (B ∩ cover i) ≤ τ := by
    by_cases h : (B ∩ cover i).Nonempty
    · obtain ⟨z, hz⟩ := h
      refine (measure_mono (t := ball z R) ?_).trans hz.1.2.le
      intro y hy
      exact edist_lt_ofReal.mp ((edist_le_ediam_of_mem hy.2 hz.2).trans_lt (diam i))
    · simp [not_nonempty_iff_eq_empty.mp h]
  exact (measure_mono hsub).trans ((measure_iUnion_fintype_le μ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => hcell i)).trans_eq (by rw [Finset.card_univ])))

private theorem log_bound_of_geometric_mass (μ : Measure X) [IsFiniteMeasure μ]
    {z : X} {s d q : ℝ} (hs : 0 < s) (hsd : s < d) (hq : 0 < q) (hq' : q < 1)
    (h : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((q^n)^s) ≤ μ (ball z (q^n))) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      Real.log (μ (ball z r)).toReal / Real.log r ≤ d := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨M,hM⟩ := exists_nat_gt (s/(d-s))
  let L := max N M
  have hsmall : 0 < q^L := pow_pos hq L
  filter_upwards [Ioo_mem_nhdsGT hsmall, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with r hr hr1
  obtain ⟨n,hnlow,hnhi⟩ := exists_nat_pow_near_of_lt_one hr.1 hr1.2.le hq hq'
  have hn : L ≤ n := by
    by_contra! contra
    have hp : q^L ≤ q^(n+1) := pow_le_pow_of_le_one hq.le hq'.le (by omega)
    linarith [hr.2]
  have hN1 : N ≤ n+1 := (Nat.le_max_left N M).trans (hn.trans (Nat.le_succ _))
  have mass := hN (n+1) hN1
  have lower : ENNReal.ofReal ((q^(n+1))^s) ≤ μ (ball z r) :=
    mass.trans (measure_mono (ball_subset_ball hnlow.le))
  have lr : (q^(n+1))^s ≤ (μ (ball z r)).toReal := by
    simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg (pow_pos hq _).le _)] using
      (ENNReal.toReal_mono (measure_ne_top _ _) lower)
  have scaled : (q^n)^d ≤ (q^(n+1))^s := by
    rw [← Real.rpow_natCast_mul hq.le n d, ← Real.rpow_natCast_mul hq.le (n+1) s]
    apply Real.rpow_le_rpow_of_exponent_ge hq hq'.le
    push_cast
    have hm' : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_max_right N M).trans hn
    have := (div_lt_iff₀ (sub_pos.mpr hsd)).mp (hM.trans_le hm')
    linarith
  have rb : r^d ≤ (μ (ball z r)).toReal :=
    ((Real.rpow_le_rpow hr.1.le hnhi (hs.trans hsd).le).trans scaled).trans lr
  apply (div_le_iff_of_neg (Real.log_neg hr.1 hr1.2)).mpr
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hr.1 d) rb
  rwa [Real.log_rpow hr.1] at hlog


omit [MeasurableSpace X] in
theorem PowerCover.small {T : Set X} {d : ℝ} (H : PowerCover T d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ (ι : Type) (_ : Fintype ι) (cover : ι → Set X), T ⊆ ⋃ i, cover i ∧
        (∀ i, ediam (cover i) < ENNReal.ofReal r) ∧ (Fintype.card ι : ℝ) ≤ K * r ^ (-d) := by
  obtain ⟨D,K,hD,hK,H⟩ := H
  have hp : 0 < D+1 := by linarith
  refine ⟨K*((D+1)⁻¹)^(-d),by positivity,?_⟩
  intro r hr hr1
  obtain ⟨ι,fi,c,hc,hd,hN⟩ := H (r/(D+1)) (by positivity)
    ((div_le_one hp).mpr (by linarith))
  refine ⟨ι,fi,c,hc,fun i => (hd i).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr ?_),
    hN.trans_eq ?_⟩
  · rw [← mul_div_assoc,div_lt_iff₀ hp]; nlinarith
  · rw [div_eq_mul_inv, Real.mul_rpow hr.le (by positivity)];ring

theorem PowerCover.geometric_mass {T : Set X} {d : ℝ} (H : PowerCover T d)
    (μ : Measure X) {s q : ℝ} (hs : d < s) (hq : 0 < q) (hq' : q < 1) :
    ∀ᵐ z ∂μ, z ∈ T → ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((q^n)^s) ≤ μ (ball z (q^n)) := by
  obtain ⟨K,hK,cover⟩ := H.small
  let bad (n : ℕ) := {z ∈ T | μ (ball z (q^n)) < ENNReal.ofReal ((q^n)^s)}
  let h := q^(-d+s)
  have hh : 0 ≤ h := Real.rpow_nonneg hq.le _
  have hh' : h < 1 := Real.rpow_lt_one hq.le hq' (by linarith)
  have cost (n : ℕ) : μ (bad n) ≤ ENNReal.ofReal (K*h^n) := by
    have hr := pow_pos hq n
    obtain ⟨ι,fi,c,hc,hd,hN⟩ := cover (q^n) hr (pow_le_one₀ hq.le hq'.le)
    apply (light_centers_of_cover μ T c (ENNReal.ofReal ((q^n)^s)) hc hd).trans
    rw [nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hr.le s)).trans_eq ?_
    unfold h
    rw [Real.rpow_pow_comm hq.le (-d+s) n,Real.rpow_add hr,mul_assoc]
  have finite : (∑' n, μ (bad n)) ≠ ⊤ := ne_top_of_le_ne_top
    (((summable_geometric_of_lt_one hh hh').mul_left K).tsum_ofReal_ne_top)
      (ENNReal.tsum_le_tsum cost)
  filter_upwards [ae_eventually_notMem finite] with z hz
  intro zT
  filter_upwards [hz] with n hn
  exact le_of_not_gt (fun hbad => hn ⟨zT,hbad⟩)

/-- The reference measure need not have the same distribution as length. -/
theorem PowerCover.ae_upper {T : Set X} {d : ℝ} (H : PowerCover T d) (hd : 0 ≤ d)
    (μ : Measure X) [IsFiniteMeasure μ] (full : ∀ᵐ z ∂μ, z ∈ T) :
    ∀ᵐ z ∂μ, LocalUpper μ z d := by
  have all : ∀ᵐ z ∂μ, ∀ v : ℚ, d < (v:ℝ) →
      ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (((1/2:ℝ)^n)^(v:ℝ)) ≤ μ (ball z ((1/2:ℝ)^n)) := by
    apply ae_all_iff.mpr
    intro v
    by_cases h : d < (v : ℝ)
    · filter_upwards [full,H.geometric_mass μ h (q := 1/2) (by norm_num) (by norm_num)]
        with z hz h' using fun _ => h' hz
    · exact .of_forall (fun _ hv => (h hv).elim)
  filter_upwards [all] with z hz
  intro s hs
  obtain ⟨v,hv,vs⟩ := exists_rat_btwn hs
  exact log_bound_of_geometric_mass μ (hd.trans_lt hv) vs
    (q := 1/2) (by norm_num) (by norm_num) (hz v hv)

/-- Normalized Lebesgue measure and the law of an observation. -/
def lengthLaw (E : Set ℝ) : Measure ℝ := (volume E)⁻¹ • volume.restrict E

def observed (F : ℝ → X) (E : Set ℝ) : Measure X := (lengthLaw E).map F

theorem length_probability {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    IsProbabilityMeasure (lengthLaw E) := by
  constructor
  rw [lengthLaw,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel hp (hE.measure_lt_top (μ := volume)).ne]

theorem observed_probability [BorelSpace X] {F : ℝ → X} (hF : Continuous F)
    {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    IsProbabilityMeasure (observed F E) := by
  let := length_probability hE hp
  exact Measure.isProbabilityMeasure_map hF.measurable.aemeasurable

theorem observed_full [BorelSpace X] {F : ℝ → X} (hF : Continuous F)
    {E : Set ℝ} (hE : Bornology.IsBounded E) :
    ∀ᵐ z ∂observed F E, z ∈ F '' closure E := by
  have h := (hE.isCompact_closure.image hF).isClosed.measurableSet
  apply ae_iff.mpr
  change observed F E (F '' closure E)ᶜ = 0
  rw [observed,Measure.map_apply hF.measurable h.compl,lengthLaw,Measure.smul_apply,
    Measure.restrict_apply (hF.measurable h.compl)]
  have he : F ⁻¹' (F '' closure E)ᶜ ∩ E = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr (fun x hx => hx.1 ⟨x,subset_closure hx.2,rfl⟩)
  rw [he,measure_empty,smul_zero]

def track (f : ℝ → ℂ) (x : ℝ) : ℝ × ℂ := (x,f x)
end Local

section Mass
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def SmallBalls (μ : Measure X) (d : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s < d → ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
    (μ (ball x r)).toReal ≤ r^s

def Exact (μ : Measure X) (d : ℝ) : Prop := ∀ᵐ z ∂μ, LocalRate μ z d

omit [BorelSpace X] in
private theorem open_ball_mass_eventually {μ : Measure X} {x : X} {s d : ℝ}
    (hd : Tendsto (fun r : ℝ => Real.log (μ (Metric.ball x r)).toReal / Real.log r)
      (𝓝[>] 0) (𝓝 d)) (hs : s < d) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (μ (Metric.ball x r)).toReal ≤ r ^ s := by
  filter_upwards [hd.eventually (eventually_gt_nhds hs), Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)]
    with r hr hr01
  by_cases hm : (μ (Metric.ball x r)).toReal = 0
  · rw [hm]
    exact Real.rpow_nonneg hr01.1.le _
  · have hpos := (ENNReal.toReal_nonneg (a := μ (Metric.ball x r))).lt_of_ne' hm
    apply (Real.log_le_log_iff hpos (Real.rpow_pos_of_pos hr01.1 _)).mp
    rw [Real.log_rpow hr01.1]
    exact ((lt_div_iff_of_neg (Real.log_neg hr01.1 hr01.2)).mp hr).le

omit [BorelSpace X] in
private theorem closed_ball_mass_of_open_bounds (μ : Measure X) [IsFiniteMeasure μ]
    (x : X) {s δ r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hrδ : r < δ)
    (hb : ∀ a ∈ Ioo 0 δ, (μ (Metric.ball x a)).toReal ≤ a ^ s) :
    μ (Metric.closedEBall x (ENNReal.ofReal r)) ≤ ENNReal.ofReal r ^ s := by
  rw [Metric.closedEBall_ofReal hr, ENNReal.ofReal_rpow_of_nonneg hr hs]
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Metric.closedBall x r))]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_tendsto_of_tendsto (f := fun _ : ℝ => (μ (Metric.closedBall x r)).toReal)
    (b := 𝓝[>] r) tendsto_const_nhds
    ((Real.continuous_rpow_const hs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT hrδ] with a ha
  exact (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (Metric.closedBall_subset_ball ha.1))).trans (hb a ⟨hr.trans_lt ha.1, ha.2⟩)

/-- For a finite Borel measure on a metric space, every set with positive outer mass
has Hausdorff dimension at least the exact dimension of the measure. -/
theorem SmallBalls.le_dimH {μ : Measure X} [IsFiniteMeasure μ] {d : ℝ}
    (hd : SmallBalls μ d) {G : Set X} (hG : μ G ≠ 0) : ENNReal.ofReal d ≤ dimH G := by
  by_contra! h
  obtain ⟨v, h₁, h₂⟩ := exists_between h
  lift v to ℝ≥0 using h₂.ne_top
  have hvd : (v : ℝ) < d := ENNReal.coe_lt_ofReal.mp h₂
  have hv : (v : ℝ≥0∞) ≤ dimH G := by
    let q : ℝ := 1/2
    have hq : 0 < q := by norm_num [q]
    have hq' : q < 1 := by norm_num [q]
    apply le_dimH_from_ae_eventual_mass μ hG v (fun n => ENNReal.ofReal (q^n))
      (fun n => ENNReal.ofReal_pos.mpr (pow_pos hq _))
    filter_upwards [hd v v.2 hvd] with x hh
    intro _
    obtain ⟨δ, hδ, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hq'
    refine ⟨n, ?_⟩
    intro R hR
    have hRfin := (hR.trans_lt ENNReal.ofReal_lt_top).ne
    have hR' : R.toReal < δ :=
      ((ENNReal.toReal_le_toReal hRfin ENNReal.ofReal_ne_top).mpr hR).trans_lt
        (by simpa only [ENNReal.toReal_ofReal (pow_pos hq n).le] using hn)
    have res := closed_ball_mass_of_open_bounds μ x v.2 ENNReal.toReal_nonneg hR'
      (fun a ha => hb ha)
    rwa [ENNReal.ofReal_toReal hRfin] at res
  exact (not_lt_of_ge hv) h₁


omit [BorelSpace X] in
theorem Exact.smallBalls {μ : Measure X} {d : ℝ} (h : Exact μ d) : SmallBalls μ d :=
  fun _ _ hs => h.mono (fun _ hx => open_ball_mass_eventually hx hs)

omit [BorelSpace X] in
theorem SmallBalls.exact [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]
    {d : ℝ} (hd : 0 < d) (lo : SmallBalls μ d) (up : ∀ᵐ x ∂μ, LocalUpper μ x d) :
    Exact μ d := by
  have all : ∀ᵐ x ∂μ, ∀ q : ℚ, 0 ≤ (q:ℝ) → (q:ℝ) < d →
      ∀ᶠ r : ℝ in 𝓝[>] 0, (μ (ball x r)).toReal ≤ r^(q:ℝ) := by
    apply ae_all_iff.mpr
    intro q
    by_cases h : 0 ≤ (q:ℝ) ∧ (q:ℝ) < d
    · exact (lo q h.1 h.2).mono fun _ hz _ _ => hz
    · exact .of_forall fun _ hq hq' => (h ⟨hq,hq'⟩).elim
  have sup : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  filter_upwards [all,up,sup] with x hx hu hs
  apply tendsto_order.mpr
  constructor
  · intro s h
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt h hd)
    filter_upwards [hx q (le_max_right _ _ |>.trans hq.le) hq',
      Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with r H hr
    apply lt_of_lt_of_le ((le_max_left _ _).trans_lt hq)
    apply (le_div_iff_of_neg (Real.log_neg hr.1 hr.2)).mpr
    have hm := (Measure.mem_support_iff_forall _).mp hs _ (ball_mem_nhds x hr.1)
    have hlog := Real.log_le_log (ENNReal.toReal_pos hm.ne' (measure_ne_top μ _)) H
    rwa [Real.log_rpow hr.1] at hlog
  · intro s h
    obtain ⟨t,ht,ht'⟩ := exists_between h
    exact (hu t ht).mono fun _ h' => h'.trans_lt ht'

theorem observed_image_mass {F : ℝ → X} (hF : Continuous F)
    {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    observed F E (F '' E) ≠ 0 := by
  have h := Measure.le_map_apply_image (μ := lengthLaw E) hF.measurable.aemeasurable E
  rw [lengthLaw,Measure.smul_apply,Measure.restrict_apply_self,smul_eq_mul,
    ENNReal.inv_mul_cancel hp (hE.measure_lt_top (μ := volume)).ne] at h
  exact ne_of_gt (zero_lt_one.trans_le h)

/-- Projection on time controls small balls independently of the vertical map. -/
theorem time_smallBalls {f : ℝ → ℂ} (hf : Continuous f) (E : Set ℝ) :
    SmallBalls (observed (track f) E) 1 := by
  intro s _ hs
  have ht : Continuous (track f) := continuous_id.prodMk hf
  let A := (volume E)⁻¹
  have lim := tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hs)
  apply Eventually.of_forall
  intro p
  filter_upwards [lim.eventually (eventually_ge_atTop (A.toReal * 2)),self_mem_nhdsWithin]
    with r h hr
  have hr0 : 0 < r := hr
  have sub : track f ⁻¹' ball p r ⊆ ball p.1 r := by
    intro x hx
    have h' := mem_ball.mp hx
    rw [Prod.dist_eq] at h'
    exact mem_ball.mpr (lt_of_le_of_lt (le_max_left _ _) h')
  have m : observed (track f) E (ball p r) ≤ A * ENNReal.ofReal (2*r) := by
    rw [observed,Measure.map_apply ht.measurable measurableSet_ball,
      lengthLaw,Measure.smul_apply,smul_eq_mul,← Real.volume_ball p.1 r]
    exact mul_le_mul_right (Measure.restrict_le_self _ |>.trans (measure_mono sub)) _
  by_cases ha : A = ∞
  · have ez : volume E = 0 := ENNReal.inv_eq_top.mp ha
    have z : volume.restrict E = 0 := Measure.restrict_eq_zero.mpr ez
    simp only [observed,lengthLaw,z,smul_zero,Measure.map_zero,Measure.coe_zero,
      Pi.zero_apply,ENNReal.toReal_zero]
    exact Real.rpow_nonneg hr0.le _
  have lt := ENNReal.mul_ne_top ha (ENNReal.ofReal_ne_top (r := 2*r))
  apply (ENNReal.toReal_mono lt m).trans
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),← mul_assoc]
  rw [Real.rpow_sub hr0,Real.rpow_one] at h
  exact (le_div_iff₀ hr0).mp h

end Mass

section Box
variable {X : Type*} [MetricSpace X]

def MeshCover (T : Set X) (r : ℝ) (n : ℕ) : Prop :=
  ∃ c : Fin n → Set X, T ⊆ ⋃ i, c i ∧ ∀ i, ediam (c i) ≤ ENNReal.ofReal r

def LowerBox (T : Set X) (d : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s < d → ∀ᶠ r : ℝ in 𝓝[>] 0,
    ∀ n : ℕ, MeshCover T r n → r ^ (-s) ≤ (n:ℝ)

def UpperBox (T : Set X) (d : ℝ) : Prop :=
  ∀ s : ℝ, d < s → ∀ᶠ r : ℝ in 𝓝[>] 0,
    ∃ n : ℕ, MeshCover T r n ∧ (n:ℝ) ≤ r ^ (-s)

def BoxDimension (T : Set X) (d : ℝ) : Prop := LowerBox T d ∧ UpperBox T d

theorem PowerCover.upperBox {T : Set X} {d : ℝ} (H : PowerCover T d) : UpperBox T d := by
  obtain ⟨K,hK,small⟩ := H.small
  intro s hs
  have lim := tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hs)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    lim.eventually (eventually_ge_atTop K)] with r hr h
  obtain ⟨ι,fi,c,hc,hd,hN⟩ := small _ hr.1 hr.2.le
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι,⟨fun i => c (e.symm i),?_,fun i => (hd _).le⟩,hN.trans ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hx)
    exact mem_iUnion.mpr ⟨e i,by simpa using hi⟩
  · apply (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hr.1.le (-d))).trans_eq
    rw [← Real.rpow_add hr.1,show d-s + -d = -s by ring]

/-- Every mesh cover at sufficiently small scales costs at least r^(-s)
whenever s is strictly below the Hausdorff dimension. -/
theorem lowerBox_of_dimH [MeasurableSpace X] [BorelSpace X] {T : Set X} {d : ℝ}
    (h : ENNReal.ofReal d ≤ dimH T) : LowerBox T d := by
  intro s hs hs'
  by_contra bad
  have freq : ∃ᶠ r : ℝ in 𝓝[>] 0, ∃ n : ℕ, MeshCover T r n ∧ (n:ℝ) < r^(-s) := by
    simpa only [not_forall, not_le,exists_prop] using (not_eventually.mp bad)
  obtain ⟨r,lim,H⟩ := exists_seq_forall_of_frequently freq
  choose n hn hc using H
  choose c cover diam using hn
  have zero : Tendsto (fun j => ENNReal.ofReal (r j)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (lim.mono_right nhdsWithin_le_nhds)
  have cost := Measure.hausdorffMeasure_le_liminf_sum s T _ zero c
    (.of_forall diam) (.of_forall cover)
  have finite : μH[s] T ≤ 1 := by
    apply cost.trans
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [lim.eventually self_mem_nhdsWithin] with j hj
    have hr : 0 < r j := hj
    calc
      _ ≤ Fintype.card (Fin (n j)) • ENNReal.ofReal (r j) ^ s := by
        apply (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
          ENNReal.rpow_le_rpow (diam j i) hs).trans_eq
        rw [Finset.card_univ]
      _ = ENNReal.ofReal ((n j:ℝ)*(r j)^s) := by
        rw [nsmul_eq_mul,Fintype.card_fin,ENNReal.ofReal_rpow_of_nonneg hr.le hs,
          ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
      _ ≤ 1 := by
        have h' := mul_le_mul_of_nonneg_right (hc j).le (Real.rpow_nonneg hr.le s)
        rw [← Real.rpow_add hr,neg_add_cancel,Real.rpow_zero] at h'
        simpa using ENNReal.ofReal_le_ofReal h'
  have bound : dimH T ≤ (NNReal.mk s hs : ℝ≥0∞) :=
    dimH_le_of_hausdorffMeasure_ne_top (finite.trans_lt ENNReal.one_lt_top).ne
  exact (not_lt_of_ge (h.trans bound)) (ENNReal.coe_lt_ofReal.mpr hs')

end Box

section Targets
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]

def Dimensions (F : ℝ → X) (E : Set ℝ) (d : ℝ) : Prop :=
  dimH (F '' E) = ENNReal.ofReal d ∧ BoxDimension (F '' E) d ∧ Exact (observed F E) d

theorem dimensions_of_mass {F : ℝ → X} {E : Set ℝ} {d : ℝ} (hd : 0 < d)
    (hF : Continuous F) (hE : Bornology.IsBounded E) (hp : volume E ≠ 0)
    (hu : dimH (F '' E) ≤ ENNReal.ofReal d) (bu : UpperBox (F '' E) d)
    (up : ∀ᵐ z ∂observed F E, LocalUpper (observed F E) z d)
    (small : SmallBalls (observed F E) d) : Dimensions F E d := by
  let := observed_probability hF hE hp
  have lower := small.le_dimH (observed_image_mass hF hE hp)
  exact ⟨le_antisymm hu lower, ⟨lowerBox_of_dimH lower,bu⟩,small.exact hd up⟩
end Targets

theorem UpperBox.dimH_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : Set X} {d : ℝ} (hd : 0 ≤ d) (H : UpperBox T d) : dimH T ≤ ENNReal.ofReal d := by
  by_contra! h
  obtain ⟨u,hu,hdu,hu'⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨s,hs,hs'⟩ := exists_between (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd |>.mp hdu)
  obtain ⟨t,ht,ht'⟩ := exists_between hs'
  have near : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨r,⟨hr,hr'⟩,⟨n,hc,hn⟩,lower⟩ :=
    (near.and ((H s hs).and (lowerBox_of_dimH hu'.le t (by linarith) ht'))).exists
  exact (Real.rpow_lt_rpow_of_exponent_gt hr hr' (neg_lt_neg ht)).not_ge
    ((lower n hc).trans hn)

section Comparison
theorem scaled_zero {A a : ℝ} (hA : 0 < A) (ha : 0 < a) :
    Tendsto (fun r : ℝ => A*r^a) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have H := ((Real.continuous_rpow_const ha.le).continuousAt (x := 0)).tendsto.const_mul A
    simpa [Real.zero_rpow ha.ne'] using
      (H.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos hA (Real.rpow_pos_of_pos (show 0 < r from hr) _)

theorem scale_zero {A : ℝ} (hA : 0 < A) :
    Tendsto (fun r : ℝ => A*r) (𝓝[>] 0) (𝓝[>] 0) := by
  simpa only [Real.rpow_one] using scaled_zero hA zero_lt_one

theorem absorb {s t : ℝ} (h : s < t) (C : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, C*r^t ≤ r^s := by
  filter_upwards [(tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr h)).eventually
    (eventually_ge_atTop C),self_mem_nhdsWithin] with r hr hp
  have h0 : 0 < r := hp
  rw [Real.rpow_sub h0] at hr
  exact (le_div_iff₀ (Real.rpow_pos_of_pos h0 _)).mp hr

end Comparison

theorem SmallBalls.pullback {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {d : ℝ} {F : X → Y}
    (hF : LocallyLipschitz F) (H : SmallBalls (μ.map F) d) : SmallBalls μ d := by
  intro s hs hs'
  obtain ⟨t,ht,ht'⟩ := exists_between hs'
  have mf := hF.continuous.measurable
  filter_upwards [ae_of_ae_map mf.aemeasurable (H t (hs.trans ht.le) ht')] with x hx
  obtain ⟨K,U,hU,hK⟩ := hF x
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp hU
  have K' : 0 < (K:ℝ)+1 := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ,(scale_zero K').eventually hx,absorb ht (((K:ℝ)+1)^t)]
    with r hr h h'
  have b : ball x r ⊆ F ⁻¹' ball (F x) (((K:ℝ)+1)*r) := by
    intro z hz
    have hz' := sub (ball_subset_ball hr.2.le hz)
    apply mem_ball.mpr
    apply (hK.dist_le_mul z hz' x (mem_of_mem_nhds hU)).trans_lt
    rw [add_mul,one_mul]
    exact (mul_le_mul_of_nonneg_left (mem_ball.mp hz).le K.2).trans_lt
      (lt_add_of_pos_right _ hr.1)
  have bd : μ (ball x r) ≤ (μ.map F) (ball (F x) (((K:ℝ)+1)*r)) := by
    rw [Measure.map_apply mf measurableSet_ball]
    exact measure_mono b
  apply (ENNReal.toReal_mono (measure_ne_top _ _) bd).trans
  apply h.trans
  rwa [Real.mul_rpow K'.le hr.1.le]

theorem graph_smallBalls_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : LocallyLipschitz g)
    {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) {s : ℝ}
    (H : SmallBalls (observed (track f) E) s) :
    SmallBalls (observed (track (f+g)) E) s := by
  have ht : Continuous (track (f+g)) := continuous_id.prodMk (hf.add hg.continuous)
  let := observed_probability ht hE hp
  let F (p : ℝ × ℂ) := (p.1,p.2 - g p.1)
  have h₁ : LipschitzWith 1 (Prod.fst : ℝ × ℂ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one,one_mul,Prod.dist_eq];exact le_max_left _ _
  have h₂ : LipschitzWith 1 (Prod.snd : ℝ × ℂ → ℂ) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one,one_mul,Prod.dist_eq];exact le_max_right _ _
  have L : LocallyLipschitz F := h₁.locallyLipschitz.prodMk
    (h₂.locallyLipschitz.sub (hg.comp h₁.locallyLipschitz))
  apply SmallBalls.pullback L
  rw [observed,Measure.map_map L.continuous.measurable ht.measurable,
    show F ∘ track (f+g) = track f by ext x <;> simp [F,track]]
  exact H


end RiemannCurve
