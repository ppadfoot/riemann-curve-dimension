import RiemannCurve.Noise12

/-! # The noise estimate, part 13: Proposition 4.1

`E[χ(y) MᵀCM] → 0` as `r → 0` for every cutoff `χ` (`tendsto_T0`), and under almost sure
positive definiteness of `C` the Fisher information of the conditional laws tends to zero on
average (`fis_tendsto_zero`). -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 1000000 in
/-- **Proposition 4.1, localized**: `E[χ(y) MᵀCM] → 0` as `r → 0`. -/
theorem tendsto_T0 (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) {α : ℝ} (χ : Cutoff α) :
    Tendsto (fun r => ∫ q, χ.χ q.1.2.2 * ∑ i, ∑ j, Cv P bs i j q.1 * ⟪Mq P r q, bs i⟫ *
      ⟪Mq P r q, bs j⟫ ∂(nuR E r)) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hB1 := BG_nonneg P 1
  have hW := cWd_nonneg P
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  set c3 := (1 + BG P 1) / 2 * n * cWd P + n * n * (4 * cWd P) / 2
  have hc3 : 0 ≤ c3 := by positivity
  set t := 4 * (c3 + 1) / δ
  have ht : 0 < t := by positivity
  have hc3t : c3 / t < δ / 4 := by
    simp only [t]
    rw [div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set X := 2 * (1 + BG P 1) * n + 2 * n * n
  have hX : 0 ≤ X := by positivity
  set η := δ / (4 * t * (X + 1))
  have hη : 0 < η := by positivity
  have htηX : t * η * X < δ / 4 := by
    simp only [η]
    rw [show t * (δ / (4 * t * (X + 1))) * X = δ / 4 * (X / (X + 1)) by field_simp]
    have : X / (X + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    nlinarith
  -- approximations
  choose g hgc hgs hgb hge using fun i => exists_smooth_sigV P (stronglyMeasurable_μc P bs i)
    (ae_abs_μc_le P bs i) hη
  choose B hBc hBs hBb hBe using fun ij : ι × ι => exists_smooth_sigV P
    (stronglyMeasurable_ccov (μ := mS) (m := sigV P) (Gc P bs ij.1) (Gc P bs ij.2))
    (ae_abs_Cc_le P bs ij.1 ij.2) hη
  set B' : ι → ι → St → ℝ × E → ℝ := fun i j => B (i, j)
  obtain ⟨Bb, hBb'⟩ := exists_bound_bv bs hgc hgs
  have hBb0 : 0 ≤ Bb := (norm_nonneg _).trans (hBb' ⟨.three, false, 0⟩ 0 0).1
  have hC'0 : 0 ≤ χ.C' := (abs_nonneg _).trans (χ.bound' 0)
  set cR := ((χ.C' + 2) * (BG P 1 + Bb) + (BG P 2 + Bb))
  have hcR : 0 ≤ cR := by have := BG_nonneg P 2; positivity
  have hgm : ∀ i k, Measurable (g i k) := fun i k => (hgc i k).continuous.measurable
  have hBm : ∀ i j k, Measurable (B' i j k) := fun i j k => (hBc (i, j) k).continuous.measurable
  -- zero-noise limits
  have hzg : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∫ q, (g i q.1.1 (q.1.2.2, Qn P q) - g i q.1.1 (q.1.2.2, obsV P q.1)) ^ 2 ∂(nuR E r) < η := fun i =>
    (tendsto_order.1 (tendsto_nuR_sq P (φ := g i) (hgm i)
      (fun k y => (hgc i k).continuous.comp (Continuous.prodMk_right y)) (hgb i))).2 η hη
  have hzB : ∀ i j, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∫ q, (B' i j q.1.1 (q.1.2.2, Qn P q) - B' i j q.1.1 (q.1.2.2, obsV P q.1)) ^ 2 ∂(nuR E r) < η :=
    fun i j => (tendsto_order.1 (tendsto_nuR_sq P (φ := B' i j) (hBm i j)
      (fun k y => (hBc (i, j) k).continuous.comp (Continuous.prodMk_right y)) (hBb (i, j)))).2 η hη
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r ≤ 1 ∧ r * (cR * cWd P) < δ / 4 := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), r < min 1 (δ / 4 / (cR * cWd P + 1)) :=
      Iio_mem_nhds (lt_min one_pos (by positivity))
    filter_upwards [h1, nhdsWithin_le_nhds h2] with r hr hr'
    refine ⟨hr, (lt_of_lt_of_le hr' (min_le_left _ _)).le, ?_⟩
    have h3 : r < δ / 4 / (cR * cWd P + 1) := lt_of_lt_of_le hr' (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h3
    nlinarith [mul_nonneg hcR hW]
  filter_upwards [hsmall, eventually_all.2 hzg, eventually_all.2 fun i => eventually_all.2 (hzB i)]
    with r ⟨hr, hr1, hrc⟩ hzg' hzB'
  rw [Real.dist_eq, sub_zero]
  have hKB : 0 ≤ (2 * BG P 1) ^ 2 + 1 := by positivity
  have hbound := T0_bound P bs hr hr1 χ hgc hgs (Kg := BG P 1 + 1) hgb hBb' (B := B') hBm hKB
    (fun i j => hBb (i, j)) ht
  have he : ∀ i, ∫ q, (μc P bs i q.1 - g i q.1.1 (q.1.2.2, Qn P q)) ^ 2 ∂(nuR E r) ≤ 4 * η := fun i => by
    have h := sq_err_nuR P hr (measurable_μc P bs i) (ae_abs_μc_le P bs i) (hgm i) (hgb i)
    linarith [hge i, hzg' i]
  have hec : ∀ i j, ∫ q, (Cv P bs i j q.1 - B' i j q.1.1 (q.1.2.2, Qn P q)) ^ 2 ∂(nuR E r) ≤ 4 * η :=
    fun i j => by
      have h := sq_err_nuR P hr (measurable_Cc P bs i j) (ae_abs_Cc_le P bs i j) (hBm i j) (hBb (i, j))
      have h2 : ∫ ω, (Cv P bs i j ω - B' i j ω.1 (ω.2.2, obsV P ω)) ^ 2 ∂mS ≤ η := hBe (i, j)
      linarith [hzB' i j]
  have s1 : ∑ i, (t * ∫ q, (μc P bs i q.1 - g i q.1.1 (q.1.2.2, Qn P q)) ^ 2 ∂(nuR E r) + cWd P / t) ≤
      n * (t * (4 * η) + cWd P / t) := by
    calc _ ≤ ∑ _i : ι, (t * (4 * η) + cWd P / t) := Finset.sum_le_sum fun i _ => by
          have := mul_le_mul_of_nonneg_left (he i) ht.le; linarith
      _ = n * (t * (4 * η) + cWd P / t) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have s2 : ∑ i, ∑ j, (t * ∫ q, (Cv P bs i j q.1 - B' i j q.1.1 (q.1.2.2, Qn P q)) ^ 2 ∂(nuR E r) +
      4 * cWd P / t) / 2 ≤ n * (n * ((t * (4 * η) + 4 * cWd P / t) / 2)) := by
    calc _ ≤ ∑ _i : ι, ∑ _j : ι, (t * (4 * η) + 4 * cWd P / t) / 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            have := mul_le_mul_of_nonneg_left (hec i j) ht.le; linarith
      _ = n * (n * ((t * (4 * η) + 4 * cWd P / t) / 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
  have e3 : (1 + BG P 1) / 2 * (n * (t * (4 * η) + cWd P / t)) + n * (n * ((t * (4 * η) + 4 * cWd P / t) / 2))
      = t * η * X + c3 / t := by
    simp only [X, c3]; field_simp; ring
  have hfin : r * (cR * cWd P) + (1 + BG P 1) / 2 * (n * (t * (4 * η) + cWd P / t)) +
      n * (n * ((t * (4 * η) + 4 * cWd P / t) / 2)) < δ := by
    rw [add_assoc, e3]; linarith
  have := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ (1 + BG P 1) / 2)
  linarith

/-- Integrability of `χ MᵀCM` under the noisy law. -/
theorem integrable_T0 (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) {r : ℝ} (hr : 0 < r)
    {α : ℝ} (χ : Cutoff α) :
    Integrable (fun q => χ.χ q.1.2.2 * ∑ i, ∑ j, Cv P bs i j q.1 * ⟪Mq P r q, bs i⟫ *
      ⟪Mq P r q, bs j⟫) (nuR E r) := by
  have hm : Measurable fun q : Om × E => χ.χ q.1.2.2 * ∑ i, ∑ j, Cv P bs i j q.1 * ⟪Mq P r q, bs i⟫ *
      ⟪Mq P r q, bs j⟫ := by
    refine (χ.measurable.comp measurable_fst.snd.snd).mul (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => ?_)
    exact (((measurable_Cc P bs i j).comp measurable_fst).mul
      (Measurable.inner (𝕜 := ℝ) (measurable_Mq P r) measurable_const)).mul
      (Measurable.inner (𝕜 := ℝ) (measurable_Mq P r) measurable_const)
  refine ((Mq2_bound P hr).1.const_mul ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) *
    (2 * BG P 1) ^ 2))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_noise_facts P bs r] with q hq
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (χ.bound _)).trans ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |∑ j, Cv P bs i j q.1 * ⟪Mq P r q, bs i⟫ * ⟪Mq P r q, bs j⟫|
      ≤ ∑ _i : ι, (Fintype.card ι : ℝ) * ((2 * BG P 1) ^ 2 * ‖Mq P r q‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j, |Cv P bs i j q.1 * ⟪Mq P r q, bs i⟫ * ⟪Mq P r q, bs j⟫|
            ≤ ∑ _j : ι, (2 * BG P 1) ^ 2 * ‖Mq P r q‖ ^ 2 := Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_mul, show ‖Mq P r q‖ ^ 2 = ‖Mq P r q‖ * ‖Mq P r q‖ from sq _, ← mul_assoc]
              exact mul_le_mul (mul_le_mul (hq.2.2 i j) (abs_inner_bs_le bs _ i) (abs_nonneg _)
                (by positivity)) (abs_inner_bs_le bs _ j) (abs_nonneg _) (by positivity)
          _ = (Fintype.card ι : ℝ) * ((2 * BG P 1) ^ 2 * ‖Mq P r q‖ ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (2 * BG P 1) ^ 2) * ‖Mq P r q‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The mass outside the cutoff region tends to zero. -/
theorem tendsto_one_sub_chiF :
    Tendsto (fun α => ∫ ω, (1 - chiF α ω.2.2) ∂mS) (𝓝[>] 0) (𝓝 0) := by
  have key := tendsto_integral_filter_of_dominated_convergence (μ := mS) (l := 𝓝[>] (0 : ℝ))
    (F := fun α ω => 1 - chiF α ω.2.2) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) ?_ ?_
    (integrable_const _) ?_
  · simpa using key
  · refine Eventually.of_forall fun α => ?_
    exact (measurable_const.sub ((contDiff_chiF α).continuous.measurable.comp
      measurable_snd.snd)).aestronglyMeasurable
  · refine Eventually.of_forall fun α => Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [abs_chiF_le α ω.2.2, le_abs_self (chiF α ω.2.2)])]
    linarith [chiF_nonneg α ω.2.2]
  · filter_upwards [ae_U01] with ω hω
    have hy := hω.2
    have h : ∀ᶠ α in 𝓝[>] (0 : ℝ), 1 - chiF α ω.2.2 = 0 := by
      have h1 : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < α := self_mem_nhdsWithin
      have h2 : ∀ᶠ α in 𝓝 (0 : ℝ), α < min (ω.2.2 / 2) ((1 - ω.2.2) / 2) :=
        Iio_mem_nhds (lt_min (by linarith [hy.1]) (by linarith [hy.2]))
      filter_upwards [h1, nhdsWithin_le_nhds h2] with α hα hα'
      have a1 : α < ω.2.2 / 2 := lt_of_lt_of_le hα' (min_le_left _ _)
      have a2 : α < (1 - ω.2.2) / 2 := lt_of_lt_of_le hα' (min_le_right _ _)
      rw [chiF_eq_one hα ⟨by linarith, by linarith⟩, sub_self]
    exact tendsto_const_nhds.congr' (h.mono fun α hα => hα.symm)

/-- The defect weight `max(0, 1 - λ/u)` has small mean for small `u` when `λ > 0` a.s. -/
theorem tendsto_defect {lam : Om → ℝ} (hm : Measurable lam) (hpos : ∀ᵐ ω ∂mS, 0 < lam ω) :
    Tendsto (fun u => ∫ ω, max 0 (1 - lam ω / u) ∂mS) (𝓝[>] 0) (𝓝 0) := by
  have key := tendsto_integral_filter_of_dominated_convergence (μ := mS) (l := 𝓝[>] (0 : ℝ))
    (F := fun u ω => max 0 (1 - lam ω / u)) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) ?_ ?_
    (integrable_const _) ?_
  · simpa using key
  · refine Eventually.of_forall fun u => ?_
    exact (measurable_const.max (measurable_const.sub (hm.div_const u))).aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall fun u (hu : 0 < u) => ?_
    filter_upwards [hpos] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [div_pos hω hu])
  · filter_upwards [hpos] with ω hω
    have h : ∀ᶠ u in 𝓝[>] (0 : ℝ), max 0 (1 - lam ω / u) = 0 := by
      have h1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
      have h2 : ∀ᶠ u in 𝓝 (0 : ℝ), u < lam ω := Iio_mem_nhds hω
      filter_upwards [h1, nhdsWithin_le_nhds h2] with u hu hu'
      refine max_eq_left ?_
      rw [sub_nonpos, le_div_iff₀ hu, one_mul]; exact hu'.le
    exact tendsto_const_nhds.congr' (h.mono fun u hu => hu.symm)

set_option maxHeartbeats 1000000 in
/-- **Proposition 4.1**: if the conditional covariance matrix `C` of the tangent observation is
positive definite almost surely, the Fisher information of the conditional laws of the
observation tends to zero on average: `E[fis(ν_s, ρ)] → 0` as `ρ → 0`. -/
theorem fis_tendsto_zero (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) {lam : Om → ℝ}
    (hlm : Measurable lam)
    (hlam : ∀ᵐ ω ∂mS, 0 < lam ω ∧ ∀ v : E, lam ω * ‖v‖ ^ 2 ≤
      ∑ i, ∑ j, Cv P bs i j ω * ⟪v, bs i⟫ * ⟪v, bs j⟫) :
    Tendsto (fun ρ => ∫ ω, FisS P ρ ω ∂mS) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set d : ℝ := (finrank ℝ E : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hg4 := gmom_nonneg (E := E) 4
  -- the cutoff
  have hα : ∀ᶠ α in 𝓝[>] (0 : ℝ), (0 < α ∧ α < 1 / 4) ∧ d * ∫ ω, (1 - chiF α ω.2.2) ∂mS < ε / 4 := by
    have h1 : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < α := self_mem_nhdsWithin
    have h2 : ∀ᶠ α in 𝓝 (0 : ℝ), α < 1 / 4 := Iio_mem_nhds (by norm_num)
    have h3 := (tendsto_order.1 tendsto_one_sub_chiF).2 (ε / 4 / (d + 1)) (by positivity)
    filter_upwards [h1, nhdsWithin_le_nhds h2, h3] with α a1 a2 a3
    refine ⟨⟨a1, a2⟩, ?_⟩
    have a4 : 0 ≤ ∫ ω, (1 - chiF α ω.2.2) ∂mS :=
      integral_nonneg fun ω => sub_nonneg.2 ((le_abs_self _).trans (abs_chiF_le α _))
    rw [lt_div_iff₀ (by positivity)] at a3
    nlinarith
  obtain ⟨α, ⟨hα0, hα1⟩, hαε⟩ := hα.exists
  set χ := mkCutoff hα0 (by linarith : α < 1 / 2)
  have hχ : ∀ y, χ.χ y = chiF α y := fun y => rfl
  -- the defect weight
  set s := ε / (4 * (gmom E 4 + 1))
  have hs : 0 < s := by positivity
  have hsg : s * gmom E 4 / 2 < ε / 8 := by
    simp only [s]
    rw [div_mul_eq_mul_div, div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hpos : ∀ᵐ ω ∂mS, 0 < lam ω := hlam.mono fun ω h => h.1
  obtain ⟨u, hu0, huε⟩ : ∃ u, 0 < u ∧ (∫ ω, max 0 (1 - lam ω / u) ∂mS) / (2 * s) < ε / 8 := by
    have h1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
    have h2 := (tendsto_order.1 (tendsto_defect hlm hpos)).2 (ε / 8 * (2 * s)) (by positivity)
    obtain ⟨u, a1, a2⟩ := (h1.and h2).exists
    exact ⟨u, a1, by rw [div_lt_iff₀ (by positivity)]; exact a2⟩
  set h : Om → ℝ := fun ω => max 0 (1 - lam ω / u)
  have hh0 : ∀ ω, 0 ≤ h ω := fun ω => le_max_left _ _
  have hhm : Measurable h := measurable_const.max (measurable_const.sub (hlm.div_const u))
  -- the localized noise estimate
  have hT := (tendsto_order.1 (tendsto_T0 P bs χ)).2 (u * (ε / 4)) (by positivity)
  have hpos' : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ := self_mem_nhdsWithin
  filter_upwards [hT, hpos'] with ρ hT' hρ
  have := nuR_prob (E := E) hρ
  have := gaussM_prob (E := E) hρ
  set M := Mq P ρ
  set T0 := ∫ q, χ.χ q.1.2.2 * ∑ i, ∑ j, Cv P bs i j q.1 * ⟪M q, bs i⟫ * ⟪M q, bs j⟫ ∂(nuR E ρ)
  have hFis0 : 0 ≤ ∫ ω, FisS P ρ ω ∂mS := integral_nonneg fun ω => FisS_nonneg P hρ ω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hFis0, ← integral_Mq2 P hρ]
  obtain ⟨iM2, -⟩ := Mq2_bound P hρ
  obtain ⟨iM4, bM4⟩ := Mq4_bound P hρ
  have iT := integrable_T0 P bs hρ χ
  have iχM : Integrable (fun q => χ.χ q.1.2.2 * ‖M q‖ ^ 2) (nuR E ρ) :=
    iM2.bdd_mul (c := 1) (χ.measurable.comp measurable_fst.snd.snd).aestronglyMeasurable
      (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact χ.bound _)
  have iχM' : Integrable (fun q => (1 - χ.χ q.1.2.2) * ‖M q‖ ^ 2) (nuR E ρ) :=
    iM2.bdd_mul (c := 2) ((measurable_const.sub (χ.measurable.comp measurable_fst.snd.snd)).aestronglyMeasurable)
      (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by rw [abs_one]; linarith [χ.bound q.1.2.2]))
  have hposq := (Measure.quasiMeasurePreserving_fst (μ := mS) (ν := gaussM E ρ)).ae hpos
  have ih : Integrable (fun q : Om × E => h q.1) (nuR E ρ) := by
    refine Integrable.of_bound (hhm.comp measurable_fst).aestronglyMeasurable 1 ?_
    filter_upwards [hposq] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (hh0 _)]
    exact max_le zero_le_one (by linarith [div_pos hq hu0])
  -- split along the cutoff
  have hsplit : ∫ q, ‖M q‖ ^ 2 ∂(nuR E ρ) = ∫ q, χ.χ q.1.2.2 * ‖M q‖ ^ 2 ∂(nuR E ρ) +
      ∫ q, (1 - χ.χ q.1.2.2) * ‖M q‖ ^ 2 ∂(nuR E ρ) := by
    rw [← integral_add iχM iχM']; congr 1; funext q; ring
  -- the part outside the cutoff region
  have hout : ∫ q, (1 - χ.χ q.1.2.2) * ‖M q‖ ^ 2 ∂(nuR E ρ) < ε / 4 := by
    have hw : Measurable fun y => 1 - χ.χ y := measurable_const.sub χ.measurable
    have hw0 : ∀ y, 0 ≤ 1 - χ.χ y := fun y => by rw [hχ]; linarith [abs_chiF_le α y, le_abs_self (chiF α y)]
    rw [integral_wMq2 P hρ hw hw0]
    calc ∫ ω, (1 - χ.χ ω.2.2) * FisS P ρ ω ∂mS ≤ ∫ ω, d * (1 - chiF α ω.2.2) ∂mS := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_nonneg (hw0 _) (FisS_nonneg P hρ ω))
            ((integrable_const 1).sub (Integrable.of_bound
              ((contDiff_chiF α).continuous.measurable.comp measurable_snd.snd).aestronglyMeasurable 1
              (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_chiF_le α _)) |>.const_mul d)
            (Eventually.of_forall fun ω => ?_)
          dsimp only
          rw [← hχ, mul_comm d]
          exact mul_le_mul_of_nonneg_left (FisS_le P hρ ω) (hw0 _)
      _ = d * ∫ ω, (1 - chiF α ω.2.2) ∂mS := integral_const_mul _ _
      _ < ε / 4 := hαε
  -- the part inside the cutoff region
  have hlamq : ∀ᵐ q ∂(nuR E ρ), 0 < lam q.1 ∧ ∀ v : E, lam q.1 * ‖v‖ ^ 2 ≤
      ∑ i, ∑ j, Cv P bs i j q.1 * ⟪v, bs i⟫ * ⟪v, bs j⟫ :=
    (Measure.quasiMeasurePreserving_fst (μ := mS) (ν := gaussM E ρ)).ae hlam
  have hin : ∫ q, χ.χ q.1.2.2 * ‖M q‖ ^ 2 ∂(nuR E ρ) ≤
      T0 / u + (s * gmom E 4 + (∫ ω, h ω ∂mS) / s) / 2 := by
    have iR : Integrable (fun q => (χ.χ q.1.2.2 * ∑ i, ∑ j, Cv P bs i j q.1 * ⟪M q, bs i⟫ * ⟪M q, bs j⟫) / u +
        (s * ‖M q‖ ^ 4 + h q.1 / s) / 2) (nuR E ρ) :=
      (iT.div_const u).add (((iM4.const_mul s).add (ih.div_const s)).div_const 2)
    calc ∫ q, χ.χ q.1.2.2 * ‖M q‖ ^ 2 ∂(nuR E ρ)
        ≤ ∫ q, ((χ.χ q.1.2.2 * ∑ i, ∑ j, Cv P bs i j q.1 * ⟪M q, bs i⟫ * ⟪M q, bs j⟫) / u +
            (s * ‖M q‖ ^ 4 + h q.1 / s) / 2) ∂(nuR E ρ) := by
          refine integral_mono_ae iχM iR ?_
          filter_upwards [hlamq] with q hq
          set S := ∑ i, ∑ j, Cv P bs i j q.1 * ⟪M q, bs i⟫ * ⟪M q, bs j⟫
          have hS := hq.2 (M q)
          have hl := hq.1
          have hχ0 : 0 ≤ χ.χ q.1.2.2 := by rw [hχ]; exact chiF_nonneg α _
          have hχ1 : χ.χ q.1.2.2 ≤ 1 := (le_abs_self _).trans (χ.bound _)
          have hm2 : 0 ≤ ‖M q‖ ^ 2 := sq_nonneg _
          -- `‖M‖² ≤ S/u + h ‖M‖²`
          have k1 : ‖M q‖ ^ 2 ≤ S / u + h q.1 * ‖M q‖ ^ 2 := by
            have hle : 1 - lam q.1 / u ≤ h q.1 := le_max_right _ _
            have e : ‖M q‖ ^ 2 = lam q.1 * ‖M q‖ ^ 2 / u + (1 - lam q.1 / u) * ‖M q‖ ^ 2 := by
              field_simp; ring
            calc ‖M q‖ ^ 2 = lam q.1 * ‖M q‖ ^ 2 / u + (1 - lam q.1 / u) * ‖M q‖ ^ 2 := e
              _ ≤ S / u + h q.1 * ‖M q‖ ^ 2 :=
                add_le_add (div_le_div_of_nonneg_right hS hu0.le) (mul_le_mul_of_nonneg_right hle hm2)
          have hS0 : 0 ≤ S := le_trans (mul_nonneg hl.le hm2) hS
          have hh1 : h q.1 ≤ 1 := max_le zero_le_one (by linarith [div_pos hl hu0])
          have k2 : h q.1 * ‖M q‖ ^ 2 ≤ (s * ‖M q‖ ^ 4 + h q.1 / s) / 2 := by
            have := amgm hs (‖M q‖ ^ 2) (h q.1)
            have hh2 : h q.1 ^ 2 / s ≤ h q.1 / s :=
              div_le_div_of_nonneg_right (by nlinarith [hh0 q.1]) hs.le
            have e4 : (‖M q‖ ^ 2) ^ 2 = ‖M q‖ ^ 4 := by ring
            rw [e4] at this; linarith
          calc χ.χ q.1.2.2 * ‖M q‖ ^ 2 ≤ χ.χ q.1.2.2 * (S / u + h q.1 * ‖M q‖ ^ 2) :=
                mul_le_mul_of_nonneg_left k1 hχ0
            _ = χ.χ q.1.2.2 * S / u + χ.χ q.1.2.2 * (h q.1 * ‖M q‖ ^ 2) := by ring
            _ ≤ χ.χ q.1.2.2 * S / u + (s * ‖M q‖ ^ 4 + h q.1 / s) / 2 := by
                refine add_le_add le_rfl ((mul_le_of_le_one_left (mul_nonneg (hh0 _) hm2) hχ1).trans k2)
      _ = T0 / u + (s * ∫ q, ‖M q‖ ^ 4 ∂(nuR E ρ) + (∫ ω, h ω ∂mS) / s) / 2 := by
          rw [integral_add (f := fun q => (χ.χ q.1.2.2 * ∑ i, ∑ j, Cv P bs i j q.1 * ⟪M q, bs i⟫ *
              ⟪M q, bs j⟫) / u) (g := fun q => (s * ‖M q‖ ^ 4 + h q.1 / s) / 2) (iT.div_const u)
              (((iM4.const_mul s).add (ih.div_const s)).div_const 2),
            integral_div, integral_div, integral_add (f := fun q => s * ‖M q‖ ^ 4) (g := fun q => h q.1 / s)
              (iM4.const_mul s) (ih.div_const s), integral_const_mul, integral_div]
          congr 3
          unfold nuR
          rw [integral_fun_fst (fun ω : Om => h ω), probReal_univ, one_smul]
      _ ≤ T0 / u + (s * gmom E 4 + (∫ ω, h ω ∂mS) / s) / 2 := by
          gcongr
  have hT0 : T0 / u < ε / 4 := by
    rw [div_lt_iff₀ hu0]; linarith [hT']
  have hhs : (∫ ω, h ω ∂mS) / s / 2 < ε / 8 := by
    rw [div_div, mul_comm s 2]; exact huε
  rw [hsplit]
  linarith

end RiemannCurve
