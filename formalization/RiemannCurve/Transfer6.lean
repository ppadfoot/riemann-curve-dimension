import RiemannCurve.Transfer5

/-! # The transfer, part 6: small balls for the scalar graph -/
noncomputable section
namespace RiemannCurve
open MeasureTheory Set Metric Filter Real Finset
open scoped ENNReal NNReal Topology

theorem preimage_ball_Fg (ℓ : ℂ →L[ℝ] ℝ) (g : ℝ → ℝ) (p : ℝ × ℝ) (r : ℝ) :
    Fg ℓ g ⁻¹' ball p r = {x | |x - p.1| < r ∧ |Fobs ℓ g x - p.2| < r} := by
  ext x
  simp only [Set.mem_preimage, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Fg, max_lt_iff, mem_setOf_eq]

/-- **Small balls for the graph of a good set.** -/
theorem smallBalls_good_graph (ℓ : ℂ →L[ℝ] ℝ) {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (C : Coding ℝ) {δ τ ε : ℝ} (hδ : 0 < δ) (hτ : τ ≤ δ / 3) (hτε : τ ≤ ε / 8) (hτ0 : 0 ≤ τ)
    (hε : 0 < ε) (hα : 0 ≤ chi - δ - ((∫ ω, Gπ C ℓ ω ∂mS) + 2 * ε) / 4) (l : ℕ) :
    SmallBalls (((volume.restrict U01).restrict (good C ℓ (∫ ω, Gπ C ℓ ω ∂mS) τ l)).map (Fg ℓ g))
      ((chi - δ - ((∫ ω, Gπ C ℓ ω ∂mS) + 2 * ε) / 4) / (3 * chi / 4 + δ)) := by
  set b := ∫ ω, Gπ C ℓ ω ∂mS
  have hχ := chi_pos
  have hb0 : 0 ≤ b := integral_nonneg fun ω => Gπ_nonneg C ℓ ω
  obtain ⟨N2, hN2⟩ := mass_graph ℓ hg C hδ hτ hτε hτ0 hε
  have hFm : Measurable (Fg ℓ g) := (continuous_Fg ℓ hg.continuous).measurable
  have : IsFiniteMeasure (volume.restrict U01) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, U01, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have hfin : ∀ (p : ℝ × ℝ) (r : ℝ), (((volume.restrict U01).restrict
      (good C ℓ b τ l)).map (Fg ℓ g)) (ball p r) ≠ ⊤ := fun p r => measure_ne_top _ _
  have hrad : ∀ N : ℕ, max N2 (4 * l + 4) ≤ N → ∀ p : ℝ × ℝ, ((((volume.restrict U01).restrict
      (good C ℓ b τ l)).map (Fg ℓ g)) (ball p (exp (-((3 * chi / 4 + δ) * N))))).toReal ≤
        (2 * exp (b + 2 * ε)) * exp (-((chi - δ - (b + 2 * ε) / 4) * N)) := by
    intro N hN p
    have hlm : l ≤ mdep N := by have := le_of_max_le_right hN; unfold mdep; omega
    rw [Measure.map_apply hFm measurableSet_ball, Measure.restrict_apply (hFm measurableSet_ball),
      Measure.restrict_apply ((hFm measurableSet_ball).inter (measurableSet_good _ _ _ _ _)),
      preimage_ball_Fg]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (measure_mono ?_).trans ((hN2 N (le_of_max_le_left hN) l hlm p.1 p.2).trans
      (ENNReal.ofReal_le_ofReal ?_))
    · intro x hx; exact ⟨hx.1.2, hx.1.1⟩
    · have h1 := sub_mdep_le N
      have h2 : ((N - mdep N : ℕ) : ℝ) * (b + 2 * ε) ≤ (N / 4 + 1) * (b + 2 * ε) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      rw [mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num)
      nlinarith
  obtain ⟨Cc, r0, hr0, hunif⟩ := uniform_of_radii (ν := ((volume.restrict U01).restrict
      (good C ℓ b τ l)).map (Fg ℓ g)) (by positivity : 0 < 3 * chi / 4 + δ) hα (by positivity) hrad hfin
  exact smallBalls_of_uniform hr0 hunif

/-- **Small balls for the scalar graph**, exponent `5/4`. -/
theorem smallBalls_graph (ℓ : ℂ →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) :
    SmallBalls ((volume.restrict U01).map (Fg ℓ g)) (5 / 4) := by
  intro s hs0 hs
  have hχ := chi_pos
  set δ := chi * (15 / 16 - 3 * s / 4) / (2 * (7 / 4 + s))
  have hδ : 0 < δ := by
    have : 0 < 15 / 16 - 3 * s / 4 := by linarith
    positivity
  obtain ⟨K, η, g', hη0, hη2, hgc, hcost⟩ := exists_coding_one ℓ hℓ hδ
  set C := codingD K hη0 hη2 g' hgc
  have hb : ∫ ω, Gπ C ℓ ω ∂mS ≤ chi / 4 + δ := hcost
  have hb0 : 0 ≤ ∫ ω, Gπ C ℓ ω ∂mS := integral_nonneg fun ω => Gπ_nonneg C ℓ ω
  have hkey : chi * (15 / 16) - 7 * δ / 4 - s * (3 * chi / 4 + δ) = chi * (15 / 16 - 3 * s / 4) / 2 := by
    simp only [δ]; field_simp; ring
  have hpos : 0 < chi * (15 / 16 - 3 * s / 4) := mul_pos hχ (by linarith)
  have hα : 0 ≤ chi - δ - ((∫ ω, Gπ C ℓ ω ∂mS) + 2 * δ) / 4 := by nlinarith
  have hlt : s < (chi - δ - ((∫ ω, Gπ C ℓ ω ∂mS) + 2 * δ) / 4) / (3 * chi / 4 + δ) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  set τ := min (δ / 3) (δ / 8)
  have hτ0 : 0 < τ := lt_min (by positivity) (by positivity)
  have : IsFiniteMeasure (volume.restrict U01) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, U01, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have H := smallBalls_of_exhaust (continuous_Fg ℓ hg.continuous).measurable
    (fun l => measurableSet_good C ℓ _ τ l) (good_cover C ℓ hτ0)
    (fun l => smallBalls_good_graph ℓ hg C hδ (min_le_left _ _) (min_le_right _ _) hτ0.le hδ hα l)
  exact H s hs0 hlt

end RiemannCurve
