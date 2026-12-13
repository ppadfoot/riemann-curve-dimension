import RiemannCurve.Upper

/-! Theorem A from the two analytic inputs that are not formalized here:
the lower small-ball estimates (§§3–6 of the paper) and the vanishing of the
critical Hausdorff measures (§8). Everything else is proved. -/
noncomputable section
namespace RiemannCurve
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

/-- Lower input (Propositions of §§3–6): small balls for the image measure and for the
scalar graph measure. -/
def LowerInput : Prop :=
  ∀ (E : Set ℝ), Bornology.IsBounded E → MeasurableSet E → volume E ≠ 0 →
  ∀ (g : ℝ → ℂ) (K : ℝ≥0), LipschitzWith K g → ∀ v : ℂ →ₗ[ℝ] ℝ, v ≠ 0 →
    SmallBalls (observed (curve + g) E) (4/3) ∧
      SmallBalls (observed (scalarTrack v (curve + g)) E) (5/4)

/-- Critical input (§8): the critical Hausdorff measures vanish. -/
def CriticalInput : Prop :=
  ∀ (E : Set ℝ), Bornology.IsBounded E → MeasurableSet E → volume E ≠ 0 →
  ∀ (g : ℝ → ℂ) (K : ℝ≥0), LipschitzWith K g → ∀ v : ℂ →ₗ[ℝ] ℝ, v ≠ 0 →
    μH[4/3] ((curve + g) '' E) = 0 ∧ μH[4/3] (spaceGraph (curve + g) E) = 0 ∧
      μH[5/4] (scalarTrack v (curve + g) '' E) = 0

/-- Small balls pass from the image measure to the graph measure. -/
theorem graph_smallBalls_of_image {f : ℝ → ℂ} (hf : Continuous f) {E : Set ℝ}
    (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) {s : ℝ}
    (H : SmallBalls (observed f E) s) : SmallBalls (observed (track f) E) s := by
  have ht : Continuous (track f) := continuous_id.prodMk hf
  let := observed_probability ht hE hp
  have L : LocallyLipschitz (Prod.snd : ℝ × ℂ → ℂ) :=
    (LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, Prod.dist_eq]; exact le_max_right _ _).locallyLipschitz
  apply SmallBalls.pullback L
  rw [observed, Measure.map_map L.continuous.measurable ht.measurable]
  exact H

theorem theoremA_of_inputs (hL : LowerInput) (hC : CriticalInput) : TheoremA := by
  intro E hE hm hp g K hg v hv
  have hf : Continuous (curve + g) := continuous_curve.add hg.continuous
  have ht : Continuous (track (curve + g)) := continuous_id.prodMk hf
  have hs : Continuous (scalarTrack v (curve + g)) := continuous_scalarTrack v hf
  obtain ⟨L1, L2⟩ := hL E hE hm hp g K hg v hv
  obtain ⟨⟨i1, i2, i3⟩, ⟨g1, g2, g3⟩, ⟨s1, s2, s3⟩⟩ := upper_bounds E hE hp g K hg v
  have DI := dimensions_of_mass (by norm_num) hf hE hp i1 i2 i3 L1
  have DG := dimensions_of_mass (by norm_num) ht hE hp g1 g2 g3
    (graph_smallBalls_of_image hf hE hp L1)
  have DS := dimensions_of_mass (by norm_num) hs hE hp s1 s2 s3 L2
  refine ⟨⟨DI, DG, DS⟩, ⟨packing_of (by norm_num) DI.1 i2, ?_,
    packing_of (by norm_num) DS.1 s2⟩, hC E hE hm hp g K hg v hv⟩
  exact packing_of (by norm_num) DG.1 g2

end RiemannCurve
