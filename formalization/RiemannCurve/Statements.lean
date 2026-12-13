import RiemannCurve.Curve
import RiemannCurve.Framework
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Formal statements of Theorems A and B of the preprint
*Hausdorff dimensions of the complex Riemann curve and its graphs*.
They are definitions of propositions; nothing is assumed. -/
noncomputable section
namespace RiemannCurve
open MeasureTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X]

/-- Packing dimension `d`, in the modified upper box form. -/
def PackingDimension (A : Set X) (d : ℝ) : Prop :=
  (∀ s, d < s → ∃ C : ℕ → Set X, A ⊆ ⋃ i, C i ∧ ∀ i, UpperBox (C i) s) ∧
  (∀ s, s < d → ∀ C : ℕ → Set X, A ⊆ ⋃ i, C i → ∃ i, ¬ UpperBox (C i) s)

/-- The graph of a real projection `v ∘ f`. -/
def scalarTrack (v : ℂ →ₗ[ℝ] ℝ) (f : ℝ → ℂ) (x : ℝ) : ℝ × ℝ := (x, v (f x))

/-- Theorem A: on every bounded Borel set of positive length, for every Lipschitz
perturbation and every nonzero real functional. -/
def TheoremA : Prop :=
  ∀ (E : Set ℝ), Bornology.IsBounded E → MeasurableSet E → volume E ≠ 0 →
  ∀ (g : ℝ → ℂ) (K : ℝ≥0), LipschitzWith K g → ∀ v : ℂ →ₗ[ℝ] ℝ, v ≠ 0 →
    (Dimensions (curve + g) E (4/3) ∧ Dimensions (track (curve + g)) E (4/3) ∧
      Dimensions (scalarTrack v (curve + g)) E (5/4)) ∧
    (PackingDimension ((curve + g) '' E) (4/3) ∧
      PackingDimension (spaceGraph (curve + g) E) (4/3) ∧
      PackingDimension (scalarTrack v (curve + g) '' E) (5/4)) ∧
    (μH[4/3] ((curve + g) '' E) = 0 ∧ μH[4/3] (spaceGraph (curve + g) E) = 0 ∧
      μH[5/4] (scalarTrack v (curve + g) '' E) = 0)

/-- Theorem B: a compact exceptional set of times. -/
def TheoremB : Prop :=
  ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc 0 1 ∧
    dimH E = ENNReal.ofReal (1/3) ∧
    dimH (spaceGraph curve E) = ENNReal.ofReal (1/3) ∧
    dimH ((fun x => (x, (curve x).im)) '' E) = ENNReal.ofReal (1/3) ∧
    dimH (curve '' E) ≤ ENNReal.ofReal (1/3)

end RiemannCurve
