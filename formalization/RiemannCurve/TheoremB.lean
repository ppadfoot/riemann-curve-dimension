import RiemannCurve.ExceptionalLower
import RiemannCurve.Statements

/-! # Theorem B -/
noncomputable section
namespace RiemannCurve
open Set Metric
open scoped ENNReal NNReal

theorem lipschitz_fst_real : LipschitzWith 1 (Prod.fst : ℝ × ℂ → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]; exact le_max_left _ _

theorem lipschitz_snd_complex : LipschitzWith 1 (Prod.snd : ℝ × ℂ → ℂ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]; exact le_max_right _ _

theorem lipschitz_im_graph : LipschitzWith 1 (fun p : ℝ × ℂ => (p.1, p.2.im)) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq]
    refine max_le (le_max_left _ _) ((?_ : dist x.2.im y.2.im ≤ dist x.2 y.2).trans (le_max_right _ _))
    rw [Real.dist_eq, Complex.dist_eq, ← Complex.sub_im]; exact Complex.abs_im_le_norm _

theorem lipschitz_fst_real2 : LipschitzWith 1 (Prod.fst : ℝ × ℝ → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]; exact le_max_left _ _

theorem theoremB : TheoremB := by
  refine ⟨Eset, isCompact_Eset, Eset_subset, ?_⟩
  set G := spaceGraph curve Eset with hG
  have hGle := dimH_graph_le
  have hfst : Prod.fst '' G = Eset := by
    rw [hG, spaceGraph, image_image]; simp
  have hEG : dimH Eset ≤ dimH G := by
    rw [← hfst]; exact lipschitz_fst_real.dimH_image_le G
  have hE : dimH Eset = ENNReal.ofReal (1 / 3) := le_antisymm (hEG.trans hGle) dimH_Eset_ge
  have hGeq : dimH G = ENNReal.ofReal (1 / 3) := le_antisymm hGle (hE ▸ hEG)
  have himg : (fun x => (x, (curve x).im)) '' Eset = (fun p : ℝ × ℂ => (p.1, p.2.im)) '' G := by
    rw [hG, spaceGraph, image_image]
  have hIle : dimH ((fun x => (x, (curve x).im)) '' Eset) ≤ ENNReal.ofReal (1 / 3) := by
    rw [himg]; exact (lipschitz_im_graph.dimH_image_le G).trans hGle
  have hfst2 : Prod.fst '' ((fun x => (x, (curve x).im)) '' Eset) = Eset := by
    rw [image_image]; simp
  have hIge : dimH Eset ≤ dimH ((fun x => (x, (curve x).im)) '' Eset) := by
    conv_lhs => rw [← hfst2]
    exact lipschitz_fst_real2.dimH_image_le _
  have hsnd : curve '' Eset = Prod.snd '' G := by
    rw [hG, spaceGraph, image_image]
  refine ⟨hE, hGeq, le_antisymm hIle (hE ▸ hIge), ?_⟩
  rw [hsnd]; exact (lipschitz_snd_complex.dimH_image_le G).trans hGle

end RiemannCurve
