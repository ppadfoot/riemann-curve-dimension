import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Elementary grid covers of balls in `ℝ` and in `ℂ`. -/
noncomputable section
namespace RiemannCurve
open Set Metric
open scoped ENNReal

/-- The number of grid steps of size `r` needed on each side for radius `ρ`. -/
def steps (ρ r : ℝ) : ℕ := 2 * ⌈ρ / r⌉₊ + 1

theorem steps_le {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : 0 < r) : (steps ρ r : ℝ) ≤ 2 * ρ / r + 3 := by
  unfold steps
  have := Nat.ceil_lt_add_one (show 0 ≤ ρ / r by positivity)
  push_cast; rw [mul_div_assoc]; linarith

/-- The `a`-th interval of the grid around `y`. -/
def gridInterval (y ρ r : ℝ) (a : ℕ) : Set ℝ :=
  Icc (y - ⌈ρ / r⌉₊ * r + a * r) (y - ⌈ρ / r⌉₊ * r + (a + 1) * r)

theorem ediam_gridInterval (y ρ r : ℝ) (_hr : 0 ≤ r) (a : ℕ) :
    ediam (gridInterval y ρ r a) ≤ ENNReal.ofReal r := by
  unfold gridInterval
  rw [Real.ediam_Icc]
  apply ENNReal.ofReal_le_ofReal; linarith

theorem index_of_mem {y ρ r x : ℝ} (hr : 0 < r) (hx : |x - y| ≤ ρ) :
    ∃ a : ℕ, a < steps ρ r ∧ x ∈ gridInterval y ρ r a := by
  set n : ℕ := ⌈ρ / r⌉₊
  have hn : ρ ≤ n * r := by
    have := Nat.le_ceil (ρ / r); rwa [div_le_iff₀ hr] at this
  have h0 : 0 ≤ (x - (y - n * r)) / r := by
    apply div_nonneg _ hr.le; have := (abs_le.mp hx).1; linarith
  refine ⟨⌊(x - (y - n * r)) / r⌋₊, ?_, ?_⟩
  · unfold steps
    have hle : (x - (y - n * r)) / r ≤ 2 * n := by
      rw [div_le_iff₀ hr]; have := (abs_le.mp hx).2; linarith
    have := Nat.floor_le_floor hle
    rw [show (2 * (n:ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast] at this
    omega
  · unfold gridInterval
    have f1 := Nat.floor_le h0
    have f2 := Nat.lt_floor_add_one ((x - (y - n * r)) / r)
    rw [le_div_iff₀ hr] at f1
    rw [div_lt_iff₀ hr] at f2
    constructor <;> nlinarith

theorem ball_subset_gridIntervals {y ρ r : ℝ} (hr : 0 < r) :
    closedBall y ρ ⊆ ⋃ a : Fin (steps ρ r), gridInterval y ρ r a := by
  intro x hx
  rw [mem_closedBall, Real.dist_eq] at hx
  obtain ⟨a, ha, hm⟩ := index_of_mem hr hx
  exact mem_iUnion.mpr ⟨⟨a, ha⟩, hm⟩

/-- Grid squares in `ℂ`. -/
def gridSquare (z : ℂ) (ρ r : ℝ) (a b : ℕ) : Set ℂ :=
  {w | w.re ∈ gridInterval z.re ρ r a ∧ w.im ∈ gridInterval z.im ρ r b}

theorem ediam_gridSquare (z : ℂ) (ρ r : ℝ) (_hr : 0 ≤ r) (a b : ℕ) :
    ediam (gridSquare z ρ r a b) ≤ ENNReal.ofReal (2 * r) := by
  apply Metric.ediam_le
  intro p hp q hq
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have h1 : |p.re - q.re| ≤ r := by
    have := Real.dist_le_of_mem_Icc hp.1 hq.1; rw [Real.dist_eq] at this; linarith
  have h2 : |p.im - q.im| ≤ r := by
    have := Real.dist_le_of_mem_Icc hp.2 hq.2; rw [Real.dist_eq] at this; linarith
  rw [Complex.dist_eq]
  calc ‖p - q‖ ≤ |(p - q).re| + |(p - q).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * r := by simp only [Complex.sub_re, Complex.sub_im]; linarith

theorem ball_subset_gridSquares {z : ℂ} {ρ r : ℝ} (hr : 0 < r) :
    closedBall z ρ ⊆ ⋃ ab : Fin (steps ρ r) × Fin (steps ρ r), gridSquare z ρ r ab.1 ab.2 := by
  intro w hw
  rw [mem_closedBall, Complex.dist_eq] at hw
  have h1 : |w.re - z.re| ≤ ρ := (Complex.abs_re_le_norm (w - z)).trans hw
  have h2 : |w.im - z.im| ≤ ρ := (Complex.abs_im_le_norm (w - z)).trans hw
  obtain ⟨a, ha, hma⟩ := index_of_mem hr h1
  obtain ⟨b, hb, hmb⟩ := index_of_mem hr h2
  exact mem_iUnion.mpr ⟨(⟨a, ha⟩, ⟨b, hb⟩), hma, hmb⟩

end RiemannCurve
