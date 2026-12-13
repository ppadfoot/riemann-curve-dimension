import RiemannCurve.Chain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.Compact

/-! Averaging the dyadic square sums over a uniform shift of the partition. -/
noncomputable section
namespace RiemannCurve
open Set MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E]

theorem dyadicSq_eq (φ : ℝ → E) (c h : ℝ) (j : ℕ) :
    dyadicSq φ c h j = ∑ i ∈ Finset.range (2 ^ j),
      ‖φ ((c + i * (h / 2 ^ j)) + h / 2 ^ j) - φ (c + i * (h / 2 ^ j))‖ ^ 2 := by
  unfold dyadicSq
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show c + ((i:ℝ) + 1) * (h / 2 ^ j) = (c + i * (h / 2 ^ j)) + h / 2 ^ j by ring]

/-- The shift average of the dyadic square sums over `N` consecutive pieces of length `h`. -/
theorem integral_shift_dyadicSq {φ : ℝ → E} (hφ : Continuous φ) (hper : Function.Periodic φ 1)
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (j N : ℕ) :
    ∫ s in (0:ℝ)..h, ∑ k ∈ Finset.range N, dyadicSq φ (s - h + k * h) h j
      ≤ 2 ^ j * ((⌈N * h⌉₊ + 2 : ℕ) : ℝ) * ∫ t in (0:ℝ)..1, ‖φ (t + h / 2 ^ j) - φ t‖ ^ 2 := by
  set u := h / 2 ^ j with hu
  set g : ℝ → ℝ := fun t => ‖φ (t + u) - φ t‖ ^ 2 with hg
  have gc : Continuous g := by
    simp only [hg]; exact ((hφ.comp (continuous_id.add continuous_const)).sub hφ).norm.pow 2
  have gper : Function.Periodic g 1 := by
    intro t; simp only [hg]; rw [show t + 1 + u = (t + u) + 1 by ring, hper, hper]
  have g0 : ∀ t, 0 ≤ g t := fun t => sq_nonneg _
  have gi : ∀ a b, IntervalIntegrable g volume a b := fun a b => gc.intervalIntegrable a b
  have hu0 : 0 < u := by positivity
  have hiu : ∀ i ∈ Finset.range (2 ^ j), (i : ℝ) * u < h := by
    intro i hi
    have hi' : (i : ℝ) < 2 ^ j := by exact_mod_cast Finset.mem_range.mp hi
    calc (i : ℝ) * u < 2 ^ j * u := by exact mul_lt_mul_of_pos_right hi' hu0
      _ = h := by rw [hu]; field_simp
  -- rewrite the integrand
  have hd : ∀ s, ∑ k ∈ Finset.range N, dyadicSq φ (s - h + k * h) h j
      = ∑ i ∈ Finset.range (2 ^ j), ∑ k ∈ Finset.range N, g (s + ((k - 1) * h + i * u)) := by
    intro s
    simp_rw [dyadicSq_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
    simp only [hg]
    rw [← hu, show s - h + (k:ℝ) * h + (i:ℝ) * u = s + (((k:ℝ) - 1) * h + i * u) by ring]
  simp_rw [hd]
  have hint : ∀ i ∈ Finset.range (2 ^ j), IntervalIntegrable
      (fun s => ∑ k ∈ Finset.range N, g (s + ((k - 1) * h + i * u))) volume 0 h :=
    fun i _ => (continuous_finsetSum _ (fun k _ =>
      gc.comp (continuous_add_const _))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint]
  -- each residue class
  set M : ℕ := ⌈N * h⌉₊ + 2 with hM
  have per : ∫ t in (-1:ℝ)..(-1 + M), g t = M * ∫ t in (0:ℝ)..1, g t := by
    have h1 := gper.intervalIntegral_add_zsmul_eq (M : ℤ) (-1) gi
    simp only [zsmul_eq_mul, Int.cast_natCast, mul_one] at h1
    rw [h1, gper.intervalIntegral_add_eq (-1) 0, zero_add]
  have each : ∀ i ∈ Finset.range (2 ^ j),
      ∫ s in (0:ℝ)..h, ∑ k ∈ Finset.range N, g (s + ((k - 1) * h + i * u))
        ≤ M * ∫ t in (0:ℝ)..1, g t := by
    intro i hi
    have hi0 : (0:ℝ) ≤ i * u := by positivity
    have hih := hiu i hi
    have hint' : ∀ k ∈ Finset.range N, IntervalIntegrable
        (fun s => g (s + ((k - 1) * h + i * u))) volume 0 h :=
      fun k _ => (gc.comp (continuous_add_const _)).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum hint']
    have adj : ∀ k ∈ Finset.range N, ∫ s in (0:ℝ)..h, g (s + ((k - 1) * h + i * u))
        = ∫ t in ((k:ℝ) - 1) * h + i * u..((k + 1 : ℕ) - 1) * h + i * u, g t := by
      intro k _
      rw [intervalIntegral.integral_comp_add_right]
      congr 1 <;> push_cast <;> ring
    rw [Finset.sum_congr rfl adj]
    rw [sum_integral_adjacent_intervals (a := fun k : ℕ => ((k:ℝ) - 1) * h + i * u)
      (fun k _ => gi _ _)]
    rw [← per]
    apply integral_mono_interval
    · simp; nlinarith
    · simp; nlinarith
    · have hc : (N : ℝ) * h ≤ ⌈(N : ℝ) * h⌉₊ := Nat.le_ceil _
      have : ((M : ℕ) : ℝ) = ⌈(N : ℝ) * h⌉₊ + 2 := by rw [hM]; push_cast; ring
      rw [this]; nlinarith
    · exact Filter.Eventually.of_forall g0
    · exact gi _ _
  calc ∑ i ∈ Finset.range (2 ^ j), ∫ s in (0:ℝ)..h, ∑ k ∈ Finset.range N, g (s + ((k - 1) * h + i * u))
      ≤ ∑ i ∈ Finset.range (2 ^ j), (M : ℝ) * ∫ t in (0:ℝ)..1, g t := Finset.sum_le_sum each
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- A continuous function on `[0, h]` takes a value at most its average. -/
theorem exists_le_of_integral_le {Φ : ℝ → ℝ} {h A : ℝ} (hh : 0 < h)
    (hΦ : ContinuousOn Φ (Icc 0 h)) (hI : ∫ s in (0:ℝ)..h, Φ s ≤ h * A) :
    ∃ s ∈ Icc 0 h, Φ s ≤ A := by
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hh.le) hΦ
  refine ⟨s, hs, ?_⟩
  have : h * Φ s ≤ ∫ t in (0:ℝ)..h, Φ t := by
    have := intervalIntegral.integral_mono_on hh.le
      (intervalIntegrable_const : IntervalIntegrable (fun _ => Φ s) volume 0 h)
      (hΦ.intervalIntegrable_of_Icc hh.le) (fun t ht => hmin ht)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using this
  by_contra hc; push Not at hc
  nlinarith

end RiemannCurve
