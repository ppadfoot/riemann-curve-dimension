import RiemannCurve.Covers

/-! Upper bounds of Theorem A: upper box dimension, Hausdorff dimension and
almost-sure upper local dimension of the observed measures. -/
noncomputable section
namespace RiemannCurve
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

section General
variable {X : Type*} [MetricSpace X]

theorem UpperBox.mono_exp {T : Set X} {d e : ℝ} (H : UpperBox T d) (h : d ≤ e) :
    UpperBox T e :=
  fun s hs => H s (lt_of_le_of_lt h hs)

theorem upperBox_of_powerCovers {T : Set X} {d : ℝ} (H : ∀ s, d < s → PowerCover T s) :
    UpperBox T d := by
  intro s hs
  exact (H ((d + s) / 2) (by linarith)).upperBox s (by linarith)

theorem localUpper_of_powerCovers [MeasurableSpace X] {T : Set X} {d : ℝ} (hd : 0 ≤ d)
    (H : ∀ s, d < s → PowerCover T s) (μ : Measure X) [IsFiniteMeasure μ]
    (full : ∀ᵐ z ∂μ, z ∈ T) : ∀ᵐ z ∂μ, LocalUpper μ z d := by
  have all : ∀ᵐ z ∂μ, ∀ n : ℕ, LocalUpper μ z (d + 1 / (n + 1)) := by
    refine ae_all_iff.mpr (fun n => ?_)
    have hn : (0:ℝ) < 1 / (n + 1) := by positivity
    exact (H _ (by linarith)).ae_upper (by linarith) μ full
  filter_upwards [all] with z hz
  intro s hs
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hs)
  exact hz n s (by linarith)

theorem packing_of [MeasurableSpace X] [BorelSpace X] {T : Set X} {d : ℝ} (hd : 0 < d)
    (hdim : dimH T = ENNReal.ofReal d) (hub : UpperBox T d) : PackingDimension T d := by
  refine ⟨fun s hs => ⟨fun _ => T, subset_iUnion (fun _ : ℕ => T) 0,
    fun _ => hub.mono_exp hs.le⟩, ?_⟩
  intro s hs C hC
  by_contra! h
  have h' : ∀ i, dimH (C i) ≤ ENNReal.ofReal (max s 0) := fun i =>
    UpperBox.dimH_le (le_max_right _ _) ((h i).mono_exp (le_max_left _ _))
  have hT : dimH T ≤ ENNReal.ofReal (max s 0) :=
    (dimH_mono hC).trans (by rw [dimH_iUnion]; exact iSup_le h')
  rw [hdim] at hT
  have := (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).mp hT
  rcases le_total s 0 with h0 | h0
  · rw [max_eq_right h0] at this; linarith
  · rw [max_eq_left h0] at this; linarith

end General

theorem exists_nat_subset_Icc {E : Set ℝ} (hE : Bornology.IsBounded E) :
    ∃ m : ℕ, closure E ⊆ Icc (-(m:ℝ)) m := by
  obtain ⟨R, hR⟩ := hE.subset_closedBall 0
  obtain ⟨m, hm⟩ := exists_nat_ge R
  refine ⟨m, closure_minimal (fun x hx => ?_) isClosed_Icc⟩
  have := hR hx
  rw [mem_closedBall, Real.dist_eq, sub_zero] at this
  exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

/-- Upper bounds from power covers of the images of `[-m, m]`. -/
theorem upper_package {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : ℝ → X} (hF : Continuous F) {d : ℝ} (hd : 0 ≤ d)
    (H : ∀ m : ℕ, ∀ s, d < s → PowerCover (F '' Icc (-(m:ℝ)) m) s)
    {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    dimH (F '' E) ≤ ENNReal.ofReal d ∧ UpperBox (F '' E) d ∧
      ∀ᵐ z ∂observed F E, LocalUpper (observed F E) z d := by
  obtain ⟨m, hm⟩ := exists_nat_subset_Icc hE
  have HE : ∀ s, d < s → PowerCover (F '' E) s := fun s hs =>
    (H m s hs).mono (image_mono (subset_closure.trans hm))
  have HC : ∀ s, d < s → PowerCover (F '' closure E) s := fun s hs =>
    (H m s hs).mono (image_mono hm)
  have ub := upperBox_of_powerCovers HE
  let := observed_probability hF hE hp
  exact ⟨UpperBox.dimH_le hd ub, ub, localUpper_of_powerCovers hd HC _ (observed_full hF hE)⟩

theorem continuous_scalarTrack (v : ℂ →ₗ[ℝ] ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (scalarTrack v f) :=
  continuous_id.prodMk ((LinearMap.continuous_of_finiteDimensional v).comp hf)

/-- **Upper half of Theorem A**, proved unconditionally: for every bounded set `E`,
every Lipschitz `g` and every real functional `v`, the image and the space graph of
`R + g` over `E` have Hausdorff and upper box dimension at most `4/3`, the scalar graph
at most `5/4`, and the observed measures have upper local dimension at most these
values almost everywhere. -/
theorem upper_bounds (E : Set ℝ) (hE : Bornology.IsBounded E) (hp : volume E ≠ 0)
    (g : ℝ → ℂ) (K : ℝ≥0) (hg : LipschitzWith K g) (v : ℂ →ₗ[ℝ] ℝ) :
    (dimH ((curve + g) '' E) ≤ ENNReal.ofReal (4/3) ∧ UpperBox ((curve + g) '' E) (4/3) ∧
      ∀ᵐ z ∂observed (curve + g) E, LocalUpper (observed (curve + g) E) z (4/3)) ∧
    (dimH (track (curve + g) '' E) ≤ ENNReal.ofReal (4/3) ∧
      UpperBox (track (curve + g) '' E) (4/3) ∧
      ∀ᵐ z ∂observed (track (curve + g)) E, LocalUpper (observed (track (curve + g)) E) z (4/3)) ∧
    (dimH (scalarTrack v (curve + g) '' E) ≤ ENNReal.ofReal (5/4) ∧
      UpperBox (scalarTrack v (curve + g) '' E) (5/4) ∧
      ∀ᵐ z ∂observed (scalarTrack v (curve + g)) E,
        LocalUpper (observed (scalarTrack v (curve + g)) E) z (5/4)) := by
  have hf : Continuous (curve + g) := continuous_curve.add hg.continuous
  exact ⟨upper_package hf (by norm_num) (image_covers g K hg) hE hp,
    upper_package (continuous_id.prodMk hf) (by norm_num) (graph_covers g K hg) hE hp,
    upper_package (continuous_scalarTrack v hf) (by norm_num) (scalar_covers g K hg v) hE hp⟩

end RiemannCurve
