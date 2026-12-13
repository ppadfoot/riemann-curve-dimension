import RiemannCurve.Partition
import RiemannCurve.Grid
import RiemannCurve.Statements

/-! Power covers (§7 of the paper) for the image, the space graph and the scalar
graphs of `R + g` over an interval `[-m, m]`. -/
noncomputable section
namespace RiemannCurve
open Set Metric
open scoped ENNReal NNReal

theorem PowerCover.exp_mono {X : Type*} [MetricSpace X] {T : Set X} {d e : ℝ}
    (H : PowerCover T d) (hde : d ≤ e) : PowerCover T e := by
  obtain ⟨D, K, hD, hK, H⟩ := H
  refine ⟨D, K, hD, hK, fun r hr hr1 => ?_⟩
  obtain ⟨ι, fi, c, hc, hd, hN⟩ := H r hr hr1
  exact ⟨ι, fi, c, hc, hd, hN.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)) hK)⟩

theorem ediam_prod_le {β : Type*} [PseudoMetricSpace β] {A : Set ℝ} {B : Set β} {a b : ℝ}
    (hA : ediam A ≤ ENNReal.ofReal a) (hB : ediam B ≤ ENNReal.ofReal b) :
    ediam (A ×ˢ B) ≤ ENNReal.ofReal (max a b) := by
  apply Metric.ediam_le
  intro p hp q hq
  rw [Prod.edist_eq]
  exact max_le ((edist_le_ediam_of_mem hp.1 hq.1).trans (hA.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
    ((edist_le_ediam_of_mem hp.2 hq.2).trans (hB.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))))

theorem piece_index {L h s x : ℝ} (hh : 0 < h) (hs : s ∈ Icc 0 h) (hx : x ∈ Icc 0 L) :
    ∃ k : ℕ, k < ⌊L / h⌋₊ + 2 ∧ x ∈ Icc (s - h + k * h) (s - h + k * h + h) := by
  have hL : 0 ≤ L / h := div_nonneg (hx.1.trans hx.2) hh.le
  have hy : 0 ≤ (x - s + h) / h := div_nonneg (by linarith [hs.2, hx.1]) hh.le
  refine ⟨⌊(x - s + h) / h⌋₊, ?_, ?_⟩
  · have hle : (x - s + h) / h ≤ L / h + 1 := by
      rw [div_add_one hh.ne', div_le_div_iff_of_pos_right hh]; linarith [hs.1, hx.2]
    have h1 := Nat.floor_le_floor hle
    rw [Nat.floor_add_one hL] at h1
    omega
  · have f1 := Nat.floor_le hy
    have f2 := Nat.lt_floor_add_one ((x - s + h) / h)
    rw [le_div_iff₀ hh] at f1
    rw [div_lt_iff₀ hh] at f2
    constructor <;> nlinarith

/-- Pieces of length `h` covering `[-m, m]` with oscillations of square sum `≲ h^{2θ-1}`. -/
theorem pieces {θ : ℝ} (h1 : 1/2 < θ) (h2 : θ < 3/4) (g : ℝ → ℂ) (K : ℝ≥0)
    (hg : LipschitzWith K g) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∃ M : ℕ, (M : ℝ) ≤ (2 * m + 2) / h ∧
      ∃ t ρ : ℕ → ℝ, (∀ k, 0 ≤ ρ k) ∧
      (∀ x ∈ Icc (-(m:ℝ)) m, ∃ k < M, x ∈ Icc (t k) (t k + h) ∧
        ‖(curve + g) x - (curve + g) (t k)‖ ≤ ρ k) ∧
      ∑ k ∈ Finset.range M, ρ k ^ 2 ≤ C * h ^ (2 * θ - 1) := by
  obtain ⟨C₀, hC₀, part⟩ := curve_partition h1 h2
  refine ⟨2 * C₀ * (2 * m + 2 + 3) + 2 * (2 * m + 2) * (K:ℝ) ^ 2, by positivity, ?_⟩
  intro h hh hh1
  set L : ℝ := 2 * m with hLdef
  set M : ℕ := ⌊L / h⌋₊ + 2 with hMdef
  obtain ⟨s, hs, ρ₀, hρ₀, osc, sum⟩ := part h hh hh1 M
  have hMh : (M : ℝ) * h ≤ 2 * m + 2 := by
    have := Nat.floor_le (show 0 ≤ L / h by positivity)
    have e : (M : ℝ) = ⌊L / h⌋₊ + 2 := by rw [hMdef]; push_cast; ring
    rw [e]
    calc ((⌊L / h⌋₊ : ℝ) + 2) * h ≤ (L / h + 2) * h := by gcongr
      _ = L + 2 * h := by field_simp
      _ ≤ 2 * m + 2 := by rw [hLdef]; linarith
  refine ⟨M, by rw [le_div_iff₀ hh]; exact hMh, fun k => -(m:ℝ) + (s - h + k * h),
    fun k => ρ₀ k + K * h, fun k => by have := hρ₀ k; positivity, ?_, ?_⟩
  · intro x hx
    have hy : x + m ∈ Icc 0 L := ⟨by linarith [hx.1], by rw [hLdef]; linarith [hx.2]⟩
    obtain ⟨k, hk, hyk⟩ := piece_index hh hs hy
    refine ⟨k, hk, ⟨by linarith [hyk.1], by linarith [hyk.2]⟩, ?_⟩
    have c1 : curve x = curve (x + m) := by
      have := curve_add_int x (m : ℤ); push_cast at this; exact this.symm
    have c2 : curve (-(m:ℝ) + (s - h + k * h)) = curve (s - h + k * h) := by
      have := curve_add_int (-(m:ℝ) + (s - h + k * h)) (m : ℤ); push_cast at this
      rw [← this]; ring_nf
    have hc := osc k (x + m) hyk
    have hgx : ‖g x - g (-(m:ℝ) + (s - h + k * h))‖ ≤ K * h := by
      have := hg.dist_le_mul x (-(m:ℝ) + (s - h + k * h))
      rw [dist_eq_norm, Real.dist_eq] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ K.2)
      rw [abs_le]; constructor <;> linarith [hyk.1, hyk.2]
    calc ‖(curve + g) x - (curve + g) (-(m:ℝ) + (s - h + k * h))‖
        = ‖(curve (x + m) - curve (s - h + k * h)) + (g x - g (-(m:ℝ) + (s - h + k * h)))‖ := by
          rw [Pi.add_apply, Pi.add_apply, c1, c2]; congr 1; ring
      _ ≤ ‖curve (x + m) - curve (s - h + k * h)‖ + ‖g x - g (-(m:ℝ) + (s - h + k * h))‖ :=
          norm_add_le _ _
      _ ≤ ρ₀ k + K * h := add_le_add hc hgx
  · have hpow : h ≤ h ^ (2 * θ - 1) := by
      calc h = h ^ (1:ℝ) := (Real.rpow_one h).symm
        _ ≤ h ^ (2 * θ - 1) := Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
    have hp0 : 0 ≤ h ^ (2 * θ - 1) := by positivity
    calc ∑ k ∈ Finset.range M, (ρ₀ k + K * h) ^ 2
        ≤ ∑ k ∈ Finset.range M, (2 * ρ₀ k ^ 2 + 2 * ((K:ℝ) ^ 2 * h ^ 2)) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          nlinarith [sq_nonneg (ρ₀ k - K * h)]
      _ = 2 * ∑ k ∈ Finset.range M, ρ₀ k ^ 2 + 2 * ((K:ℝ) ^ 2 * h) * ((M:ℝ) * h) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]; ring
      _ ≤ 2 * (C₀ * (M * h + 3) * h ^ (2 * θ - 1)) + 2 * ((K:ℝ) ^ 2 * h) * (2 * m + 2) := by
          gcongr
      _ ≤ 2 * (C₀ * (2 * m + 2 + 3) * h ^ (2 * θ - 1))
            + 2 * ((K:ℝ) ^ 2 * h ^ (2 * θ - 1)) * (2 * m + 2) := by
          gcongr
      _ = _ := by ring

/-- Grid count: `steps² ≤ 8 (ρ/r)² + 18`. -/
theorem steps_sq_le {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : 0 < r) :
    ((steps ρ r : ℕ) : ℝ) * (steps ρ r) ≤ 8 / r ^ 2 * ρ ^ 2 + 18 := by
  have hs := steps_le hρ hr
  have h0 : (0:ℝ) ≤ steps ρ r := Nat.cast_nonneg _
  have hx : 0 ≤ ρ / r := div_nonneg hρ hr.le
  have e1 : 2 * ρ / r = 2 * (ρ / r) := by ring
  have e2 : 8 / r ^ 2 * ρ ^ 2 = 8 * (ρ / r) ^ 2 := by field_simp
  rw [e1] at hs; rw [e2]
  nlinarith [mul_le_mul hs hs h0 (by positivity), sq_nonneg (2 * (ρ / r) - 3)]

theorem image_cover {θ : ℝ} (h1 : 1/2 < θ) (h2 : θ < 3/4) (g : ℝ → ℂ) (K : ℝ≥0)
    (hg : LipschitzWith K g) (m : ℕ) :
    PowerCover ((curve + g) '' Icc (-(m:ℝ)) m) (1/θ) := by
  obtain ⟨C, hC, P⟩ := pieces h1 h2 g K hg m
  refine ⟨2, 8 * C + 18 * (2 * m + 2), by norm_num, by positivity, ?_⟩
  intro r hr hr1
  have hθ : 0 < θ := by linarith
  set A : ℝ := r ^ (-(1/θ)) with hAdef
  set h : ℝ := r ^ (1/θ) with hhdef
  have hh : 0 < h := Real.rpow_pos_of_pos hr _
  have hh1 : h ≤ 1 := Real.rpow_le_one hr.le hr1 (by positivity)
  have hA1 : h ^ (2 * θ - 1) = r ^ 2 * A := by
    rw [hhdef, ← Real.rpow_mul hr.le, hAdef, ← Real.rpow_natCast, ← Real.rpow_add hr]
    congr 1; field_simp; ring
  have hA2 : (1:ℝ) / h = A := by
    rw [hhdef, hAdef, Real.rpow_neg hr.le, one_div]
  obtain ⟨M, hM, t, ρ, hρ, cov, sum⟩ := P h hh hh1
  refine ⟨Σ k : Fin M, Fin (steps (ρ k) r) × Fin (steps (ρ k) r), inferInstance,
    fun i => gridSquare ((curve + g) (t i.1)) (ρ i.1) r i.2.1 i.2.2, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk, -, hd⟩ := cov x hx
    have hb : (curve + g) x ∈ closedBall ((curve + g) (t k)) (ρ k) := by
      rwa [mem_closedBall, dist_eq_norm]
    obtain ⟨ab, hab⟩ := mem_iUnion.mp (ball_subset_gridSquares (ρ := ρ k) hr hb)
    exact mem_iUnion.mpr ⟨⟨⟨k, hk⟩, ab⟩, hab⟩
  · intro i
    exact (ediam_gridSquare _ _ _ hr.le _ _)
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun k => steps (ρ k) r * steps (ρ k) r) M]
    push_cast
    have hM' : (M : ℝ) ≤ (2 * m + 2) * A := by rw [← hA2, mul_one_div]; exact hM
    calc ∑ k ∈ Finset.range M, ((steps (ρ k) r : ℕ) : ℝ) * (steps (ρ k) r)
        ≤ ∑ k ∈ Finset.range M, (8 / r ^ 2 * ρ k ^ 2 + 18) :=
          Finset.sum_le_sum (fun k _ => steps_sq_le (hρ k) hr)
      _ = 8 / r ^ 2 * ∑ k ∈ Finset.range M, ρ k ^ 2 + 18 * M := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]; ring
      _ ≤ 8 / r ^ 2 * (C * (r ^ 2 * A)) + 18 * ((2 * m + 2) * A) := by
          rw [← hA1]; gcongr
      _ = (8 * C + 18 * (2 * m + 2)) * A := by field_simp

theorem graph_cover {θ : ℝ} (h1 : 1/2 < θ) (h2 : θ < 3/4) (g : ℝ → ℂ) (K : ℝ≥0)
    (hg : LipschitzWith K g) (m : ℕ) :
    PowerCover (track (curve + g) '' Icc (-(m:ℝ)) m) (1/θ) := by
  obtain ⟨C, hC, P⟩ := pieces h1 h2 g K hg m
  refine ⟨2, 8 * C + 18 * (2 * m + 2), by norm_num, by positivity, ?_⟩
  intro r hr hr1
  have hθ : 0 < θ := by linarith
  set A : ℝ := r ^ (-(1/θ)) with hAdef
  set h : ℝ := r ^ (1/θ) with hhdef
  have hh : 0 < h := Real.rpow_pos_of_pos hr _
  have hh1 : h ≤ 1 := Real.rpow_le_one hr.le hr1 (by positivity)
  have hhr : h ≤ r := by
    calc h = r ^ (1/θ) := rfl
      _ ≤ r ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_ge hr hr1
          (by rw [le_div_iff₀ hθ]; linarith)
      _ = r := Real.rpow_one r
  have hA1 : h ^ (2 * θ - 1) = r ^ 2 * A := by
    rw [hhdef, ← Real.rpow_mul hr.le, hAdef, ← Real.rpow_natCast, ← Real.rpow_add hr]
    congr 1; field_simp; ring
  have hA2 : (1:ℝ) / h = A := by
    rw [hhdef, hAdef, Real.rpow_neg hr.le, one_div]
  obtain ⟨M, hM, t, ρ, hρ, cov, sum⟩ := P h hh hh1
  refine ⟨Σ k : Fin M, Fin (steps (ρ k) r) × Fin (steps (ρ k) r), inferInstance,
    fun i => Icc (t i.1) (t i.1 + h) ×ˢ gridSquare ((curve + g) (t i.1)) (ρ i.1) r i.2.1 i.2.2,
    ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk, hxk, hd⟩ := cov x hx
    have hb : (curve + g) x ∈ closedBall ((curve + g) (t k)) (ρ k) := by
      rwa [mem_closedBall, dist_eq_norm]
    obtain ⟨ab, hab⟩ := mem_iUnion.mp (ball_subset_gridSquares (ρ := ρ k) hr hb)
    exact mem_iUnion.mpr ⟨⟨⟨k, hk⟩, ab⟩, hxk, hab⟩
  · intro i
    refine (ediam_prod_le (Real.ediam_Icc _ _).le (ediam_gridSquare _ _ _ hr.le _ _)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply max_le <;> linarith
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun k => steps (ρ k) r * steps (ρ k) r) M]
    push_cast
    have hM' : (M : ℝ) ≤ (2 * m + 2) * A := by rw [← hA2, mul_one_div]; exact hM
    calc ∑ k ∈ Finset.range M, ((steps (ρ k) r : ℕ) : ℝ) * (steps (ρ k) r)
        ≤ ∑ k ∈ Finset.range M, (8 / r ^ 2 * ρ k ^ 2 + 18) :=
          Finset.sum_le_sum (fun k _ => steps_sq_le (hρ k) hr)
      _ = 8 / r ^ 2 * ∑ k ∈ Finset.range M, ρ k ^ 2 + 18 * M := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]; ring
      _ ≤ 8 / r ^ 2 * (C * (r ^ 2 * A)) + 18 * ((2 * m + 2) * A) := by
          rw [← hA1]; gcongr
      _ = (8 * C + 18 * (2 * m + 2)) * A := by field_simp

/-- The operator norm of a real functional on `ℂ`. -/
theorem abs_functional_sub_le (v : ℂ →ₗ[ℝ] ℝ) (z w : ℂ) :
    |v z - v w| ≤ ‖LinearMap.toContinuousLinearMap v‖ * ‖z - w‖ := by
  have := (LinearMap.toContinuousLinearMap v).le_opNorm (z - w)
  simpa [map_sub, Real.norm_eq_abs] using this

theorem scalar_cover {θ : ℝ} (h1 : 1/2 < θ) (h2 : θ < 3/4) (g : ℝ → ℂ) (K : ℝ≥0)
    (hg : LipschitzWith K g) (v : ℂ →ₗ[ℝ] ℝ) (m : ℕ) :
    PowerCover (scalarTrack v (curve + g) '' Icc (-(m:ℝ)) m) (2 - θ) := by
  obtain ⟨C, hC, P⟩ := pieces h1 h2 g K hg m
  set V : ℝ := ‖LinearMap.toContinuousLinearMap v‖ with hVdef
  have hV : 0 ≤ V := norm_nonneg _
  set S : ℝ := Real.sqrt ((2 * m + 2) * C)
  refine ⟨1, 2 * V * S + 3 * (2 * m + 2), le_rfl, by positivity, ?_⟩
  intro r hr hr1
  obtain ⟨M, hM, t, ρ, hρ, cov, sum⟩ := P r hr hr1
  refine ⟨Σ k : Fin M, Fin (steps (V * ρ k) r), inferInstance,
    fun i => Icc (t i.1) (t i.1 + r) ×ˢ
      gridInterval (v ((curve + g) (t i.1))) (V * ρ i.1) r i.2, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk, hxk, hd⟩ := cov x hx
    have hb : |v ((curve + g) x) - v ((curve + g) (t k))| ≤ V * ρ k :=
      (abs_functional_sub_le v _ _).trans (mul_le_mul_of_nonneg_left hd hV)
    obtain ⟨a, ha, hma⟩ := index_of_mem hr hb
    exact mem_iUnion.mpr ⟨⟨⟨k, hk⟩, ⟨a, ha⟩⟩, hxk, hma⟩
  · intro i
    refine (ediam_prod_le (Real.ediam_Icc _ _).le (ediam_gridInterval _ _ _ hr.le _)).trans ?_
    simp
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun k => steps (V * ρ k) r) M]
    push_cast
    have hM' : (M : ℝ) ≤ (2 * m + 2) * r⁻¹ := by rw [← div_eq_mul_inv]; exact hM
    have cs : (∑ k ∈ Finset.range M, ρ k) ^ 2 ≤ M * ∑ k ∈ Finset.range M, ρ k ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) (fun _ => (1:ℝ)) ρ
      simpa [Finset.card_range] using this
    have hr2 : r ^ (2 * θ - 1) = (r ^ (θ - 1)) ^ 2 * r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add_one hr.ne']
      congr 1; push_cast; ring
    have hsum : ∑ k ∈ Finset.range M, ρ k ≤ S * r ^ (θ - 1) := by
      have hsq : (∑ k ∈ Finset.range M, ρ k) ^ 2 ≤ (S * r ^ (θ - 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        calc (∑ k ∈ Finset.range M, ρ k) ^ 2 ≤ M * ∑ k ∈ Finset.range M, ρ k ^ 2 := cs
          _ ≤ ((2 * m + 2) * r⁻¹) * (C * r ^ (2 * θ - 1)) := by gcongr
          _ = (2 * m + 2) * C * (r ^ (θ - 1)) ^ 2 := by
              rw [hr2]; field_simp
      exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun k _ => hρ k) (by positivity)
        two_ne_zero).mp hsq
    have hexp : r⁻¹ ≤ r ^ (-(2 - θ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
    have hθr : r ^ (θ - 1) / r = r ^ (-(2 - θ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hr]; congr 1; ring
    calc ∑ k ∈ Finset.range M, ((steps (V * ρ k) r : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.range M, (2 * V / r * ρ k + 3) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          have := steps_le (mul_nonneg hV (hρ k)) hr
          calc _ ≤ 2 * (V * ρ k) / r + 3 := this
            _ = _ := by ring
      _ = 2 * V / r * ∑ k ∈ Finset.range M, ρ k + 3 * M := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]; ring
      _ ≤ 2 * V / r * (S * r ^ (θ - 1)) + 3 * ((2 * m + 2) * r⁻¹) := by gcongr
      _ = 2 * V * S * (r ^ (θ - 1) / r) + 3 * (2 * m + 2) * r⁻¹ := by ring
      _ ≤ 2 * V * S * r ^ (-(2 - θ)) + 3 * (2 * m + 2) * r ^ (-(2 - θ)) := by
          rw [hθr]; gcongr
      _ = (2 * V * S + 3 * (2 * m + 2)) * r ^ (-(2 - θ)) := by ring

/-- Choice of `θ` for a target exponent above `4/3`. -/
theorem exists_theta_image {s : ℝ} (hs : 4/3 < s) : ∃ θ, 1/2 < θ ∧ θ < 3/4 ∧ 1/θ ≤ s := by
  have hs0 : 0 < s := by linarith
  have h1s : 1/s < 3/4 := by
    rw [div_lt_iff₀ hs0]; linarith
  refine ⟨(max (1/2) (1/s) + 3/4) / 2, ?_, ?_, ?_⟩
  · have := le_max_left (1/2 : ℝ) (1/s); linarith
  · have := max_lt (show (1/2 : ℝ) < 3/4 by norm_num) h1s; linarith
  · have hm := le_max_right (1/2 : ℝ) (1/s)
    have hlt : 1/s < (max (1/2) (1/s) + 3/4) / 2 := by
      have := max_lt (show (1/2 : ℝ) < 3/4 by norm_num) h1s; linarith
    have hθ : 0 < (max (1/2) (1/s) + 3/4) / 2 := by
      have := le_max_left (1/2 : ℝ) (1/s); linarith
    exact ((one_div_lt hθ hs0).mpr hlt).le

theorem exists_theta_scalar {s : ℝ} (hs : 5/4 < s) : ∃ θ, 1/2 < θ ∧ θ < 3/4 ∧ 2 - θ ≤ s := by
  refine ⟨(max (1/2) (2 - s) + 3/4) / 2, ?_, ?_, ?_⟩
  · have := le_max_left (1/2 : ℝ) (2 - s); linarith
  · have := max_lt (show (1/2 : ℝ) < 3/4 by norm_num) (show 2 - s < 3/4 by linarith); linarith
  · have := max_lt (show (1/2 : ℝ) < 3/4 by norm_num) (show 2 - s < 3/4 by linarith)
    have := le_max_right (1/2 : ℝ) (2 - s); linarith

theorem image_covers (g : ℝ → ℂ) (K : ℝ≥0) (hg : LipschitzWith K g) (m : ℕ) :
    ∀ s, 4/3 < s → PowerCover ((curve + g) '' Icc (-(m:ℝ)) m) s := by
  intro s hs
  obtain ⟨θ, h1, h2, h3⟩ := exists_theta_image hs
  exact (image_cover h1 h2 g K hg m).exp_mono h3

theorem graph_covers (g : ℝ → ℂ) (K : ℝ≥0) (hg : LipschitzWith K g) (m : ℕ) :
    ∀ s, 4/3 < s → PowerCover (track (curve + g) '' Icc (-(m:ℝ)) m) s := by
  intro s hs
  obtain ⟨θ, h1, h2, h3⟩ := exists_theta_image hs
  exact (graph_cover h1 h2 g K hg m).exp_mono h3

theorem scalar_covers (g : ℝ → ℂ) (K : ℝ≥0) (hg : LipschitzWith K g) (v : ℂ →ₗ[ℝ] ℝ) (m : ℕ) :
    ∀ s, 5/4 < s → PowerCover (scalarTrack v (curve + g) '' Icc (-(m:ℝ)) m) s := by
  intro s hs
  obtain ⟨θ, h1, h2, h3⟩ := exists_theta_scalar hs
  exact (scalar_cover h1 h2 g K hg v m).exp_mono h3

end RiemannCurve
