import RiemannCurve.Cusp
import RiemannCurve.Cylinder

/-! # Proof of the cusp estimate `|F_{4,y}(t)| ≤ C t^{3/2}` -/
noncomputable section
namespace RiemannCurve
open Complex Set Metric Filter Topology
open scoped ComplexConjugate Real

theorem jIdx_four (a : ℕ) : jIdx .four a = .two := by
  unfold jIdx; exact (tau_iterate_eq_two _ a).mpr rfl

/-- The eighth root of unity `e^{π i/4}`. -/
def omega : ℂ := cexp (π * I / 4)

theorem cphase_four (a : ℕ) : cphase .four a = cexp (-(π * I / 4)) * omega ^ a := by
  simp [cphase, omega]

theorem norm_omega : ‖omega‖ = 1 := by rw [omega, norm_exp]; simp

theorem omega_pow_eight : omega ^ 8 = 1 := by
  rw [omega, ← exp_nat_mul, show ((8 : ℕ) : ℂ) * (π * I / 4) = 2 * π * I by push_cast; ring,
    exp_two_pi_mul_I]

theorem omega_ne_one : omega ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h
  have him := congrArg im hn
  simp at him
  have : (1 : ℝ) = 8 * n := by
    have hp := Real.pi_pos
    field_simp at him; nlinarith [him]
  have : (1 : ℤ) = 8 * n := by exact_mod_cast this
  omega

theorem sum_omega : ∑ k ∈ Finset.range 8, omega ^ k = 0 := by
  rw [geom_sum_eq omega_ne_one, omega_pow_eight]; simp

theorem one_mem_wdisc : (1 : ℂ) ∈ wdisc := by
  rw [wdisc, mem_ball_iff_norm]; norm_num

theorem tendsto_wPrim_zero (i : Ix) {y : ℝ} (hy : Par y) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun J : ℕ => wPrim i y (1 / ((N + 8 * J : ℕ) : ℂ))) atTop (𝓝 0) := by
  have hc := (continuousOn_wPrim i hy (0 : ℂ) ⟨by simp [wdisc]; norm_num, by simp [closedUHP]⟩).tendsto
  rw [wPrim_zero] at hc
  refine hc.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have h1 : Tendsto (fun J : ℕ => ((N + 8 * J : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_natCast_atTop_atTop.comp ?_
      exact tendsto_atTop_mono (fun J => show id J ≤ N + 8 * J by simp only [id]; omega) tendsto_id
    have h2 := (tendsto_inv_atTop_zero.comp h1)
    have h3 : Tendsto (fun J : ℕ => (((((N + 8 * J : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (continuous_ofReal.tendsto 0).comp h2
    simpa [one_div] using h3
  · refine Eventually.of_forall (fun J => ⟨?_, ?_⟩)
    · have hpos : (1 : ℝ) ≤ ((N + 8 * J : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 8 * J by omega)
      have e : (1 : ℂ) / ((N + 8 * J : ℕ) : ℂ) = (((1 : ℝ) / ((N + 8 * J : ℕ) : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [e]
      apply mem_wdisc_of
      · simp only [ofReal_re]; positivity
      · simp only [ofReal_re]; rw [div_le_one (by linarith)]; exact hpos
      · simp
    · simp [closedUHP]

theorem rpow_mono_neg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {r : ℝ} (hr : r ≤ 0) : b ^ r ≤ a ^ r :=
  Real.rpow_le_rpow_of_nonpos ha hab hr

theorem cusp : ∃ C : ℝ, 0 ≤ C ∧ ∀ {y : ℝ}, Par y → ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
    ‖wPrim .four y (t : ℂ)‖ ≤ C * t ^ (3 / 2 : ℝ) := by
  have hMw : 0 ≤ Mw := (norm_nonneg _).trans (norm_wPrim_le .two (y := 0) ⟨le_rfl, zero_le_one⟩
    one_mem_wdisc (by simp))
  have hLp : 0 ≤ Lp := by unfold Lp L1 L2; have := Smaj_nonneg; positivity
  set C3 : ℝ := 3 / 2 * Mw + Lp with hC3def
  have hC3 : 0 ≤ C3 := by positivity
  refine ⟨3 * (56 * C3 + Mw), by positivity, ?_⟩
  intro y hy t ht
  set g : ℕ → ℂ := fun n => wPrim .four y (1 / (n : ℂ)) with hg
  set V : ℕ → ℂ := fun a => wPrim .two (1 / (a + y)) 1 with hV
  set K : ℕ → ℂ := fun a => ((a + y : ℝ) : ℂ) ^ (-(3 / 2 : ℂ)) with hK
  set c : ℕ → ℂ := fun a => K a * V a with hc
  have hKreal : ∀ a : ℕ, 1 ≤ a → K a = (((a + y : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
    intro a ha
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    simp only [hK]
    rw [ofReal_cpow (by linarith [hy.1])]; push_cast; ring_nf
  have hVb : ∀ a : ℕ, 1 ≤ a → ‖V a‖ ≤ Mw :=
    fun a ha => norm_wPrim_le .two (par_inv ha hy) one_mem_wdisc (by simp)
  -- Step A
  have stepA : ∀ a : ℕ, 1 ≤ a →
      conj (g (a + 1)) - conj (g a) = -(cexp (-(π * I / 4)) * omega ^ a) * c a := by
    intro a ha
    have h := lemma_theta .four ha hy (t := 1) ⟨zero_le_one, le_rfl⟩
    rw [jIdx_four, cphase_four] at h
    have e1 : (1 : ℂ) / ((a : ℂ) + ((1 : ℝ) : ℂ)) = 1 / (((a + 1 : ℕ)) : ℂ) := by push_cast; ring
    rw [e1] at h
    simp only [hg, hc, hK, hV, ofReal_one] at h ⊢
    rw [h]; ring
  -- Step B
  have stepB : ∀ a : ℕ, 1 ≤ a → ‖c (a + 1) - c a‖ ≤ C3 * (a : ℝ) ^ (-(5 / 2 : ℝ)) := by
    intro a ha
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hay : (a : ℝ) ≤ a + y := by linarith [hy.1]
    have hKd : ‖K (a + 1) - K a‖ ≤ 3 / 2 * (a : ℝ) ^ (-(5 / 2 : ℝ)) := by
      rw [hKreal (a + 1) (by omega), hKreal a ha, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      push_cast
      have hd : ∀ x ∈ Icc ((a : ℝ) + y) (a + 1 + y), HasDerivWithinAt (fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
          (-(3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ) - 1)) (Icc ((a : ℝ) + y) (a + 1 + y)) x := by
        intro x hx
        exact (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))).hasDerivWithinAt
      have hb : ∀ x ∈ Icc ((a : ℝ) + y) (a + 1 + y), ‖-(3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ) - 1)‖
          ≤ 3 / 2 * (a : ℝ) ^ (-(5 / 2 : ℝ)) := by
        intro x hx
        rw [norm_mul, show (-(3 / 2 : ℝ) - 1) = -(5 / 2) by norm_num, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith [hx.1]) _)]
        norm_num
        exact rpow_mono_neg (by linarith) (by linarith [hx.1]) (by norm_num)
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc _ _)
        (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
      simp only [Real.norm_eq_abs] at this
      rw [show (a : ℝ) + 1 + y - (a + y) = 1 by ring, abs_one, mul_one] at this
      rw [show (a : ℝ) + 1 + y = a + 1 + y by ring]; exact this
    have hKa : ‖K a‖ ≤ (a : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [hKreal a ha, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact rpow_mono_neg (by linarith) hay (by norm_num)
    have hVd : ‖V (a + 1) - V a‖ ≤ Lp * (a : ℝ) ^ (-(1 : ℝ)) := by
      have h := wPrim_lip .two (par_inv ha hy) (par_inv (show 1 ≤ a + 1 by omega) hy) one_mem_wdisc
        (by simp)
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hLp)
      have h1 : 0 < (a : ℝ) + y := by linarith
      have h2 : 0 < ((a + 1 : ℕ) : ℝ) + y := by push_cast; linarith
      rw [div_sub_div _ _ h2.ne' h1.ne', abs_div, abs_of_pos (mul_pos h2 h1), Real.rpow_neg_one,
        show 1 * ((a : ℝ) + y) - (((a + 1 : ℕ) : ℝ) + y) * 1 = -1 by push_cast; ring, abs_neg, abs_one,
        div_le_iff₀ (mul_pos h2 h1)]
      have hp : (a : ℝ) ≤ (((a + 1 : ℕ) : ℝ) + y) * ((a : ℝ) + y) := by push_cast; nlinarith [hy.1]
      calc (1 : ℝ) = (a : ℝ)⁻¹ * a := (inv_mul_cancel₀ (by linarith)).symm
        _ ≤ (a : ℝ)⁻¹ * ((((a + 1 : ℕ) : ℝ) + y) * ((a : ℝ) + y)) :=
          mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr (by linarith))
    have e : c (a + 1) - c a = (K (a + 1) - K a) * V (a + 1) + K a * (V (a + 1) - V a) := by
      simp only [hc]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hpow : (a : ℝ) ^ (-(3 / 2 : ℝ)) * (a : ℝ) ^ (-(1 : ℝ)) = (a : ℝ) ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    calc ‖K (a + 1) - K a‖ * ‖V (a + 1)‖ + ‖K a‖ * ‖V (a + 1) - V a‖
        ≤ 3 / 2 * (a : ℝ) ^ (-(5 / 2 : ℝ)) * Mw + (a : ℝ) ^ (-(3 / 2 : ℝ)) * (Lp * (a : ℝ) ^ (-(1 : ℝ))) :=
          add_le_add (mul_le_mul hKd (hVb (a + 1) (by omega)) (norm_nonneg _) (by positivity))
            (mul_le_mul hKa hVd (norm_nonneg _) (by positivity))
      _ = C3 * (a : ℝ) ^ (-(5 / 2 : ℝ)) := by rw [hC3def, ← hpow]; ring
  -- Step C
  have stepC : ∀ N : ℕ, 1 ≤ N → ∀ k : ℕ, ‖c (N + k) - c N‖ ≤ k * (C3 * (N : ℝ) ^ (-(5 / 2 : ℝ))) := by
    intro N hN k
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := stepB (N + k) (by omega)
      have h2 : ((N + k : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) ≤ (N : ℝ) ^ (-(5 / 2 : ℝ)) :=
        rpow_mono_neg (by linarith) (by push_cast; linarith) (by norm_num)
      calc ‖c (N + (k + 1)) - c N‖ ≤ ‖c (N + k + 1) - c (N + k)‖ + ‖c (N + k) - c N‖ := by
            rw [← add_assoc]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ C3 * (N : ℝ) ^ (-(5 / 2 : ℝ)) + k * (C3 * (N : ℝ) ^ (-(5 / 2 : ℝ))) :=
            add_le_add (h1.trans (mul_le_mul_of_nonneg_left h2 hC3)) ih
        _ = ((k + 1 : ℕ) : ℝ) * (C3 * (N : ℝ) ^ (-(5 / 2 : ℝ))) := by push_cast; ring
  have block : ∀ N : ℕ, 1 ≤ N →
      ‖∑ k ∈ Finset.range 8, omega ^ (N + k) * c (N + k)‖ ≤ 28 * (C3 * (N : ℝ) ^ (-(5 / 2 : ℝ))) := by
    intro N hN
    have e : ∑ k ∈ Finset.range 8, omega ^ (N + k) * c (N + k)
        = ∑ k ∈ Finset.range 8, omega ^ (N + k) * (c (N + k) - c N) := by
      have h0 : ∑ k ∈ Finset.range 8, omega ^ (N + k) * c N = 0 := by
        simp_rw [pow_add, mul_assoc]
        rw [← Finset.mul_sum, ← Finset.sum_mul, sum_omega]; simp
      rw [← sub_zero (∑ k ∈ Finset.range 8, omega ^ (N + k) * c (N + k)), ← h0, ← Finset.sum_sub_distrib]
      simp_rw [mul_sub]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ k ∈ Finset.range 8, ‖omega ^ (N + k) * (c (N + k) - c N)‖
        ≤ k * (C3 * (N : ℝ) ^ (-(5 / 2 : ℝ))) := by
      intro k _
      rw [norm_mul, norm_pow, norm_omega, one_pow, one_mul]; exact stepC N hN k
    refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
    rw [← Finset.sum_mul]; simp [Finset.sum_range_succ]; norm_num
  -- Step D
  have stepD : ∀ N : ℕ, 1 ≤ N → ‖g N - g (N + 8)‖ ≤ 28 * (C3 * (N : ℝ) ^ (-(5 / 2 : ℝ))) := by
    intro N hN
    have tele := Finset.sum_range_sub (fun k => conj (g (N + k))) 8
    simp only [add_zero] at tele
    have e : conj (g (N + 8)) - conj (g N)
        = -(cexp (-(π * I / 4))) * ∑ k ∈ Finset.range 8, omega ^ (N + k) * c (N + k) := by
      rw [← tele, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [show N + (k + 1) = (N + k) + 1 by ring, stepA (N + k) (by omega)]; ring
    have hn : ‖g N - g (N + 8)‖ = ‖conj (g (N + 8)) - conj (g N)‖ := by
      rw [← map_sub, RCLike.norm_conj, norm_sub_rev]
    rw [hn, e, norm_mul, norm_neg]
    have : ‖cexp (-(π * I / 4))‖ = 1 := by rw [norm_exp]; simp
    rw [this, one_mul]; exact block N hN
  -- Step E
  have sumbound : ∀ N : ℕ, 1 ≤ N → ∀ J : ℕ,
      ∑ j ∈ Finset.range J, ((N + 8 * j : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) ≤ 2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro N hN J
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : ∀ j ∈ Finset.range J, ((N + 8 * j : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))
        ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * ((((N + 8 * j : ℕ) : ℝ)) ^ 2)⁻¹ := by
      intro j _
      have hpos : (0 : ℝ) < ((N + 8 * j : ℕ) : ℝ) := by positivity
      rw [show (-(5 / 2 : ℝ)) = -(1 / 2) + -2 by norm_num, Real.rpow_add hpos,
        show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two, ← sq]
      exact mul_le_mul_of_nonneg_right (rpow_mono_neg (by linarith) (by push_cast; linarith)
        (by norm_num)) (by positivity)
    have h2 : ∑ j ∈ Finset.range J, ((((N + 8 * j : ℕ) : ℝ)) ^ 2)⁻¹ ≤ 2 / ((N - 1 : ℕ) + 1 : ℝ) := by
      have himg : (Finset.range J).image (fun j => N + 8 * j) ⊆ Finset.Ioo (N - 1) (N + 8 * J) := by
        intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Ioo]; omega
      have hinj : Set.InjOn (fun j => N + 8 * j) (Finset.range J) := by
        intro a _ b _ h; simp at h; omega
      calc ∑ j ∈ Finset.range J, ((((N + 8 * j : ℕ) : ℝ)) ^ 2)⁻¹
          = ∑ i ∈ (Finset.range J).image (fun j => N + 8 * j), (((i : ℕ) : ℝ) ^ 2)⁻¹ :=
            (Finset.sum_image (f := fun i : ℕ => (((i : ℕ) : ℝ) ^ 2)⁻¹) hinj).symm
        _ ≤ ∑ i ∈ Finset.Ioo (N - 1) (N + 8 * J), (((i : ℕ) : ℝ) ^ 2)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
        _ ≤ 2 / ((N - 1 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le _ _
    have h3 : ((N - 1 : ℕ) + 1 : ℝ) = N := by
      rw [Nat.cast_sub hN]; ring
    rw [h3] at h2
    calc ∑ j ∈ Finset.range J, ((N + 8 * j : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))
        ≤ ∑ j ∈ Finset.range J, (N : ℝ) ^ (-(1 / 2 : ℝ)) * ((((N + 8 * j : ℕ) : ℝ)) ^ 2)⁻¹ :=
          Finset.sum_le_sum h1
      _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ j ∈ Finset.range J, ((((N + 8 * j : ℕ) : ℝ)) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * (2 / N) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [show (-(3 / 2 : ℝ)) = -(1 / 2) + -1 by norm_num, Real.rpow_add (by linarith),
            Real.rpow_neg_one]; ring
  have stepE : ∀ N : ℕ, 1 ≤ N → ‖g N‖ ≤ 56 * C3 * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro N hN
    have iter : ∀ J : ℕ, ‖g N‖ ≤ 28 * C3 * ∑ j ∈ Finset.range J, ((N + 8 * j : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))
        + ‖g (N + 8 * J)‖ := by
      intro J
      induction J with
      | zero => simp
      | succ J ih =>
        have h := stepD (N + 8 * J) (by omega)
        rw [show N + 8 * J + 8 = N + 8 * (J + 1) by ring] at h
        have h' : ‖g (N + 8 * J)‖ ≤ ‖g (N + 8 * (J + 1))‖ + 28 * (C3 * ((N + 8 * J : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))) := by
          have := norm_sub_norm_le (g (N + 8 * J)) (g (N + 8 * (J + 1)))
          linarith
        rw [Finset.sum_range_succ]
        linarith
    have hb : ∀ J : ℕ, ‖g N‖ ≤ 56 * C3 * (N : ℝ) ^ (-(3 / 2 : ℝ)) + ‖g (N + 8 * J)‖ := by
      intro J
      have := iter J
      have hs := sumbound N hN J
      nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 28 * C3 by positivity)]
    have hlim : Tendsto (fun J : ℕ => 56 * C3 * (N : ℝ) ^ (-(3 / 2 : ℝ)) + ‖g (N + 8 * J)‖) atTop
        (𝓝 (56 * C3 * (N : ℝ) ^ (-(3 / 2 : ℝ)) + 0)) :=
      tendsto_const_nhds.add (by
        have := (tendsto_wPrim_zero .four hy hN).norm; rw [norm_zero] at this; exact this)
    rw [add_zero] at hlim
    exact ge_of_tendsto' hlim hb
  -- Step F
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0]; simp [wPrim_zero]
  set N : ℕ := ⌊1 / t⌋₊ with hNdef
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ h0]; linarith [ht.2]
  have hN : 1 ≤ N := Nat.le_floor (by exact_mod_cast h1t)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set s : ℝ := 1 / t - N with hs
  have hs0 : 0 ≤ s := by have := Nat.floor_le (show 0 ≤ 1 / t by positivity); linarith
  have hs1 : s ≤ 1 := by have := Nat.lt_floor_add_one (1 / t); linarith
  have ht_eq : (t : ℂ) = 1 / ((N : ℂ) + (s : ℂ)) := by
    have h2 : (N : ℝ) + s = 1 / t := by rw [hs]; ring
    rw [show ((N : ℂ) + (s : ℂ)) = (((N : ℝ) + s : ℝ) : ℂ) by push_cast; ring, h2]
    push_cast; field_simp
  have hL := lemma_theta .four hN hy (t := s) ⟨hs0, hs1⟩
  rw [jIdx_four] at hL
  have hsmem : (s : ℂ) ∈ wdisc := mem_wdisc_of (by simpa using hs0) (by simpa using hs1) (by simp)
  have hnorm : ‖wPrim .four y (t : ℂ)‖ ≤ ‖g N‖ + (N : ℝ) ^ (-(3 / 2 : ℝ)) * Mw := by
    rw [ht_eq, ← RCLike.norm_conj, hL]
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [RCLike.norm_conj]
    · rw [norm_mul, norm_mul, norm_cphase, mul_one, norm_K hN hy]
      exact mul_le_mul (rpow_mono_neg (by linarith) (by linarith [hy.1]) (by norm_num))
        (norm_wPrim_le .two (par_inv hN hy) hsmem (by simp)) (norm_nonneg _) (by positivity)
  have hNt : 1 / (2 * t) ≤ (N : ℝ) := by
    have hfl : 1 / t - 1 ≤ N := by have := Nat.lt_floor_add_one (1 / t); linarith
    rcases le_or_gt t (1 / 2) with htt | htt
    · have : 1 / (2 * t) ≤ 1 / t - 1 := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 / t - 1) * (2 * t) = 2 - 2 * t := by field_simp
        linarith
      linarith
    · have : 1 / (2 * t) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
  have hpow : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 * t ^ (3 / 2 : ℝ) := by
    have h1 : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (1 / (2 * t)) ^ (-(3 / 2 : ℝ)) :=
      rpow_mono_neg (by positivity) hNt (by norm_num)
    have h2 : (1 / (2 * t)) ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (3 / 2 : ℝ) * t ^ (3 / 2 : ℝ) := by
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
        Real.mul_rpow (by norm_num) h0.le]
    have h3 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
      have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (3 / 2 : ℝ)]
    calc (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (1 / (2 * t)) ^ (-(3 / 2 : ℝ)) := h1
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * t ^ (3 / 2 : ℝ) := h2
      _ ≤ 3 * t ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hE := stepE N hN
  calc ‖wPrim .four y (t : ℂ)‖ ≤ 56 * C3 * (N : ℝ) ^ (-(3 / 2 : ℝ)) + (N : ℝ) ^ (-(3 / 2 : ℝ)) * Mw :=
        hnorm.trans (by linarith)
    _ = (56 * C3 + Mw) * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
    _ ≤ (56 * C3 + Mw) * (3 * t ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 3 * (56 * C3 + Mw) * t ^ (3 / 2 : ℝ) := by ring

end RiemannCurve
