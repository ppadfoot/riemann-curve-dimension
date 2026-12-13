import RiemannCurve.Noise13
import RiemannCurve.Determine

/-! # The entropy theorem (Theorem 5.1)

For the planar observation the conditional covariance has rank zero, so the digit is a Borel
function of `(s, V)` and good codings have arbitrarily small cost.  For a real observation
`ℓ ≠ 0` the covariance has full rank, and the coding cost at noise level `r` tends to `χ/4`. -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

theorem Elog_pos : 0 < Elog := by
  have hm : Measurable fun ω : Om => log ((aOf ω : ℝ) + ω.2.2) :=
    Real.measurable_log.comp (((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp measurable_aOf).add
      measurable_snd.snd)
  have hi : Integrable (fun ω : Om => log ((aOf ω : ℝ) + ω.2.2)) mS := by
    have h1 := integrable_log_digit
    refine h1.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_U01] with ω ⟨hx, hy⟩
    have ha : (1 : ℝ) ≤ aOf ω := by exact_mod_cast gdig_pos' hx
    rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg (by linarith [hy.1]))]
    exact log_le_log (by linarith [hy.1]) (by linarith [hy.2])
  have hpos : ∀ᵐ ω ∂mS, 0 < log ((aOf ω : ℝ) + ω.2.2) := by
    filter_upwards [ae_U01] with ω ⟨hx, hy⟩
    have ha : (1 : ℝ) ≤ aOf ω := by exact_mod_cast gdig_pos' hx
    exact log_pos (by linarith [hy.1])
  unfold Elog
  rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun ω h => h.le) hi]
  have : Function.support (fun ω : Om => log ((aOf ω : ℝ) + ω.2.2)) =ᵐ[mS] (univ : Set Om) := by
    filter_upwards [hpos] with ω hω
    simp only [eq_iff_iff]
    exact ⟨fun _ => trivial, fun _ => hω.ne'⟩
  rw [measure_congr this, measure_univ]; exact one_pos

theorem chi_pos : 0 < chi := by rw [chi_eq]; linarith [Elog_pos]

/-! ### The planar observation: rank zero -/

theorem inner_one_re (z : ℂ) : ⟪z, (1 : ℂ)⟫ = z.re := by
  rw [Complex.inner]; simp

theorem inner_I_im (z : ℂ) : ⟪z, Complex.I⟫ = z.im := by
  rw [Complex.inner]; simp

theorem Gc_PV_zero : Gc PV Complex.orthonormalBasisOneI 0 = G1 := by
  funext ω; simp [Gc, G1, inner_one_re]

theorem Gc_PV_one : Gc PV Complex.orthonormalBasisOneI 1 = G2 := by
  funext ω; simp [Gc, G2, inner_I_im]

/-- A positive lower bound for a positive definite `2 × 2` quadratic form. -/
theorem quad_two_ge {a b c x y : ℝ} (ha : 0 < a) (hd : 0 < a * c - b ^ 2) :
    (a * c - b ^ 2) / (a + c) * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (a * x + b * y), sq_nonneg (b * x + c * y)]

/-- **Rank zero for the planar observation.** -/
theorem rank_zero_two : ∀ᵐ ω ∂mS, C11 ω = 0 ∧ C12 ω = 0 ∧ C22 ω = 0 := by
  rcases rank_dichotomy_two with h | h
  · exact h
  exfalso
  have hC00 : Cv PV Complex.orthonormalBasisOneI 0 0 = C11 := by simp only [Cv, Gc_PV_zero]; rfl
  have hC01 : Cv PV Complex.orthonormalBasisOneI 0 1 = C12 := by
    simp only [Cv, Gc_PV_zero, Gc_PV_one]; rfl
  have hC10 : Cv PV Complex.orthonormalBasisOneI 1 0 = C12 := by
    simp only [Cv, Gc_PV_zero, Gc_PV_one]; exact ccov_comm _ _
  have hC11 : Cv PV Complex.orthonormalBasisOneI 1 1 = C22 := by simp only [Cv, Gc_PV_one]; rfl
  set lam : Om → ℝ := fun ω => (C11 ω * C22 ω - C12 ω ^ 2) / (C11 ω + C22 ω)
  have m11 := (sm_C11.mono (sigV_le PV)).measurable
  have m12 := (sm_C12.mono (sigV_le PV)).measurable
  have m22 := (sm_C22.mono (sigV_le PV)).measurable
  have hlm : Measurable lam := ((m11.mul m22).sub (m12.pow_const 2)).div (m11.add m22)
  have hfis := fis_tendsto_zero PV Complex.orthonormalBasisOneI (lam := lam) hlm (by
    filter_upwards [h] with ω ⟨h1, h2⟩
    have hc : 0 < C22 ω := by nlinarith [sq_nonneg (C12 ω)]
    refine ⟨div_pos h2 (by linarith), fun v => ?_⟩
    simp only [Fin.sum_univ_two, hC00, hC01, hC10, hC11, Complex.coe_orthonormalBasisOneI,
      Matrix.cons_val_zero, Matrix.cons_val_one, inner_one_re, inner_I_im]
    ring_nf
    have hn : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hn]
    have := quad_two_ge (x := v.re) (y := v.im) h1 h2
    nlinarith)
  have hB := Bbar_tendsto PV hfis
  have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ), Bbar PV r ≤ chi :=
    eventually_nhdsWithin_of_forall fun r hr => Bbar_le_chi PV hr
  have hlim := le_of_tendsto hB hle
  rw [Complex.finrank_real_complex, EL_eq, chi_eq] at hlim
  push_cast at hlim
  linarith [Elog_pos]

/-- **Good codings for the planar observation** have arbitrarily small cost. -/
theorem exists_coding_two {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (η : ℝ) (g : St → ℕ → ℝ × ℂ → ℝ), 0 < η ∧ η ≤ 1 / 2 ∧ (∀ k c, Continuous (g k c)) ∧
      ∫ ω, -log (psiD K η g (aOf ω - 1) (obsMap PV ω)) ∂mS ≤ ε := by
  obtain ⟨ξ, hξm, hξ⟩ := x_determined_two rank_zero_two
  refine exists_coding_small PV (α := fun p => gdig (ξ p)) (measurable_gdig.comp hξm) ?_ hε
  filter_upwards [hξ] with ω hω
  simp only [aOf]; rw [hω]

/-! ### A real observation: full rank -/

section Real

variable (ℓ : ℂ →L[ℝ] ℝ)

theorem Gc_real : Gc ℓ (OrthonormalBasis.singleton (Fin 1) ℝ) 0 = obsG ℓ := by
  funext ω; simp [Gc, OrthonormalBasis.singleton_apply]

/-- **Full rank for a real observation.** -/
theorem rank_full_one (hℓ : ℓ ≠ 0) : ∀ᵐ ω ∂mS, 0 < cvar mS (sigV ℓ) (obsG ℓ) ω := by
  rcases rank_dichotomy_one ℓ with h | h
  · exfalso
    obtain ⟨ξ, hξm, hξ⟩ := x_determined_one hℓ h
    have hc := ccost_tendsto_zero ℓ (α := fun p => gdig (ξ p)) (measurable_gdig.comp hξm) (by
      filter_upwards [hξ] with ω hω
      simp only [aOf]; rw [hω])
    have hB : Tendsto (Bbar ℓ) (𝓝[>] 0) (𝓝 chi) := by
      have e : ∀ᶠ r in 𝓝[>] (0 : ℝ), chi - ∫ ω, ccost ℓ r ω ∂mS = Bbar ℓ r :=
        eventually_nhdsWithin_of_forall fun r hr => by rw [integral_ccost ℓ hr]; ring
      have := (tendsto_const_nhds (x := chi)).sub hc
      rw [sub_zero] at this
      exact this.congr' e
    have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ), Bbar ℓ r ≤ finrank ℝ ℝ * EL :=
      eventually_nhdsWithin_of_forall fun r hr => Bbar_le_EL ℓ hr
    have hlim := le_of_tendsto hB hle
    rw [Module.finrank_self, EL_eq, chi_eq] at hlim
    push_cast at hlim
    linarith [Elog_pos]
  · exact h

/-- **The coding cost of a real observation tends to `χ/4`.** -/
theorem ccost_tendsto_quarter (hℓ : ℓ ≠ 0) :
    Tendsto (fun r => ∫ ω, ccost ℓ r ω ∂mS) (𝓝[>] 0) (𝓝 (chi / 4)) := by
  have hCv : Cv ℓ (OrthonormalBasis.singleton (Fin 1) ℝ) 0 0 = cvar mS (sigV ℓ) (obsG ℓ) := by
    rw [Cv, Gc_real, cvar_eq_ccov]
  have hlm : Measurable (cvar mS (sigV ℓ) (obsG ℓ)) :=
    ((stronglyMeasurable_cvar (μ := mS) (m := sigV ℓ) _).mono (sigV_le ℓ)).measurable
  have hfis := fis_tendsto_zero ℓ (OrthonormalBasis.singleton (Fin 1) ℝ) (lam := cvar mS (sigV ℓ) (obsG ℓ)) hlm (by
    filter_upwards [rank_full_one ℓ hℓ] with ω hω
    refine ⟨hω, fun v => ?_⟩
    have h1 : ⟪v, (1 : ℝ)⟫ = v := by simp [RCLike.inner_apply]
    simp only [Fintype.sum_unique, Fin.default_eq_zero, hCv, OrthonormalBasis.singleton_apply, h1,
      Real.norm_eq_abs, sq_abs]
    nlinarith)
  have hB := Bbar_tendsto ℓ hfis
  rw [Module.finrank_self, Nat.cast_one, one_mul] at hB
  have e : ∀ᶠ r in 𝓝[>] (0 : ℝ), chi - Bbar ℓ r = ∫ ω, ccost ℓ r ω ∂mS :=
    eventually_nhdsWithin_of_forall fun r hr => by rw [integral_ccost ℓ hr]
  have h := (tendsto_const_nhds (x := chi)).sub hB
  have hval : chi - EL = chi / 4 := by rw [chi_eq, EL_eq]; ring
  rw [hval] at h
  exact h.congr' e

end Real

end RiemannCurve
