import RiemannCurve.Noise3

/-! # The noise estimate, part 4: the posterior mean and the Fisher information

`E[|M_r|² w(y)] = E[w(y) fis(ν_s, r)]`: the Fisher information of the conditional law is the
second moment of the posterior mean of the normalized noise. -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The marginal density of `y`. -/
def pY (y : ℝ) : ℝ := 1 / (Real.log 2 * (1 + y))

theorem pY_pos {y : ℝ} (hy : 0 ≤ y) : 0 < pY y := by
  unfold pY; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity

theorem integrable_fis_term {ν : Measure E} {R : ℝ} (hν : Adm ν R) {r : ℝ} (hr : 0 < r) (v : E) :
    Integrable fun z => mixD ν r z v ^ 2 / mix ν r z := by
  have := hν.fin; have := NeZero.mk hν.ne
  set F : E × E → ℝ := fun p => gk r (p.1 - p.2) * ⟪p.1 - p.2, v⟫ ^ 2 / r ^ 4
  have hFm : AEStronglyMeasurable F (volume.prod ν) := by
    refine Continuous.aestronglyMeasurable ?_; unfold F gk; fun_prop
  have hFi : Integrable F (volume.prod ν) := by
    rw [integrable_prod_iff' hFm]
    refine ⟨Eventually.of_forall fun c => ?_, ?_⟩
    · exact ((integrable_gk_inner_sq hr v).comp_sub_right c).div_const _
    · have : (fun c => ∫ z, ‖F (z, c)‖) = fun _ => r ^ 2 * ‖v‖ ^ 2 / r ^ 4 := by
        funext c
        have e : ∫ z, F (z, c) = r ^ 2 * ‖v‖ ^ 2 / r ^ 4 := by
          simp only [F]
          rw [integral_div, integral_sub_right_eq_self (fun z => gk r z * ⟪z, v⟫ ^ 2) c,
            integral_gk_inner_sq hr]
        rw [← e]; congr 1; funext z
        rw [Real.norm_eq_abs, abs_of_nonneg]
        exact div_nonneg (mul_nonneg (gk_pos hr.ne' _).le (sq_nonneg _)) (by positivity)
      rw [this]; exact integrable_const _
  have hG : Integrable (fun z => ∫ c, F (z, c) ∂ν) := hFi.integral_prod_left
  refine hG.mono' (((continuous_mixD ν hr v).pow 2).div (continuous_mix ν hr) fun z =>
    (mix_pos ν hr z).ne').aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (mix_nonneg ν hr z))]
  exact mixD_sq_div_le ν hr z v

theorem mix_nuS_eq_Hn (P : ℂ →L[ℝ] E) (k : St) {y : ℝ} (hy : y ∈ U01) (r : ℝ) (z : E) :
    mix (nuS P k y U01) r z = Hn P k r y z / pY y := by
  rw [mix_nuS, Hn, eq_div_iff (pY_pos hy.1.le).ne', ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_U01 fun x hx => ?_
  simp only [Kn, dens_eq_rho hy, pY]; ring

theorem mixD_nuS_eq (P : ℂ →L[ℝ] E) (k : St) {y : ℝ} (hy : y ∈ U01) {r : ℝ} (hr : 0 < r) (z v : E) :
    mixD (nuS P k y U01) r z v = -(⟪Nn P k r y z, v⟫ / (r ^ 2 * pY y)) := by
  have hp := pY_pos hy.1.le
  rw [mixD_apply _ hr]
  unfold nuS
  rw [integral_map (measurable_Vf P k y).aemeasurable (by
      have : Continuous fun c : E => gkD r (z - c) v := by unfold gkD gk; fun_prop
      exact this.aestronglyMeasurable),
    integral_lawXa y measurableSet_U01 U01_sub_Ici]
  have hNi : IntegrableOn (fun x => Kn P k r y x z • (z - Vf P k y x)) U01 := by
    have hRb : 0 ≤ Rb P := (norm_nonneg _).trans (norm_Vf_le P k 0 0)
    refine Integrable.of_bound ((measurable_Kn_x P k r y z).smul
      (measurable_const.sub (measurable_Vf P k y))).aestronglyMeasurable
      (1 / Real.log 2 * gc E r * (‖z‖ + Rb P)) ?_
    filter_upwards [ae_restrict_mem measurableSet_U01] with x hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Kn_pos P k hr hx.1.le hy.1.le z)]
    exact mul_le_mul (Kn_le P k hr hx.1.le hy.1.le z) (norm_sub_Vf_le P k y x z) (norm_nonneg _)
      (by have := gc_pos (E := E) hr.ne'; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
  have hinner : ⟪Nn P k r y z, v⟫ = ∫ x in U01, Kn P k r y x z * ⟪z - Vf P k y x, v⟫ := by
    unfold Nn
    have := ((innerSL ℝ v).integral_comp_comm hNi).symm
    simp only [innerSL_apply_apply, inner_smul_right] at this
    rw [real_inner_comm]
    convert this using 2
    funext x; rw [real_inner_comm]
  rw [hinner, ← integral_div, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_U01 fun x hx => ?_
  have hy1 : (1 : ℝ) + y ≠ 0 := by linarith [hy.1]
  have hl := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  simp only [gkD, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, Kn,
    dens_eq_rho hy, pY]
  field_simp

/-- The pointwise identity behind `E |M|² = E fis`. -/
theorem Hn_Mn_sq_eq (P : ℂ →L[ℝ] E) (k : St) {y : ℝ} (hy : y ∈ U01) {r : ℝ} (hr : 0 < r) (z : E) :
    Hn P k r y z * ‖Mn P k r y z‖ ^ 2 = pY y * (r ^ 2 * ∑ i, mixD (nuS P k y U01) r z
      (stdOrthonormalBasis ℝ E i) ^ 2 / mix (nuS P k y U01) r z) := by
  have hH := Hn_pos P k hr hy z
  have hp := pY_pos hy.1.le
  set b := stdOrthonormalBasis ℝ E
  simp only [mixD_nuS_eq P k hy hr, mix_nuS_eq_Hn P k hy r, neg_sq, div_pow]
  have hsum : ∑ i, ⟪Nn P k r y z, b i⟫ ^ 2 = ‖Nn P k r y z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq, real_inner_comm (b i)]
  have e : ∀ i, ⟪Nn P k r y z, b i⟫ ^ 2 / (r ^ 2 * pY y) ^ 2 / (Hn P k r y z / pY y) =
      ⟪Nn P k r y z, b i⟫ ^ 2 / (r ^ 4 * pY y * Hn P k r y z) := fun i => by
    field_simp
  simp only [e, ← Finset.sum_div, hsum]
  unfold Mn
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]
  field_simp

theorem integral_Hn_Mn_sq (P : ℂ →L[ℝ] E) (k : St) {y : ℝ} (hy : y ∈ U01) {r : ℝ} (hr : 0 < r) :
    ∫ z, Hn P k r y z * ‖Mn P k r y z‖ ^ 2 = pY y * fis (nuS P k y U01) r := by
  simp only [Hn_Mn_sq_eq P k hy hr]
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ =>
    integrable_fis_term (adm_nuS P k y) hr _]
  rfl

theorem integrable_Hn_Mn_sq (P : ℂ →L[ℝ] E) (k : St) {y : ℝ} (hy : y ∈ U01) {r : ℝ} (hr : 0 < r) :
    Integrable fun z => Hn P k r y z * ‖Mn P k r y z‖ ^ 2 := by
  simp only [Hn_Mn_sq_eq P k hy hr]
  exact ((integrable_finsetSum _ fun i _ => integrable_fis_term (adm_nuS P k y) hr _).const_mul _).const_mul _

theorem lintegral_dens_x {y : ℝ} (hy : y ∈ U01) :
    ∫⁻ x in U01, ENNReal.ofReal (dens x y) = ENNReal.ofReal (pY y) := by
  rw [show pY y = ∫ x in U01, dens x y from (integral_dens_x hy).symm, ofReal_integral_eq_lintegral_ofReal]
  · refine Integrable.of_bound (by unfold dens; fun_prop : Measurable fun x : ℝ => dens x y).aestronglyMeasurable
      (1 / Real.log 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_U01] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (dens_pos hx.1.le hy.1.le)]
    exact dens_le hx.1.le hy.1.le
  · filter_upwards [ae_restrict_mem measurableSet_U01] with x hx
    exact (dens_pos hx.1.le hy.1.le).le

/-- Conversion of noisy expectations whose conditional averages are known. -/
theorem lintegral_nuR_cond_eq (P : ℂ →L[ℝ] E) (r : ℝ) {F : Om → E → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) {g : St → ℝ → ℝ≥0∞} (hg : ∀ k, Measurable (g k))
    (h : ∀ k, ∀ y ∈ U01, ∫⁻ x in U01, ∫⁻ z, ENNReal.ofReal (Kn P k r y x z) * F (k, (x, y)) z =
      ∫⁻ x in U01, ENNReal.ofReal (dens x y) * g k y) :
    ∫⁻ q, F q.1 (Qn P q) ∂(nuR E r) = ∫⁻ ω, g ω.1 ω.2.2 ∂mS := by
  rw [lintegral_nuR_explicit P r hF]
  have hgm : Measurable fun ω : Om => g ω.1 ω.2.2 := by
    have h2 : Measurable fun p : St × ℝ => g p.1 p.2 := measurable_from_prod_countable_right hg
    exact h2.comp (measurable_fst.prodMk measurable_snd.snd)
  rw [lintegral_mS hgm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hd : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (dens q.1 q.2) := measurable_dens
  have hgk : Measurable fun q : ℝ × ℝ => g (k, q).1 (k, q).2.2 := (hg k).comp measurable_snd
  rw [lintegral_nu hgk]
  have hm : Measurable fun q : ℝ × ℝ => ∫⁻ z, ENNReal.ofReal (Kn P k r q.2 q.1 z) * F (k, (q.1, q.2)) z := by
    have h3 : Measurable fun p : (ℝ × ℝ) × E => ENNReal.ofReal (Kn P k r p.1.2 p.1.1 p.2) *
        F (k, (p.1.1, p.1.2)) p.2 := by
      have hK := (measurable_Kn3 P k r).comp (measurable_fst.snd.prodMk
        (measurable_fst.fst.prodMk measurable_snd) : Measurable fun p : (ℝ × ℝ) × E =>
          ((p.1.2, p.1.1, p.2) : ℝ × ℝ × E))
      have hFF := hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd :
        Measurable fun p : (ℝ × ℝ) × E => (((k, p.1) : Om), p.2))
      exact (ENNReal.measurable_ofReal.comp hK).mul hFF
    exact h3.lintegral_prod_right'
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have hdg : Measurable (Function.uncurry fun (x y : ℝ) => ENNReal.ofReal (dens x y) * g k y) :=
    hd.mul ((hg k).comp measurable_snd)
  rw [lintegral_lintegral_swap (f := fun x y => ENNReal.ofReal (dens x y) * g k y) hdg.aemeasurable]
  exact setLIntegral_congr_fun measurableSet_U01 fun y hy => h k y hy

/-- **The second moment of the posterior mean is the Fisher information.** -/
theorem lintegral_wMn2 (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) {w : ℝ → ℝ} (hw : Measurable w)
    (hw0 : ∀ y, 0 ≤ w y) :
    ∫⁻ q, ENNReal.ofReal (w q.1.2.2 * ‖Mn P q.1.1 r q.1.2.2 (Qn P q)‖ ^ 2) ∂(nuR E r) =
      ∫⁻ ω, ENNReal.ofReal (w ω.2.2 * FisS P r ω) ∂mS := by
  have hF : Measurable (Function.uncurry fun (ω : Om) (z : E) =>
      ENNReal.ofReal (w ω.2.2 * ‖Mn P ω.1 r ω.2.2 z‖ ^ 2)) :=
    measurable_state_fun (G := fun k p => ENNReal.ofReal (w p.1 * ‖Mn P k r p.1 p.2‖ ^ 2))
      fun k => ENNReal.measurable_ofReal.comp ((hw.comp measurable_fst).mul
        ((measurable_Mn2 P k r).norm.pow_const 2))
  refine lintegral_nuR_cond_eq P r hF (g := fun k y => ENNReal.ofReal (w y * fis (nuS P k y U01) r))
    (fun k => ?_) fun k y hy => ?_
  · have h := measurable_FisS (E := E) P hr
    have h2 : Measurable fun y : ℝ => FisS P r (k, (0, y)) := h.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))
    exact ENNReal.measurable_ofReal.comp (hw.mul h2)
  · have hMm : Measurable fun z : E => ENNReal.ofReal (w y * ‖Mn P k r y z‖ ^ 2) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_Mn_z P k r y).norm.pow_const 2))
    have hKm : Measurable fun p : ℝ × E => ENNReal.ofReal (Kn P k r y p.1 p.2) :=
      ENNReal.measurable_ofReal.comp (measurable_Kn_xz P k r y)
    rw [lintegral_lintegral_swap ((hKm.mul (hMm.comp measurable_snd)).aemeasurable)]
    have e1 : ∀ z, ∫⁻ x in U01, ENNReal.ofReal (Kn P k r y x z) * ENNReal.ofReal (w y * ‖Mn P k r y z‖ ^ 2) =
        ENNReal.ofReal (w y) * ENNReal.ofReal (Hn P k r y z * ‖Mn P k r y z‖ ^ 2) := fun z => by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      have := lintegral_x_Kn_pow P k hr hy.1.le z 0
      simp only [pow_zero, mul_one, Wpm_zero] at this
      rw [this, ← ENNReal.ofReal_mul (Hn_pos P k hr hy z).le, ← ENNReal.ofReal_mul (hw0 y)]
      congr 1; ring
    simp only [e1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_Hn_Mn_sq P k hy hr) (Eventually.of_forall fun z =>
        mul_nonneg (Hn_pos P k hr hy z).le (sq_nonneg _)),
      integral_Hn_Mn_sq P k hy hr, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_dens_x hy,
      ← ENNReal.ofReal_mul (hw0 y), ← ENNReal.ofReal_mul (pY_pos hy.1.le).le]
    congr 1; ring

theorem lintegral_Mn2_le (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    ∫⁻ q, ENNReal.ofReal (‖Mn P q.1.1 r q.1.2.2 (Qn P q)‖ ^ 2) ∂(nuR E r) ≤ ENNReal.ofReal (finrank ℝ E) := by
  have h := lintegral_wMn2 P hr (w := fun _ => 1) measurable_const fun _ => zero_le_one
  simp only [one_mul] at h
  rw [h]
  calc ∫⁻ ω, ENNReal.ofReal (FisS P r ω) ∂mS ≤ ∫⁻ ω, ENNReal.ofReal (finrank ℝ E) ∂mS :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (FisS_le P hr ω)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

end RiemannCurve
