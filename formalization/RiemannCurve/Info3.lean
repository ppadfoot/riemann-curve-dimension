import RiemannCurve.Info2
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # The digit coding cost at a positive noise level

`ccost P r ω` is the expected value of `-log P(a | s, Q_r)` given `(s, x)`.  Its average equals
`χ - B̄(r)`, where `χ = E[-log p_a(y)]` and
`B̄(r) = E H(Q_r|s) - E H(Q_{r y^{-3/2}}|s) + d·E L`. -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

/-! ### Integrability under the stationary measure -/

theorem nu_le_smul : nu ≤ ENNReal.ofReal (1 / Real.log 2) • volume.restrict (U01 ×ˢ U01) := by
  rw [nu, ← withDensity_const]
  refine withDensity_mono (ae_restrict_of_forall_mem (measurableSet_U01.prod measurableSet_U01)
    fun q hq => ENNReal.ofReal_le_ofReal ?_)
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold dens
  have hq0 : 0 < 1 + q.1 * q.2 := by nlinarith [hq.1.1, hq.2.1, mul_pos hq.1.1 hq.2.1]
  rw [div_le_div_iff₀ (mul_pos hl (pow_pos hq0 2)) hl]
  have : 1 ≤ (1 + q.1 * q.2) ^ 2 := by nlinarith [hq.1.1, hq.2.1, mul_pos hq.1.1 hq.2.1]
  nlinarith

theorem integrable_nu_of {g : ℝ × ℝ → ℝ} (hg : Integrable g (volume.restrict (U01 ×ˢ U01))) :
    Integrable g nu :=
  (hg.smul_measure ENNReal.ofReal_ne_top).mono_measure nu_le_smul

theorem integrableOn_log_U01 : IntegrableOn log U01 := by
  have h := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).1
  exact h.mono_set (fun x hx => ⟨hx.1, hx.2.le⟩)

instance : IsFiniteMeasure (volume.restrict (U01 : Set ℝ)) :=
  isFiniteMeasure_restrict.2 (by rw [show (U01 : Set ℝ) = Ioo 0 1 from rfl, Real.volume_Ioo]; simp)

theorem integrable_log_snd_nu : Integrable (fun q : ℝ × ℝ => log q.2) nu := by
  refine integrable_nu_of ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integrableOn_log_U01.comp_snd _

theorem integrable_log_fst_nu : Integrable (fun q : ℝ × ℝ => log q.1) nu := by
  refine integrable_nu_of ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integrableOn_log_U01.comp_fst _

theorem integrable_log_y : Integrable (fun ω : Om => log ω.2.2) mS :=
  integrable_log_snd_nu.comp_snd unifSt

theorem integrable_log_x : Integrable (fun ω : Om => log ω.2.1) mS :=
  integrable_log_fst_nu.comp_snd unifSt

/-- `log(a + 2) ≤ log 3 - log x` for `x ∈ (0,1)`. -/
theorem log_digit_le {x : ℝ} (hx : x ∈ U01) : log ((gdig x : ℝ) + 2) ≤ log 3 - log x := by
  have h1 : (gdig x : ℝ) ≤ 1 / x := Nat.floor_le (by have := hx.1; positivity)
  have h2 : (gdig x : ℝ) + 2 ≤ 3 / x := by
    have : 2 ≤ 2 / x := by rw [le_div_iff₀ hx.1]; linarith [hx.2]
    calc (gdig x : ℝ) + 2 ≤ 1 / x + 2 / x := by linarith
      _ = 3 / x := by ring
  rw [← log_div (by norm_num) hx.1.ne']
  exact log_le_log (by positivity) h2

theorem log_digit_nonneg (x : ℝ) : 0 ≤ log ((gdig x : ℝ) + 2) :=
  log_nonneg (by have := (gdig x).cast_nonneg (α := ℝ); linarith)

theorem integrable_log_digit : Integrable (fun ω : Om => log ((aOf ω : ℝ) + 2)) mS := by
  have hm : Measurable fun ω : Om => log ((aOf ω : ℝ) + 2) :=
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_aOf |>.add_const 2).log
  refine ((integrable_const (log 3)).sub integrable_log_x).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_U01] with ω ⟨hx, _⟩
  rw [Real.norm_eq_abs, show aOf ω = gdig ω.2.1 from rfl, abs_of_nonneg (log_digit_nonneg ω.2.1)]
  exact log_digit_le hx

/-! ### Gaussian averages of log-densities -/

section Avg
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `∫ gk_ρ(ζ) (1 + ‖w + ζ‖²) dζ ≤ 1 + 2‖w‖² + 2dρ²`. -/
theorem integral_gk_quad_le {ρ : ℝ} (hρ : 0 < ρ) (w : E) :
    ∫ ζ, gk ρ ζ * (1 + ‖w + ζ‖ ^ 2) ≤ 1 + 2 * ‖w‖ ^ 2 + 2 * finrank ℝ E * ρ ^ 2 := by
  have hi : Integrable fun ζ : E => gk ρ ζ * (1 + 2 * ‖w‖ ^ 2) + 2 * (gk ρ ζ * ‖ζ‖ ^ 2) :=
    ((integrable_gk hρ).mul_const _).add ((integrable_gk_norm_sq hρ).const_mul 2)
  calc ∫ ζ, gk ρ ζ * (1 + ‖w + ζ‖ ^ 2) ≤ ∫ ζ, (gk ρ ζ * (1 + 2 * ‖w‖ ^ 2) + 2 * (gk ρ ζ * ‖ζ‖ ^ 2)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun ζ =>
          mul_nonneg (gk_pos hρ.ne' _).le (by positivity)) hi (Eventually.of_forall fun ζ => ?_)
        have h1 := norm_add_le w ζ
        have h2 : ‖w + ζ‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * ‖ζ‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖w‖ - ‖ζ‖)]
        have hg := gk_pos hρ.ne' ζ
        simp only; nlinarith
    _ = 1 + 2 * ‖w‖ ^ 2 + 2 * finrank ℝ E * ρ ^ 2 := by
        rw [integral_add ((integrable_gk hρ).mul_const _) ((integrable_gk_norm_sq hρ).const_mul 2),
          integral_mul_const, integral_const_mul, integral_gk hρ, integral_gk_norm_sq hρ]; ring

theorem integrable_gk_logmix {ν : Measure E} [IsProbabilityMeasure ν] {R : ℝ} (hν : Adm ν R)
    {ρ : ℝ} (hρ : 0 < ρ) (w : E) : Integrable fun ζ => gk ρ ζ * log (mix ν ρ (w + ζ)) := by
  have := NeZero.mk hν.ne
  have hb : ∀ ζ, |gk ρ ζ * log (mix ν ρ (w + ζ))| ≤
      (|log (gc E ρ)| + (R ^ 2 + 1) / ρ ^ 2) * (gk ρ ζ * (1 + ‖w + ζ‖ ^ 2)) := fun ζ => by
    have h := abs_log_mix_le hν hρ (w + ζ)
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_mul] at h
    rw [abs_mul, abs_of_pos (gk_pos hρ.ne' ζ)]
    have h1z : (1 : ℝ) ≤ 1 + ‖w + ζ‖ ^ 2 := by nlinarith [sq_nonneg ‖w + ζ‖]
    have hg := gk_pos hρ.ne' ζ
    calc gk ρ ζ * |log (mix ν ρ (w + ζ))| ≤ gk ρ ζ * (|log (gc E ρ)| + (R ^ 2 + 1) / ρ ^ 2 *
          (1 + ‖w + ζ‖ ^ 2)) := by gcongr
      _ ≤ _ := by
          have : |log (gc E ρ)| ≤ |log (gc E ρ)| * (1 + ‖w + ζ‖ ^ 2) :=
            le_mul_of_one_le_right (abs_nonneg _) h1z
          nlinarith
  have hq : Integrable fun ζ : E => gk ρ ζ * (1 + ‖w + ζ‖ ^ 2) := by
    refine (((integrable_gk hρ).mul_const (1 + 2 * ‖w‖ ^ 2)).add
      ((integrable_gk_norm_sq hρ).const_mul 2)).mono' (by unfold gk; fun_prop)
      (Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gk_pos hρ.ne' _).le (by positivity))]
    have h1 := norm_add_le w ζ
    have h2 : ‖w + ζ‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * ‖ζ‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖w‖ - ‖ζ‖)]
    have hg := gk_pos hρ.ne' ζ
    simp only [Pi.add_apply]; nlinarith
  refine (hq.const_mul (|log (gc E ρ)| + (R ^ 2 + 1) / ρ ^ 2)).mono'
    ((by unfold gk; fun_prop : Measurable fun ζ : E => gk ρ ζ).mul
    ((continuous_logmix ν hρ).measurable.comp (measurable_const.add measurable_id))).aestronglyMeasurable
    (Eventually.of_forall fun ζ => ?_)
  rw [Real.norm_eq_abs]; exact hb ζ

/-- Bound on the Gaussian average of the log-density. -/
theorem abs_integral_gk_logmix_le {ν : Measure E} [IsProbabilityMeasure ν] {R : ℝ}
    (hν : Adm ν R) {ρ : ℝ} (hρ : 0 < ρ) {w : E} (hw : ‖w‖ ≤ R) :
    |∫ ζ, gk ρ ζ * log (mix ν ρ (w + ζ))| ≤
      |log (gc E ρ)| + (R ^ 2 + 1) / ρ ^ 2 * (1 + 2 * R ^ 2 + 2 * finrank ℝ E * ρ ^ 2) := by
  have := NeZero.mk hν.ne
  have hq : Integrable fun ζ : E => gk ρ ζ * (1 + ‖w + ζ‖ ^ 2) := by
    refine (((integrable_gk hρ).mul_const (1 + 2 * ‖w‖ ^ 2)).add
      ((integrable_gk_norm_sq hρ).const_mul 2)).mono' (by unfold gk; fun_prop)
      (Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gk_pos hρ.ne' _).le (by positivity))]
    have h1 := norm_add_le w ζ
    have h2 : ‖w + ζ‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * ‖ζ‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖w‖ - ‖ζ‖)]
    have hg := gk_pos hρ.ne' ζ
    simp only [Pi.add_apply]; nlinarith
  refine (abs_integral_le_integral_abs).trans ?_
  have hi2 : Integrable fun ζ : E => |log (gc E ρ)| * gk ρ ζ +
      (R ^ 2 + 1) / ρ ^ 2 * (gk ρ ζ * (1 + ‖w + ζ‖ ^ 2)) :=
    ((integrable_gk hρ).const_mul _).add (hq.const_mul _)
  calc ∫ ζ, |gk ρ ζ * log (mix ν ρ (w + ζ))| ≤ ∫ ζ, (|log (gc E ρ)| * gk ρ ζ +
        (R ^ 2 + 1) / ρ ^ 2 * (gk ρ ζ * (1 + ‖w + ζ‖ ^ 2))) := by
        refine integral_mono (integrable_gk_logmix hν hρ w).abs hi2 fun ζ => ?_
        have h := abs_log_mix_le hν hρ (w + ζ)
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_mul] at h
        rw [abs_mul, abs_of_pos (gk_pos hρ.ne' ζ)]
        have hg := gk_pos hρ.ne' ζ
        calc gk ρ ζ * |log (mix ν ρ (w + ζ))| ≤ gk ρ ζ * (|log (gc E ρ)| + (R ^ 2 + 1) / ρ ^ 2 *
              (1 + ‖w + ζ‖ ^ 2)) := by gcongr
          _ = _ := by ring
    _ = |log (gc E ρ)| + (R ^ 2 + 1) / ρ ^ 2 * ∫ ζ, gk ρ ζ * (1 + ‖w + ζ‖ ^ 2) := by
        rw [integral_add ((integrable_gk hρ).const_mul _) (hq.const_mul _), integral_const_mul,
          integral_const_mul, integral_gk hρ, mul_one]
    _ ≤ _ := by
        gcongr
        refine (integral_gk_quad_le hρ w).trans ?_
        have : ‖w‖ ^ 2 ≤ R ^ 2 := by have := norm_nonneg w; nlinarith
        linarith

/-- Gaussian change of scale inside the average. -/
theorem integral_gk_smul_arg {r l : ℝ} (hr : 0 < r) (hl : 0 < l) (f : E → ℝ) :
    ∫ ζ, gk r ζ * f (l⁻¹ • ζ) = ∫ ζ, gk (r / l) ζ * f ζ := by
  have h := Measure.integral_comp_smul (volume : Measure E) (fun ζ => gk r ζ * f (l⁻¹ • ζ)) l
  simp only [smul_eq_mul] at h
  rw [show (fun ζ : E => gk r (l • ζ) * f (l⁻¹ • l • ζ)) = fun ζ =>
    l ^ (-(finrank ℝ E : ℝ)) * (gk (r / l) ζ * f ζ) from funext fun ζ => by
      rw [gk_smul hr hl, inv_smul_smul₀ hl.ne']; ring, integral_const_mul] at h
  rw [abs_of_pos (inv_pos.2 (pow_pos hl _))] at h
  have hld : l ^ (-(finrank ℝ E : ℝ)) = (l ^ finrank ℝ E)⁻¹ := by
    rw [rpow_neg hl.le, rpow_natCast]
  rw [hld] at h
  have hne : (l ^ finrank ℝ E) ≠ 0 := pow_ne_zero _ hl.ne'
  field_simp at h
  rw [h, one_div]

end Avg

/-! ### The coding cost -/

section Cost
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The contraction factor `e^{-L} = (a+y)^{-3/2}`. -/
def sclΩ (ω : Om) : ℝ := ((aOf ω : ℝ) + ω.2.2) ^ (-(3 / 2 : ℝ))
/-- `L = (3/2) log(a+y)`. -/
def Lω (ω : Om) : ℝ := 3 / 2 * log ((aOf ω : ℝ) + ω.2.2)
/-- The digit probability `p_a(y)`. -/
def pΩ (ω : Om) : ℝ := pdig (aOf ω - 1) ω.2.2
/-- The noise level `r y^{-3/2}`. -/
def ρS (r : ℝ) (ω : Om) : ℝ := r * ω.2.2 ^ (-(3 / 2 : ℝ))

/-- The density of the digit-`a` piece of the noisy observation. -/
def mixPc (P : ℂ →L[ℝ] E) (r : ℝ) (ω : Om) (z : E) : ℝ := mix (nuS P ω.1 ω.2.2 (Ia (aOf ω - 1))) r z

/-- **Coding cost**: `E[-log P(a | s, Q_r) | s, x]`. -/
def ccost (P : ℂ →L[ℝ] E) (r : ℝ) (ω : Om) : ℝ :=
  ∫ ζ, gk r ζ * (log (mix (nuS P ω.1 ω.2.2 U01) r (obsV P ω + ζ)) - log (mixPc P r ω (obsV P ω + ζ)))

theorem sclΩ_pos {ω : Om} (hx : ω.2.1 ∈ U01) (hy : ω.2.2 ∈ U01) : 0 < sclΩ ω := by
  have h1 : (1 : ℝ) ≤ aOf ω := by exact_mod_cast gdig_pos' hx
  exact rpow_pos_of_pos (by linarith [hy.1]) _

theorem obsV_rel_pt (P : ℂ →L[ℝ] E) {ω : Om} (hx : ω.2.1 ∈ U01) (hy : ω.2.2 ∈ U01) :
    obsV P ω = cTerm P ω + sclΩ ω • obsV P (Smap ω) := by
  have ha := gdig_pos' hx
  have ht := gauss_mem' hx
  have e := V_rel ω.1 ha ⟨hy.1.le, hy.2.le⟩ ⟨ht.1, ht.2.le⟩
  rw [gauss_inv' hx] at e
  simp only [obsV, cTerm, aOf, Smap, SmapG, sclΩ]
  rw [e, map_add, ← Complex.real_smul, map_smul]

/-- The digit piece is a rescaled copy of the law at the next state. -/
theorem mixPc_eq (P : ℂ →L[ℝ] E) {ω : Om} (hx : ω.2.1 ∈ U01) (hy : ω.2.2 ∈ U01) {r : ℝ}
    (hr : 0 < r) (ζ : E) :
    mixPc P r ω (obsV P ω + ζ) = pΩ ω * (sclΩ ω ^ (-(finrank ℝ E : ℝ)) *
      mix (nuS P (Smap ω).1 (Smap ω).2.2 U01) (r / sclΩ ω) (obsV P (Smap ω) + (sclΩ ω)⁻¹ • ζ)) := by
  have ha := gdig_pos' hx
  have hsc := sclΩ_pos hx hy
  set n := aOf ω - 1 with hn
  have hn1 : n + 1 = aOf ω := Nat.sub_add_cancel ha
  have hcast : (n : ℝ) + 1 = aOf ω := by exact_mod_cast hn1
  unfold mixPc
  rw [← hn, nuS_Ia_eq P ω.1 hy n, mix_smul, ENNReal.toReal_ofReal (pdig_pos n hy.1.le).le]
  have hs : ((n : ℝ) + 1 + ω.2.2) ^ (-(3 / 2 : ℝ)) = sclΩ ω := by rw [sclΩ, hcast]
  rw [hs, mix_map_affine _ hr hsc]
  have hk : step (n + 1) ω.1 = (Smap ω).1 := by rw [hn1]; rfl
  have hyb : bb n ω.2.2 = (Smap ω).2.2 := by
    simp only [bb, Smap, SmapG]; rw [hcast]; rfl
  have hc : P (Fy 0 ω.1 ω.2.2 (1 / ((n : ℝ) + 1))) = cTerm P ω := by
    simp only [cTerm]; rw [hcast]
  rw [hk, hyb, hc, pΩ]
  congr 3
  rw [obsV_rel_pt P hx hy, add_sub_right_comm, add_sub_cancel_left, smul_add,
    inv_smul_smul₀ hsc.ne']

theorem integrable_gk_const_add {ρ : ℝ} (hρ : 0 < ρ) {c : ℝ} {f : E → ℝ}
    (hf : Integrable fun ζ => gk ρ ζ * f ζ) : Integrable fun ζ => gk ρ ζ * (c + f ζ) := by
  have : (fun ζ => gk ρ ζ * (c + f ζ)) = fun ζ => c * gk ρ ζ + gk ρ ζ * f ζ := by funext ζ; ring
  rw [this]; exact ((integrable_gk hρ).const_mul c).add hf

/-- The coding cost in terms of the averaged log-densities at `s` and at the next state. -/
theorem ccost_eq (P : ℂ →L[ℝ] E) {ω : Om} (hx : ω.2.1 ∈ U01) (hy : ω.2.2 ∈ U01) {r : ℝ}
    (hr : 0 < r) :
    ccost P r ω = Phi P r ω - (log (pΩ ω) + finrank ℝ E * Lω ω + Phi P (r / sclΩ ω) (Smap ω)) := by
  have hsc := sclΩ_pos hx hy
  have ha : (1 : ℝ) ≤ aOf ω := by exact_mod_cast gdig_pos' hx
  have hrs : 0 < r / sclΩ ω := div_pos hr hsc
  have hp : 0 < pΩ ω := pdig_pos _ hy.1.le
  set ν' := nuS P (Smap ω).1 (Smap ω).2.2 U01
  have hν' := adm_nuS P (Smap ω).1 (Smap ω).2.2
  have hlogpc : ∀ ζ : E, log (mixPc P r ω (obsV P ω + ζ)) = (log (pΩ ω) + finrank ℝ E * Lω ω) +
      log (mix ν' (r / sclΩ ω) (obsV P (Smap ω) + (sclΩ ω)⁻¹ • ζ)) := fun ζ => by
    have hm := mix_pos ν' hrs (obsV P (Smap ω) + (sclΩ ω)⁻¹ • ζ)
    rw [mixPc_eq P hx hy hr ζ, log_mul hp.ne' (by positivity), log_mul (by positivity) hm.ne',
      log_rpow hsc, sclΩ, log_rpow (by linarith [hy.1]), Lω]
    ring
  have hfull := integrable_gk_logmix (adm_nuS P ω.1 ω.2.2) hr (obsV P ω)
  have hsc_int : Integrable fun ζ : E => gk r ζ *
      log (mix ν' (r / sclΩ ω) (obsV P (Smap ω) + (sclΩ ω)⁻¹ • ζ)) := by
    have h := integrable_gk_logmix hν' hrs (obsV P (Smap ω))
    have h2 := (h.comp_smul (R := (sclΩ ω)⁻¹) (inv_ne_zero hsc.ne')).const_mul
      (sclΩ ω ^ (-(finrank ℝ E : ℝ)))
    refine h2.congr (Eventually.of_forall fun ζ => ?_)
    simp only
    rw [show gk r ζ = gk r (sclΩ ω • (sclΩ ω)⁻¹ • ζ) by rw [smul_inv_smul₀ hsc.ne'],
      gk_smul hr hsc]
    ring
  unfold ccost
  have e1 : (fun ζ => gk r ζ * (log (mix (nuS P ω.1 ω.2.2 U01) r (obsV P ω + ζ)) -
      log (mixPc P r ω (obsV P ω + ζ)))) = fun ζ => gk r ζ * log (mix (nuS P ω.1 ω.2.2 U01) r
        (obsV P ω + ζ)) - gk r ζ * ((log (pΩ ω) + finrank ℝ E * Lω ω) +
          log (mix ν' (r / sclΩ ω) (obsV P (Smap ω) + (sclΩ ω)⁻¹ • ζ))) := by
    funext ζ; rw [hlogpc]; ring
  rw [e1, integral_sub hfull (integrable_gk_const_add hr hsc_int)]
  have e2 : ∫ ζ, gk r ζ * ((log (pΩ ω) + finrank ℝ E * Lω ω) +
      log (mix ν' (r / sclΩ ω) (obsV P (Smap ω) + (sclΩ ω)⁻¹ • ζ))) =
      (log (pΩ ω) + finrank ℝ E * Lω ω) + Phi P (r / sclΩ ω) (Smap ω) := by
    rw [show (fun ζ => gk r ζ * ((log (pΩ ω) + finrank ℝ E * Lω ω) +
      log (mix ν' (r / sclΩ ω) (obsV P (Smap ω) + (sclΩ ω)⁻¹ • ζ)))) = fun ζ =>
      (log (pΩ ω) + finrank ℝ E * Lω ω) * gk r ζ + gk r ζ *
        log (mix ν' (r / sclΩ ω) (obsV P (Smap ω) + (sclΩ ω)⁻¹ • ζ)) from funext fun ζ => by ring,
      integral_add ((integrable_gk hr).const_mul _) hsc_int, integral_const_mul, integral_gk hr,
      mul_one]
    congr 1
    exact integral_gk_smul_arg hr hsc (fun u => log (mix ν' (r / sclΩ ω) (obsV P (Smap ω) + u)))
  rw [e2]; rfl

/-- The log-density as a function of `(k, (y, ρ), z)`. -/
def lmS (P : ℂ →L[ℝ] E) (p : St × (ℝ × ℝ) × E) : ℝ := log (mix (nuS P p.1 p.2.1.1 U01) p.2.1.2 p.2.2)

theorem measurable_lmS (P : ℂ →L[ℝ] E) : Measurable (lmS P) := measurable_logmixS P

theorem measurable_Phi (P : ℂ →L[ℝ] E) {g : Om → ℝ} (hg : Measurable g) :
    Measurable fun ω => Phi P (g ω) ω := by
  have hmap : Measurable fun q : Om × E => (q.1.1, ((q.1.2.2, g q.1), obsV P q.1 + q.2)) := by
    have h1 : Measurable fun q : Om × E => q.1.1 := measurable_fst.fst
    have h2 : Measurable fun q : Om × E => q.1.2.2 := measurable_fst.snd.snd
    have h3 : Measurable fun q : Om × E => g q.1 := hg.comp measurable_fst
    have h4 : Measurable fun q : Om × E => obsV P q.1 + q.2 :=
      ((measurable_obsV P).comp measurable_fst).add measurable_snd
    exact h1.prodMk ((h2.prodMk h3).prodMk h4)
  have hl : Measurable fun q : Om × E => lmS P (q.1.1, ((q.1.2.2, g q.1), obsV P q.1 + q.2)) :=
    (measurable_lmS P).comp hmap
  have hk : Measurable fun q : Om × E => gk (g q.1) q.2 :=
    measurable_gk2.comp ((hg.comp measurable_fst).prodMk measurable_snd)
  have h : StronglyMeasurable fun q : Om × E =>
      gk (g q.1) q.2 * lmS P (q.1.1, ((q.1.2.2, g q.1), obsV P q.1 + q.2)) :=
    (hk.mul hl).stronglyMeasurable
  exact (h.integral_prod_right' (ν := volume)).measurable

theorem abs_Phi_le (P : ℂ →L[ℝ] E) {ρ : ℝ} (hρ : 0 < ρ) (ω : Om) :
    |Phi P ρ ω| ≤ |log (gc E ρ)| + (Rb P ^ 2 + 1) / ρ ^ 2 *
      (1 + 2 * Rb P ^ 2 + 2 * finrank ℝ E * ρ ^ 2) :=
  abs_integral_gk_logmix_le (adm_nuS P ω.1 ω.2.2) hρ (norm_Vf_le P ω.1 ω.2.2 ω.2.1)

/-- A logarithmic bound for the average at the noise level `ρ ≥ r`. -/
theorem abs_Phi_le_log (P : ℂ →L[ℝ] E) {r ρ : ℝ} (hr : 0 < r) (hρ : r ≤ ρ) (ω : Om) :
    |Phi P ρ ω| ≤ finrank ℝ E / 2 * (|log (2 * π)| + 2 * |log ρ|) +
      ((Rb P ^ 2 + 1) * (1 + 2 * Rb P ^ 2) / r ^ 2 + 2 * finrank ℝ E * (Rb P ^ 2 + 1)) := by
  have hρ0 : 0 < ρ := hr.trans_le hρ
  refine (abs_Phi_le P hρ0 ω).trans (add_le_add (abs_log_gc_le hρ0) ?_)
  have h1 : (Rb P ^ 2 + 1) / ρ ^ 2 ≤ (Rb P ^ 2 + 1) / r ^ 2 := by gcongr
  have e : (Rb P ^ 2 + 1) / ρ ^ 2 * (1 + 2 * Rb P ^ 2 + 2 * finrank ℝ E * ρ ^ 2) =
      (Rb P ^ 2 + 1) / ρ ^ 2 * (1 + 2 * Rb P ^ 2) + 2 * finrank ℝ E * (Rb P ^ 2 + 1) := by
    field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 + 2 * Rb P ^ 2)
  have h2 : (Rb P ^ 2 + 1) / r ^ 2 * (1 + 2 * Rb P ^ 2) = (Rb P ^ 2 + 1) * (1 + 2 * Rb P ^ 2) / r ^ 2 := by
    ring
  linarith

theorem abs_Hs_le_log (P : ℂ →L[ℝ] E) {r ρ : ℝ} (hr : 0 < r) (hρ : r ≤ ρ) (k : St) (y : ℝ) :
    |Hs P k y ρ| ≤ finrank ℝ E / 2 * (|log (2 * π)| + 2 * |log ρ|) +
      (3 * Rb P ^ 2 / r ^ 2 + 2 * finrank ℝ E) := by
  have hρ0 : 0 < ρ := hr.trans_le hρ
  refine (abs_Hs_le P k y hρ0).trans ?_
  have h1 := abs_log_gc_le (E := E) hρ0
  have h2 : 3 * Rb P ^ 2 / ρ ^ 2 ≤ 3 * Rb P ^ 2 / r ^ 2 := by gcongr
  linarith

theorem ρS_ge {r : ℝ} (hr : 0 < r) {ω : Om} (hy : ω.2.2 ∈ U01) : r ≤ ρS r ω := by
  unfold ρS
  have : 1 ≤ ω.2.2 ^ (-(3 / 2 : ℝ)) :=
    one_le_rpow_of_pos_of_le_one_of_nonpos hy.1 hy.2.le (by norm_num)
  nlinarith

theorem abs_log_ρS_le {r : ℝ} (hr : 0 < r) {ω : Om} (hy : ω.2.2 ∈ U01) :
    |log (ρS r ω)| ≤ |log r| + 3 / 2 * |log ω.2.2| := by
  unfold ρS
  rw [log_mul hr.ne' (rpow_pos_of_pos hy.1 _).ne', log_rpow hy.1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]; norm_num

theorem measurable_ρS (r : ℝ) : Measurable (ρS r) := by unfold ρS; fun_prop

theorem integrable_Phi_r (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    Integrable (fun ω => Phi P r ω) mS :=
  Integrable.of_bound (measurable_Phi P measurable_const).aestronglyMeasurable _
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_Phi_le P hr ω)

theorem integrable_Phi_ρS (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    Integrable (fun ω => Phi P (ρS r ω) ω) mS := by
  set K := finrank ℝ E / 2 * (|log (2 * π)| + 2 * |log r|) +
    ((Rb P ^ 2 + 1) * (1 + 2 * Rb P ^ 2) / r ^ 2 + 2 * finrank ℝ E * (Rb P ^ 2 + 1))
  refine ((integrable_const K).add (integrable_log_y.abs.const_mul (finrank ℝ E / 2 * 3))).mono'
    (measurable_Phi P (measurable_ρS r)).aestronglyMeasurable ?_
  filter_upwards [ae_U01] with ω ⟨_, hy⟩
  rw [Real.norm_eq_abs]
  refine (abs_Phi_le_log P hr (ρS_ge hr hy) ω).trans ?_
  have := abs_log_ρS_le hr hy
  simp only [Pi.add_apply, K]
  have hd : (0 : ℝ) ≤ finrank ℝ E / 2 := by positivity
  nlinarith

theorem integrable_Hs_r (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    Integrable (fun ω : Om => Hs P ω.1 ω.2.2 r) mS :=
  Integrable.of_bound ((measurable_Hs P).comp (measurable_fst.prodMk
    (measurable_snd.snd.prodMk measurable_const))).aestronglyMeasurable _
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_Hs_le P _ _ hr)

theorem integrable_Hs_ρS (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    Integrable (fun ω : Om => Hs P ω.1 ω.2.2 (ρS r ω)) mS := by
  set K := finrank ℝ E / 2 * (|log (2 * π)| + 2 * |log r|) + (3 * Rb P ^ 2 / r ^ 2 + 2 * finrank ℝ E)
  refine ((integrable_const K).add (integrable_log_y.abs.const_mul (finrank ℝ E / 2 * 3))).mono'
    ((measurable_Hs P).comp (measurable_fst.prodMk (measurable_snd.snd.prodMk
      (measurable_ρS r)))).aestronglyMeasurable ?_
  filter_upwards [ae_U01] with ω ⟨_, hy⟩
  rw [Real.norm_eq_abs]
  refine (abs_Hs_le_log P hr (ρS_ge hr hy) _ _).trans ?_
  have := abs_log_ρS_le hr hy
  simp only [Pi.add_apply, K]
  have hd : (0 : ℝ) ≤ finrank ℝ E / 2 := by positivity
  nlinarith

theorem measurable_pΩ : Measurable pΩ := by
  have ha : Measurable fun ω : Om => ((aOf ω - 1 : ℕ) : ℝ) :=
    (measurable_from_nat (f := fun n : ℕ => ((n - 1 : ℕ) : ℝ))).comp measurable_aOf
  unfold pΩ pdig
  exact (measurable_const.add measurable_snd.snd).div
    (((ha.add measurable_const).add measurable_snd.snd).mul ((ha.add measurable_const).add measurable_snd.snd))

theorem measurable_Lω : Measurable Lω := by
  unfold Lω
  exact measurable_const.mul (((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp
    measurable_aOf).add measurable_snd.snd).log

theorem pΩ_eq {ω : Om} (hx : ω.2.1 ∈ U01) :
    pΩ ω = (1 + ω.2.2) / (((aOf ω : ℝ) + ω.2.2) * ((aOf ω : ℝ) + 1 + ω.2.2)) := by
  have h1 : 1 ≤ aOf ω := gdig_pos' hx
  unfold pΩ pdig
  rw [Nat.cast_sub h1, Nat.cast_one]
  ring_nf

theorem abs_log_pΩ_le {ω : Om} (hx : ω.2.1 ∈ U01) (hy : ω.2.2 ∈ U01) :
    |log (pΩ ω)| ≤ log 2 + 2 * log ((aOf ω : ℝ) + 2) := by
  have h1 : (1 : ℝ) ≤ aOf ω := by exact_mod_cast gdig_pos' hx
  have hy0 := hy.1; have hy1 := hy.2
  rw [pΩ_eq hx, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  have a1 : 0 ≤ log (1 + ω.2.2) := log_nonneg (by linarith)
  have a2 : log (1 + ω.2.2) ≤ log 2 := log_le_log (by linarith) (by linarith)
  have b1 : 0 ≤ log ((aOf ω : ℝ) + ω.2.2) := log_nonneg (by linarith)
  have b2 : log ((aOf ω : ℝ) + ω.2.2) ≤ log ((aOf ω : ℝ) + 2) := log_le_log (by linarith) (by linarith)
  have c1 : 0 ≤ log ((aOf ω : ℝ) + 1 + ω.2.2) := log_nonneg (by linarith)
  have c2 : log ((aOf ω : ℝ) + 1 + ω.2.2) ≤ log ((aOf ω : ℝ) + 2) :=
    log_le_log (by linarith) (by linarith)
  rw [abs_le]; constructor <;> linarith

theorem abs_Lω_le {ω : Om} (hx : ω.2.1 ∈ U01) (hy : ω.2.2 ∈ U01) :
    |Lω ω| ≤ 3 / 2 * log ((aOf ω : ℝ) + 2) := by
  have h1 : (1 : ℝ) ≤ aOf ω := by exact_mod_cast gdig_pos' hx
  have hy0 := hy.1; have hy1 := hy.2
  have b1 : 0 ≤ log ((aOf ω : ℝ) + ω.2.2) := log_nonneg (by linarith)
  have b2 : log ((aOf ω : ℝ) + ω.2.2) ≤ log ((aOf ω : ℝ) + 2) := log_le_log (by linarith) (by linarith)
  unfold Lω; rw [abs_le]; constructor <;> linarith

theorem integrable_log_pΩ : Integrable (fun ω => log (pΩ ω)) mS := by
  refine ((integrable_const (log 2)).add (integrable_log_digit.const_mul 2)).mono'
    measurable_pΩ.log.aestronglyMeasurable ?_
  filter_upwards [ae_U01] with ω ⟨hx, hy⟩
  rw [Real.norm_eq_abs]; exact abs_log_pΩ_le hx hy

theorem integrable_Lω : Integrable Lω mS := by
  refine (integrable_log_digit.const_mul (3 / 2)).mono' measurable_Lω.aestronglyMeasurable ?_
  filter_upwards [ae_U01] with ω ⟨hx, hy⟩
  rw [Real.norm_eq_abs]; exact abs_Lω_le hx hy

theorem ρS_Smap {r : ℝ} {ω : Om} (hx : ω.2.1 ∈ U01) (hy : ω.2.2 ∈ U01) :
    ρS r (Smap ω) = r / sclΩ ω := by
  have h1 : (1 : ℝ) ≤ aOf ω := by exact_mod_cast gdig_pos' hx
  have hp : (0 : ℝ) ≤ (aOf ω : ℝ) + ω.2.2 := by linarith [hy.1]
  show r * (1 / ((aOf ω : ℝ) + ω.2.2)) ^ (-(3 / 2 : ℝ)) = r / ((aOf ω : ℝ) + ω.2.2) ^ (-(3 / 2 : ℝ))
  rw [one_div, inv_rpow hp]
  exact (div_eq_mul_inv _ _).symm

theorem integral_Phi_r (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    ∫ ω, Phi P r ω ∂mS = -∫ ω, Hs P ω.1 ω.2.2 r ∂mS := by
  rw [← integral_neg]
  exact integral_mS_disint (integrable_Phi_r P hr) (G := fun k y => -Hs P k y r)
    (fun k y _ => (integral_rho_Phi P k y hr).symm) (integrable_Hs_r P hr).neg

theorem integral_Phi_ρS (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    ∫ ω, Phi P (ρS r ω) ω ∂mS = -∫ ω, Hs P ω.1 ω.2.2 (ρS r ω) ∂mS := by
  rw [← integral_neg]
  exact integral_mS_disint (integrable_Phi_ρS P hr)
    (G := fun k y => -Hs P k y (r * y ^ (-(3 / 2 : ℝ))))
    (fun k y hy => (integral_rho_Phi P k y (mul_pos hr (rpow_pos_of_pos hy.1 _))).symm)
    (integrable_Hs_ρS P hr).neg

/-- `χ = E[-log p_a(y)]`, the digit entropy rate. -/
def chi : ℝ := ∫ ω, -log (pΩ ω) ∂mS
/-- `E L = E[(3/2) log(a+y)]`. -/
def EL : ℝ := ∫ ω, Lω ω ∂mS
/-- The averaged entropy increment `B̄(r)`. -/
def Bbar (P : ℂ →L[ℝ] E) (r : ℝ) : ℝ :=
  ∫ ω, Hs P ω.1 ω.2.2 r ∂mS - ∫ ω, Hs P ω.1 ω.2.2 (ρS r ω) ∂mS + finrank ℝ E * EL

/-- **Averaging identity**: `E[coding cost] = χ - B̄(r)`. -/
theorem integral_ccost (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    ∫ ω, ccost P r ω ∂mS = chi - Bbar P r := by
  have hae : ccost P r =ᵐ[mS] fun ω => Phi P r ω - (log (pΩ ω) + finrank ℝ E * Lω ω +
      (fun ω' => Phi P (ρS r ω') ω') (Smap ω)) := by
    filter_upwards [ae_U01] with ω ⟨hx, hy⟩
    rw [ccost_eq P hx hy hr]
    simp only [ρS_Smap hx hy]
  have hS : Integrable (fun ω => (fun ω' => Phi P (ρS r ω') ω') (Smap ω)) mS :=
    measurePreserving_Smap.integrable_comp_of_integrable (integrable_Phi_ρS P hr)
  have hA : Integrable (fun ω => log (pΩ ω) + finrank ℝ E * Lω ω) mS :=
    integrable_log_pΩ.add (integrable_Lω.const_mul _)
  have hB : Integrable (fun ω => log (pΩ ω) + finrank ℝ E * Lω ω +
      (fun ω' => Phi P (ρS r ω') ω') (Smap ω)) mS := hA.add hS
  rw [integral_congr_ae hae, integral_sub (integrable_Phi_r P hr) hB, integral_add hA hS,
    integral_add integrable_log_pΩ (integrable_Lω.const_mul _), integral_const_mul,
    integral_comp_mp measurePreserving_Smap (measurable_Phi P (measurable_ρS r)),
    integral_Phi_r P hr, integral_Phi_ρS P hr]
  unfold chi Bbar EL
  rw [integral_neg]
  ring

theorem nuS_Ia_le (P : ℂ →L[ℝ] E) (k : St) (y : ℝ) (n : ℕ) : nuS P k y (Ia n) ≤ nuS P k y U01 := by
  rw [nuS_sum]; exact Measure.le_sum (fun n => nuS P k y (Ia n)) n

theorem nuS_Ia_ne (P : ℂ →L[ℝ] E) (k : St) {y : ℝ} (hy : y ∈ U01) (n : ℕ) : nuS P k y (Ia n) ≠ 0 := by
  intro h
  have h1 : nuS P k y (Ia n) univ = 0 := by rw [h]; rfl
  rw [nuS, Measure.map_apply (measurable_Vf P k y) MeasurableSet.univ, preimage_univ,
    lawXa_Ia_univ n ⟨hy.1.le, hy.2.le⟩, ENNReal.ofReal_eq_zero] at h1
  exact absurd h1 (not_le.2 (pdig_pos n hy.1.le))

theorem mixPc_le (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (ω : Om) (z : E) :
    mixPc P r ω z ≤ mix (nuS P ω.1 ω.2.2 U01) r z :=
  integral_mono_measure (nuS_Ia_le P _ _ _) (ae_of_all _ fun c => (gk_pos hr.ne' _).le)
    (integrable_gk_shift _ hr z)

theorem mixPc_pos (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) {ω : Om} (hy : ω.2.2 ∈ U01) (z : E) :
    0 < mixPc P r ω z := by
  have : IsFiniteMeasure (nuS P ω.1 ω.2.2 (Ia (aOf ω - 1))) := isFiniteMeasure_of_le _ (nuS_Ia_le P _ _ _)
  have : NeZero (nuS P ω.1 ω.2.2 (Ia (aOf ω - 1))) := ⟨nuS_Ia_ne P _ hy _⟩
  exact mix_pos _ hr z

theorem ccost_nonneg (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) {ω : Om} (hy : ω.2.2 ∈ U01) :
    0 ≤ ccost P r ω :=
  integral_nonneg fun ζ => mul_nonneg (gk_pos hr.ne' _).le (sub_nonneg.2
    (log_le_log (mixPc_pos P hr hy _) (mixPc_le P hr ω _)))

/-- `B̄(r) ≤ χ`. -/
theorem Bbar_le_chi (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) : Bbar P r ≤ chi := by
  have h : 0 ≤ ∫ ω, ccost P r ω ∂mS := integral_nonneg_of_ae (by
    filter_upwards [ae_U01] with ω ⟨_, hy⟩; exact ccost_nonneg P hr hy)
  rw [integral_ccost P hr] at h; linarith

/-- `B̄(r) ≤ d·E L` (entropy increases under convolution). -/
theorem Bbar_le_EL (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) : Bbar P r ≤ finrank ℝ E * EL := by
  have h : ∫ ω, Hs P ω.1 ω.2.2 r ∂mS ≤ ∫ ω, Hs P ω.1 ω.2.2 (ρS r ω) ∂mS :=
    integral_mono_ae (integrable_Hs_r P hr) (integrable_Hs_ρS P hr) (by
      filter_upwards [ae_U01] with ω ⟨_, hy⟩
      exact ent_mono (adm_nuS P ω.1 ω.2.2) hr (ρS_ge hr hy))
  unfold Bbar; linarith

/-- `E log(a+y)`. -/
def Elog : ℝ := ∫ ω, log ((aOf ω : ℝ) + ω.2.2) ∂mS

theorem EL_eq : EL = 3 / 2 * Elog := by unfold EL Elog Lω; exact integral_const_mul _ _

theorem integrable_log1y : Integrable (fun ω : Om => log (1 + ω.2.2)) mS := by
  refine (integrable_const (log 2)).mono' (measurable_const.add measurable_snd.snd).log.aestronglyMeasurable ?_
  filter_upwards [ae_U01] with ω ⟨_, hy⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg (by linarith [hy.1]))]
  exact log_le_log (by linarith [hy.1]) (by linarith [hy.2])

theorem integrable_logay : Integrable (fun ω : Om => log ((aOf ω : ℝ) + ω.2.2)) mS := by
  have := integrable_Lω.const_mul (2 / 3)
  refine this.congr (Eventually.of_forall fun ω => ?_)
  simp only [Lω]; ring

/-- **The digit entropy**: `χ = 2 E log(a+y)` (coboundary `log(1+y') - log(1+y)`). -/
theorem chi_eq : chi = 2 * Elog := by
  have hS : Integrable (fun ω => (fun ω' : Om => log (1 + ω'.2.2)) (Smap ω)) mS :=
    measurePreserving_Smap.integrable_comp_of_integrable integrable_log1y
  have hae : (fun ω => -log (pΩ ω)) =ᵐ[mS] fun ω =>
      (2 * log ((aOf ω : ℝ) + ω.2.2) - log (1 + ω.2.2)) + (fun ω' : Om => log (1 + ω'.2.2)) (Smap ω) := by
    filter_upwards [ae_U01] with ω ⟨hx, hy⟩
    have h1 : (1 : ℝ) ≤ aOf ω := by exact_mod_cast gdig_pos' hx
    have hy0 := hy.1
    have hp : 0 < (aOf ω : ℝ) + ω.2.2 := by linarith
    have e : 1 + (Smap ω).2.2 = ((aOf ω : ℝ) + 1 + ω.2.2) / ((aOf ω : ℝ) + ω.2.2) := by
      show 1 + 1 / ((aOf ω : ℝ) + ω.2.2) = _
      field_simp; ring
    show -log (pΩ ω) = 2 * log ((aOf ω : ℝ) + ω.2.2) - log (1 + ω.2.2) + log (1 + (Smap ω).2.2)
    rw [e, pΩ_eq hx, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity)]
    ring
  have hA : Integrable (fun ω : Om => 2 * log ((aOf ω : ℝ) + ω.2.2) - log (1 + ω.2.2)) mS :=
    (integrable_logay.const_mul 2).sub integrable_log1y
  unfold chi Elog
  rw [integral_congr_ae hae, integral_add hA hS,
    integral_sub (integrable_logay.const_mul 2) integrable_log1y, integral_const_mul,
    integral_comp_mp measurePreserving_Smap (M := fun ω' : Om => log (1 + ω'.2.2))
      (measurable_const.add measurable_snd.snd).log]
  ring

end Cost
end RiemannCurve
