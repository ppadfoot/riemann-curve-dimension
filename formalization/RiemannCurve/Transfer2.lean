import RiemannCurve.Transfer1
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # The transfer, part 2: orbits started at `y = 0`

Along the orbit of `(k, x, 0)` under the natural extension the denominators satisfy
`log q_N = Σ_{j<N} log(a_{j+1} + y_j)`, the cylinder identity expresses the curve through the
observation at time `N`, and Birkhoff averages of functions that are uniformly continuous in `y`
converge for almost every `x`. -/
noncomputable section
namespace RiemannCurve
open MeasureTheory Set Metric Filter Real Finset
open scoped ENNReal NNReal Topology

/-- The initial state `(3, Id)`. -/
def k0 : St := ⟨.three, false, 0⟩

theorem kWG_step : ∀ (u : List ℕ) (k : St), kWG step u k = kW u k
  | [], _ => rfl
  | a :: u, k => kWG_step u (step a k)

theorem parW_eq : ∀ (u : List ℕ) (y : ℝ), parW u y = bword u.reverse y
  | [], _ => rfl
  | a :: u, y => by
    rw [parW, parW_eq u, List.reverse_cons, bword_append]; rfl

theorem orbit_eq (n : ℕ) (k : St) (x y : ℝ) :
    Smap^[n] (k, (x, y)) = (kW (wordOf n x) k, (gauss^[n] x, parW (wordOf n x) y)) := by
  rw [SmapG_iterate, kWG_step, parW_eq]

theorem parW_mem : ∀ {u : List ℕ}, Digits u → ∀ {y : ℝ}, y ∈ Icc (0 : ℝ) 1 → parW u y ∈ Icc (0 : ℝ) 1
  | [], _, _, hy => hy
  | a :: u, h, y, hy => by
    have := par_inv (digits_head h) hy
    exact parW_mem (digits_tail h) this

/-- `log(a + y)`. -/
def Lg (ω : Om) : ℝ := log ((aOf ω : ℝ) + ω.2.2)

theorem measurable_Lg : Measurable Lg :=
  Real.measurable_log.comp (((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp measurable_aOf).add
    measurable_snd.snd)

theorem integrable_Lg : Integrable Lg mS := by
  refine integrable_log_digit.mono' measurable_Lg.aestronglyMeasurable ?_
  filter_upwards [ae_U01] with ω ⟨hx, hy⟩
  have ha : (1 : ℝ) ≤ aOf ω := by exact_mod_cast gdig_pos' hx
  rw [Real.norm_eq_abs, Lg, abs_of_nonneg (log_nonneg (by linarith [hy.1]))]
  exact log_le_log (by linarith [hy.1]) (by linarith [hy.2])

theorem integral_Lg : ∫ ω, Lg ω ∂mS = Elog := rfl

theorem scaleW_pos' : ∀ {u : List ℕ}, Digits u → ∀ {y : ℝ}, 0 ≤ y → 0 < scaleW u y := by
  intro u hu y hy
  rw [scaleW_eq hu hy]
  have : (1 : ℝ) ≤ mQ u := by exact_mod_cast mQ_pos hu
  exact rpow_pos_of_pos (by positivity) _

theorem birkhoffSum_Lg : ∀ (n : ℕ) (k : St) {x : ℝ}, Irr x → ∀ {y : ℝ}, y ∈ Icc (0 : ℝ) 1 →
    birkhoffSum Smap Lg n (k, (x, y)) = -(2 / 3) * log (scaleW (wordOf n x) y)
  | 0, k, x, _, y, _ => by simp [birkhoffSum, wordOf, scaleW]
  | n + 1, k, x, hx, y, hy => by
    have ha : 1 ≤ gdig x := gdig_pos hx
    have ha' : (1 : ℝ) ≤ gdig x := by exact_mod_cast ha
    have hy' := par_inv ha hy
    rw [birkhoffSum_succ']
    have hS : Smap (k, (x, y)) = (step (gdig x) k, (gauss x, 1 / ((gdig x : ℝ) + y))) := rfl
    rw [hS, birkhoffSum_Lg n _ (gauss_irr hx) hy']
    have hd := digits_wordOf n (gauss_irr hx)
    have hsc := scaleW_pos' hd hy'.1
    have e : scaleW (wordOf (n + 1) x) y = ((gdig x : ℝ) + y) ^ (-(3 / 2 : ℝ)) *
        scaleW (wordOf n (gauss x)) (1 / ((gdig x : ℝ) + y)) := rfl
    rw [e, log_mul (rpow_pos_of_pos (by linarith [hy.1]) _).ne' hsc.ne',
      log_rpow (by linarith [hy.1])]
    simp only [Lg, aOf]
    ring

/-- **The denominators along the orbit from `y = 0`.** -/
theorem log_mQ_eq (n : ℕ) (k : St) {x : ℝ} (hx : Irr x) :
    log (mQ (wordOf n x) : ℝ) = birkhoffSum Smap Lg n (k, (x, 0)) := by
  rw [birkhoffSum_Lg n k hx ⟨le_rfl, zero_le_one⟩, scaleW_eq (digits_wordOf n hx) le_rfl]
  have hq : (1 : ℝ) ≤ mQ (wordOf n x) := by exact_mod_cast mQ_pos (digits_wordOf n hx)
  simp only [mul_zero, add_zero]
  rw [log_rpow (by linarith)]; ring

/-! ### The cylinder identity for observations -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The observation at time `n` along the orbit from `(k, x, 0)`. -/
theorem obsV_orbit (P : ℂ →L[ℝ] E) (n : ℕ) (k : St) {x : ℝ} (hx : Irr x) :
    obsV P (Smap^[n] (k, (x, 0))) = P (fS (kW (wordOf n x) k) (parW (wordOf n x) 0) (gauss^[n] x)) := by
  rw [orbit_eq]
  have hxn := iterate_irr n hx
  simp only [obsV]
  rw [Fy0_eq_fS (parW_mem (digits_wordOf n hx) ⟨le_rfl, zero_le_one⟩) ⟨hxn.1.1.le, hxn.1.2.le⟩]

/-- The base curve `P ∘ f_{(3, Id), 0} + g`. -/
def Fb (P : ℂ →L[ℝ] E) (g : ℝ → E) (x : ℝ) : E := P (fS k0 0 x) + g x

/-- The predicted observation at a node `w` for the centre `z`. -/
def zc (P : ℂ →L[ℝ] E) (g : ℝ → E) (z : E) (w : List ℕ) : E :=
  (mQ w : ℝ) ^ (3 / 2 : ℝ) • (z - P (fS k0 0 (bword w 0)) - g (bword w 0))

theorem fS_cyl (n : ℕ) (k : St) {x : ℝ} (hx : Irr x) :
    fS k 0 x = fS k 0 (bword (wordOf n x) 0) +
      ((mQ (wordOf n x) : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) * fS (kW (wordOf n x) k) (parW (wordOf n x) 0) (gauss^[n] x) := by
  have hd := digits_wordOf n hx
  have hxn := iterate_irr n hx
  have h := fS_word (wordOf n x) hd k (y := 0) ⟨le_rfl, zero_le_one⟩ (t := gauss^[n] x)
    ⟨hxn.1.1.le, hxn.1.2.le⟩
  rw [bword_wordOf n hx, scaleW_eq hd le_rfl] at h
  simpa using h

theorem dist_bword_zero_le {x : ℝ} (hx : Irr x) (n : ℕ) :
    |x - bword (wordOf n x) 0| ≤ 1 / (mQ (wordOf n x) : ℝ) ^ 2 := by
  have hd := digits_wordOf n hx
  have hxn := iterate_irr n hx
  have h := dist_le_clen hd zero_le_one ⟨gauss^[n] x, ⟨hxn.1.1.le, hxn.1.2.le⟩, bword_wordOf n hx⟩
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  exact h.trans (clen_le hd zero_le_one)

/-- **The prediction error.** -/
theorem norm_zc_sub_le (P : ℂ →L[ℝ] E) {g : ℝ → E} {L : ℝ≥0} (hg : LipschitzWith L g) (z : E)
    {x : ℝ} (hx : Irr x) (n : ℕ) :
    ‖zc P g z (wordOf n x) - obsV P (Smap^[n] (k0, (x, 0)))‖ ≤
      (mQ (wordOf n x) : ℝ) ^ (3 / 2 : ℝ) * ‖Fb P g x - z‖ +
        L * ((mQ (wordOf n x) : ℝ) ^ (3 / 2 : ℝ) / (mQ (wordOf n x) : ℝ) ^ 2) := by
  set q : ℝ := (mQ (wordOf n x) : ℝ)
  have hq : 1 ≤ q := by
    have := mQ_pos (digits_wordOf n hx)
    show (1 : ℝ) ≤ (mQ (wordOf n x) : ℝ); exact_mod_cast this
  set b0 := bword (wordOf n x) 0
  set V := obsV P (Smap^[n] (k0, (x, 0)))
  have hV : V = P (fS (kW (wordOf n x) k0) (parW (wordOf n x) 0) (gauss^[n] x)) := obsV_orbit P n k0 hx
  have hF : Fb P g x = P (fS k0 0 b0) + q ^ (-(3 / 2 : ℝ)) • V + g x := by
    rw [Fb, fS_cyl n k0 hx, map_add, hV, ← Complex.real_smul, map_smul]
  have hq32 : q ^ (3 / 2 : ℝ) * q ^ (-(3 / 2 : ℝ)) = 1 := by
    rw [← rpow_add (by linarith)]; norm_num
  have e : zc P g z (wordOf n x) - V = q ^ (3 / 2 : ℝ) • (z - Fb P g x) + q ^ (3 / 2 : ℝ) • (g x - g b0) := by
    change q ^ (3 / 2 : ℝ) • (z - P (fS k0 0 b0) - g b0) - V = _
    rw [hF]
    simp only [smul_sub, smul_add, smul_smul, hq32, one_smul]
    abel
  rw [e]
  have h1 : ‖g x - g b0‖ ≤ L * (1 / q ^ 2) := by
    rw [← dist_eq_norm]
    refine (hg.dist_le_mul x b0).trans ?_
    rw [Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (dist_bword_zero_le hx n) L.2
  have hqp : 0 ≤ q ^ (3 / 2 : ℝ) := by positivity
  calc ‖q ^ (3 / 2 : ℝ) • (z - Fb P g x) + q ^ (3 / 2 : ℝ) • (g x - g b0)‖
      ≤ q ^ (3 / 2 : ℝ) * ‖Fb P g x - z‖ + q ^ (3 / 2 : ℝ) * (L * (1 / q ^ 2)) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg hqp, norm_sub_rev]
        · rw [norm_smul, Real.norm_of_nonneg hqp]
          exact mul_le_mul_of_nonneg_left h1 hqp
    _ = _ := by ring

/-! ### Birkhoff averages along the orbit from `y = 0` -/

theorem ae_good_slice {Q : Om → Prop} (hQ : ∀ᵐ ω ∂mS, Q ω) (k : St) :
    ∀ᵐ x ∂(volume.restrict U01), ∃ y ∈ U01, Q (k, (x, y)) := by
  set Bad := toMeasurable mS {ω | ¬ Q ω}
  have hBad : mS Bad = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hQ
  have hBm : MeasurableSet Bad := measurableSet_toMeasurable _ _
  have h1 := lintegral_slice_le (h := Bad.indicator 1) (measurable_one.indicator hBm) k
  rw [lintegral_indicator_one hBm, hBad, mul_zero] at h1
  have h2 : ∀ᵐ q ∂lam2, (k, q) ∉ Bad := by
    have h3 : ∫⁻ q, Bad.indicator (1 : St × ℝ × ℝ → ℝ≥0∞) (k, q) ∂lam2 = 0 := le_antisymm h1 (zero_le')
    have hm : Measurable fun q : ℝ × ℝ => Bad.indicator (1 : St × ℝ × ℝ → ℝ≥0∞) (k, q) :=
      (measurable_one.indicator hBm).comp measurable_prodMk_left
    rw [lintegral_eq_zero_iff hm] at h3
    filter_upwards [h3] with q hq
    simp only [Pi.zero_apply, indicator_apply_eq_zero, Pi.one_apply, one_ne_zero, imp_false] at hq
    exact hq
  have h4 := Measure.ae_ae_of_ae_prod h2
  have hne : (volume.restrict U01 : Measure ℝ) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, U01, Real.volume_Ioo]; norm_num
  have : NeZero (volume.restrict U01 : Measure ℝ) := ⟨hne⟩
  filter_upwards [h4] with x hx
  obtain ⟨y, hy1, hy2⟩ := (hx.and (ae_restrict_mem measurableSet_U01)).exists
  refine ⟨y, hy2, ?_⟩
  by_contra hc
  exact hy1 (subset_toMeasurable _ _ hc)

/-- **Birkhoff averages from `y = 0`.** -/
theorem ae_avg_zero {G : Om → ℝ} (hGi : Integrable G mS) (hGm : Measurable G)
    (hreg : ∀ ε > 0, ∃ δ > 0, ∀ k x y y', Irr x → y ∈ Icc (0 : ℝ) 1 → y' ∈ Icc (0 : ℝ) 1 →
      |y - y'| < δ → |G (k, (x, y)) - G (k, (x, y'))| < ε) (k : St) :
    ∀ᵐ x ∂(volume.restrict U01),
      Tendsto (fun n => birkhoffAverage ℝ Smap G n (k, (x, 0))) atTop (𝓝 (∫ ω, G ω ∂mS)) := by
  have hB := birkhoff_ergodic ergodic_Smap hGi hGm
  filter_upwards [ae_good_slice hB k, ae_irr] with x ⟨y, hy, hconv⟩ hx
  set Δ : ℕ → ℝ := fun j => G (Smap^[j] (k, (x, y))) - G (Smap^[j] (k, (x, 0)))
  have hΔ : Tendsto Δ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hG⟩ := hreg ε hε
    obtain ⟨J, hJ⟩ := exists_nat_gt (2 / δ)
    refine ⟨J, fun j hj => ?_⟩
    rw [Real.dist_eq, sub_zero]
    simp only [Δ, orbit_eq]
    have hc := bword_contract (n := j) hx (y := y) (y' := 0) ⟨hy.1.le, hy.2.le⟩ ⟨le_rfl, zero_le_one⟩
    rw [← parW_eq, ← parW_eq] at hc
    refine hG _ _ _ _ (iterate_irr j hx) (parW_mem (digits_wordOf j hx) ⟨hy.1.le, hy.2.le⟩)
      (parW_mem (digits_wordOf j hx) ⟨le_rfl, zero_le_one⟩) (hc.trans_lt ?_)
    have hj' : (J : ℝ) ≤ j := by exact_mod_cast hj
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hJ
    nlinarith
  have hces := hΔ.cesaro
  have e : ∀ n : ℕ, birkhoffAverage ℝ Smap G n (k, (x, 0)) =
      birkhoffAverage ℝ Smap G n (k, (x, y)) - (n⁻¹ : ℝ) * ∑ i ∈ range n, Δ i := fun n => by
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, Δ, Finset.sum_sub_distrib]; ring
  simp only [e]
  have := hconv.sub hces
  rwa [sub_zero] at this

theorem abs_Lg_sub_le {k : St} {x y y' : ℝ} (hx : Irr x) (hy : y ∈ Icc (0 : ℝ) 1)
    (hy' : y' ∈ Icc (0 : ℝ) 1) : |Lg (k, (x, y)) - Lg (k, (x, y'))| ≤ |y - y'| := by
  have ha : (1 : ℝ) ≤ gdig x := by exact_mod_cast gdig_pos hx
  simp only [Lg, aOf]
  rw [abs_le]
  constructor
  · have := log_sub_le_of_ge (m := 1) one_pos (a := (gdig x : ℝ) + y) (b := (gdig x : ℝ) + y')
      (by linarith [hy.1]) (by linarith [hy'.1])
    rw [div_one, show (gdig x : ℝ) + y' - (gdig x + y) = y' - y by ring, abs_sub_comm] at this
    linarith [neg_abs_le (y - y'), le_abs_self (y - y')]
  · have := log_sub_le_of_ge (m := 1) one_pos (a := (gdig x : ℝ) + y') (b := (gdig x : ℝ) + y)
      (by linarith [hy'.1]) (by linarith [hy.1])
    rw [div_one, show (gdig x : ℝ) + y - (gdig x + y') = y - y' by ring] at this
    linarith

/-- **The growth of the denominators**: `log q_N / N → E log(a + y) = χ/2` for a.e. `x`. -/
theorem ae_log_mQ (k : St) :
    ∀ᵐ x ∂(volume.restrict U01), Irr x ∧
      Tendsto (fun n : ℕ => (n⁻¹ : ℝ) * log (mQ (wordOf n x) : ℝ)) atTop (𝓝 (chi / 2)) := by
  have h := ae_avg_zero integrable_Lg measurable_Lg (fun ε hε => ⟨ε, hε, fun k x y y' hx hy hy' hyy =>
    (abs_Lg_sub_le hx hy hy').trans_lt hyy⟩) k
  filter_upwards [h, ae_irr] with x hx hirr
  refine ⟨hirr, ?_⟩
  rw [integral_Lg, show Elog = chi / 2 by rw [chi_eq]; ring] at hx
  refine hx.congr fun n => ?_
  simp only [birkhoffAverage, smul_eq_mul]
  rw [log_mQ_eq n k hirr]

end RiemannCurve
