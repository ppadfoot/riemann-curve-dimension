import RiemannCurve.Rank

/-! # The planar rank dichotomy (Proposition 3.4, `d = 2`)

For the planar observation `V = f_s(x) ∈ ℂ = ℝ²` let `C = Cov(G | s, V)` with entries
`C₁₁, C₁₂, C₂₂`.  Then `C = 0` a.e. or `C` is positive definite a.e. -/
noncomputable section
namespace RiemannCurve
open Set MeasureTheory Filter Topology
open scoped ENNReal Real

/-- The planar observation map. -/
abbrev PV : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ

/-- `σ(s, V)` for the planar observation. -/
abbrev sV : MeasurableSpace Om := sigV PV

def G1 (ω : Om) : ℝ := (obsG PV ω).re
def G2 (ω : Om) : ℝ := (obsG PV ω).im

def C11 : Om → ℝ := ccov mS sV G1 G1
def C12 : Om → ℝ := ccov mS sV G1 G2
def C22 : Om → ℝ := ccov mS sV G2 G2

/-- The quadratic form of a symmetric `2 × 2` matrix `(a b; b c)`. -/
def qf (a b c w1 w2 : ℝ) : ℝ := w1 ^ 2 * a + 2 * w1 * w2 * b + w2 ^ 2 * c

def PSD (a b c : ℝ) : Prop := ∀ w1 w2 : ℝ, 0 ≤ qf a b c w1 w2

theorem psd_of_rat {a b c : ℝ} (h : ∀ q : ℚ × ℚ, 0 ≤ qf a b c q.1 q.2) : PSD a b c := by
  intro w1 w2
  have hd : DenseRange fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hc : IsClosed {p : ℝ × ℝ | 0 ≤ qf a b c p.1 p.2} :=
    isClosed_le continuous_const (by unfold qf; fun_prop)
  exact hd.induction_on (p := fun p : ℝ × ℝ => 0 ≤ qf a b c p.1 p.2) (w1, w2) hc h

theorem PSD.diag {a b c : ℝ} (h : PSD a b c) : 0 ≤ a ∧ 0 ≤ c ∧ b ^ 2 ≤ a * c := by
  have h1 := h 1 0; have h2 := h 0 1
  simp only [qf] at h1 h2
  refine ⟨by linarith, by linarith, ?_⟩
  by_cases ha : a = 0
  · have h3 := h (-(c + 1)) (b)
    have h4 := h (c + 1) (b)
    simp only [qf, ha] at h3 h4
    subst ha
    rcases eq_or_ne b 0 with hb | hb
    · simp [hb]
    · nlinarith [sq_nonneg b, sq_pos_of_ne_zero hb]
  · have hpos : 0 < a := lt_of_le_of_ne (by linarith) (Ne.symm ha)
    have h3 := h (-b) a
    simp only [qf] at h3
    nlinarith

theorem PSD.sub_kernel {a b c w1 w2 : ℝ} (h : PSD a b c) (hq : qf a b c w1 w2 = 0) :
    a * w1 + b * w2 = 0 ∧ b * w1 + c * w2 = 0 := by
  obtain ⟨ha, hc, hb⟩ := h.diag
  have e1 : a * qf a b c w1 w2 = (a * w1 + b * w2) ^ 2 + (a * c - b ^ 2) * w2 ^ 2 := by
    unfold qf; ring
  have e2 : c * qf a b c w1 w2 = (b * w1 + c * w2) ^ 2 + (a * c - b ^ 2) * w1 ^ 2 := by
    unfold qf; ring
  rw [hq, mul_zero] at e1 e2
  constructor
  · by_cases ha0 : a = 0
    · have : b = 0 := by nlinarith [sq_nonneg b]
      rw [ha0, this]; ring
    · nlinarith [sq_nonneg (a * w1 + b * w2), mul_nonneg (sub_nonneg.2 hb) (sq_nonneg w2)]
  · by_cases hc0 : c = 0
    · have : b = 0 := by nlinarith [sq_nonneg b]
      rw [hc0, this]; ring
    · nlinarith [sq_nonneg (b * w1 + c * w2), mul_nonneg (sub_nonneg.2 hb) (sq_nonneg w1)]

theorem PSD.det_zero {a b c w1 w2 : ℝ} (h : PSD a b c) (hq : qf a b c w1 w2 = 0)
    (hw : w1 ≠ 0 ∨ w2 ≠ 0) : a * c - b ^ 2 = 0 := by
  obtain ⟨k1, k2⟩ := h.sub_kernel hq
  have e1 : (a * c - b ^ 2) * w1 = c * (a * w1 + b * w2) - b * (b * w1 + c * w2) := by ring
  have e2 : (a * c - b ^ 2) * w2 = a * (b * w1 + c * w2) - b * (a * w1 + b * w2) := by ring
  rw [k1, k2] at e1 e2
  rcases hw with hw | hw
  · exact (mul_eq_zero.1 (by linarith : (a * c - b ^ 2) * w1 = 0)).resolve_right hw
  · exact (mul_eq_zero.1 (by linarith : (a * c - b ^ 2) * w2 = 0)).resolve_right hw

/-! ### Basic facts -/

theorem AB_G1 : AB mS G1 := by
  obtain ⟨B, hB⟩ := obsG_bound PV
  exact AB.of_bound (Complex.continuous_re.measurable.comp (measurable_obsG PV))
    fun ω => (Complex.abs_re_le_norm _).trans (hB ω)

theorem AB_G2 : AB mS G2 := by
  obtain ⟨B, hB⟩ := obsG_bound PV
  exact AB.of_bound (Complex.continuous_im.measurable.comp (measurable_obsG PV))
    fun ω => (Complex.abs_im_le_norm _).trans (hB ω)

theorem AB_C11 : AB mS C11 := AB_G1.ccov (sigV_le PV) AB_G1
theorem AB_C12 : AB mS C12 := AB_G1.ccov (sigV_le PV) AB_G2
theorem AB_C22 : AB mS C22 := AB_G2.ccov (sigV_le PV) AB_G2

theorem sm_C11 : StronglyMeasurable[sV] C11 := stronglyMeasurable_ccov _ _
theorem sm_C12 : StronglyMeasurable[sV] C12 := stronglyMeasurable_ccov _ _
theorem sm_C22 : StronglyMeasurable[sV] C22 := stronglyMeasurable_ccov _ _

/-- `X_w = w · G`. -/
def Xw (w1 w2 : ℝ) (ω : Om) : ℝ := w1 * G1 ω + w2 * G2 ω

theorem cvar_Xw (w1 w2 : ℝ) :
    cvar mS sV (Xw w1 w2) =ᵐ[mS] fun ω => qf (C11 ω) (C12 ω) (C22 ω) w1 w2 := by
  rw [cvar_eq_ccov]
  filter_upwards [ccov_bilin (μ := mS) (m := sV) (sigV_le PV) AB_G1 AB_G2 w1 w2 w1 w2] with ω h
  rw [show Xw w1 w2 = fun x => w1 * G1 x + w2 * G2 x from rfl, h,
    ccov_comm (μ := mS) (m := sV) G2 G1]
  simp only [qf, C11, C12, C22]; ring

theorem ae_psd_C_of (w1 w2 : ℝ) :
    ∀ᵐ ω ∂mS, 0 ≤ qf (C11 ω) (C12 ω) (C22 ω) w1 w2 := by
  filter_upwards [cvar_Xw w1 w2, cvar_nonneg (μ := mS) (m := sV) (Xw w1 w2)] with ω h1 h2
  rw [← h1]; exact h2

theorem ae_psd_C : ∀ᵐ ω ∂mS, PSD (C11 ω) (C12 ω) (C22 ω) := by
  have : ∀ᵐ ω ∂mS, ∀ q : ℚ × ℚ, 0 ≤ qf (C11 ω) (C12 ω) (C22 ω) q.1 q.2 :=
    ae_all_iff.2 fun q => ae_psd_C_of q.1 q.2
  filter_upwards [this] with ω h using psd_of_rat h

/-! ### The comparison `C ⪰ E[λ² C∘S | s, V]` -/

/-- `λ(ω)`. -/
def lamΩ (ω : Om) : ℝ := lam (aOf ω) ω.2.2

theorem AB_lamΩ : AB mS lamΩ := AB_coef measurable_lam fun a ha y hy => (coef_bound ha hy).2

theorem lamΩ_ne : ∀ᵐ ω ∂mS, lamΩ ω ≠ 0 := by
  filter_upwards [ae_U01] with ω ⟨hx, hy⟩
  have h1 : (1 : ℝ) ≤ gdig ω.2.1 := by exact_mod_cast gdig_pos' hx
  exact lam_ne_zero (by simp only [aOf]; linarith [hy.1])

def D11 : Om → ℝ := mS[fun ω => lamΩ ω ^ 2 * C11 (Smap ω)|sV]
def D12 : Om → ℝ := mS[fun ω => lamΩ ω ^ 2 * C12 (Smap ω)|sV]
def D22 : Om → ℝ := mS[fun ω => lamΩ ω ^ 2 * C22 (Smap ω)|sV]

theorem AB_comp_S {f : Om → ℝ} (hf : AB mS f) : AB mS (f ∘ Smap) := by
  obtain ⟨h1, C, hC⟩ := hf
  exact ⟨h1.comp_measurePreserving measurePreserving_Smap, C,
    measurePreserving_Smap.quasiMeasurePreserving.ae hC⟩

theorem AB_lamC {f : Om → ℝ} (hf : AB mS f) : AB mS fun ω => lamΩ ω ^ 2 * f (Smap ω) :=
  AB_lamΩ.pow2.mul (AB_comp_S hf)

/-- The S-relation for `X_w`. -/
theorem Xw_rel (w1 w2 : ℝ) : Xw w1 w2 =ᵐ[mS] (fun ω =>
    w1 * ((aTerm PV ω).re + c1 (aOf ω) ω.2.2 * (obsV PV (Smap ω)).re) +
    w2 * ((aTerm PV ω).im + c1 (aOf ω) ω.2.2 * (obsV PV (Smap ω)).im)) +
      lamΩ * (Xw w1 w2 ∘ Smap) := by
  filter_upwards [obsG_rel PV] with ω hω
  simp only [Xw, G1, G2, Pi.add_apply, Pi.mul_apply, Function.comp_apply, lamΩ]
  rw [hω]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

theorem fixed_w_le (w1 w2 : ℝ) :
    mS[fun ω => lamΩ ω ^ 2 * qf (C11 (Smap ω)) (C12 (Smap ω)) (C22 (Smap ω)) w1 w2|sV]
      ≤ᵐ[mS] fun ω => qf (C11 ω) (C12 ω) (C22 ω) w1 w2 := by
  have hS := measurePreserving_Smap
  have hXb : AB mS (Xw w1 w2) := (AB_G1.mul (AB.const w1) |>.congr
    (Eventually.of_forall fun ω => by simp [mul_comm])).add
    ((AB_G2.mul (AB.const w2)).congr (Eventually.of_forall fun ω => by simp [mul_comm]))
  have hY : AB mS (Xw w1 w2 ∘ Smap) := AB_comp_S hXb
  have hreA : Measurable[sig2 PV] fun ω => (aTerm PV ω).re :=
    Complex.continuous_re.measurable.comp (meas2_aTerm PV)
  have himA : Measurable[sig2 PV] fun ω => (aTerm PV ω).im :=
    Complex.continuous_im.measurable.comp (meas2_aTerm PV)
  have hreV : Measurable[sig2 PV] fun ω => (obsV PV (Smap ω)).re :=
    Complex.continuous_re.measurable.comp (meas2_VS PV)
  have himV : Measurable[sig2 PV] fun ω => (obsV PV (Smap ω)).im :=
    Complex.continuous_im.measurable.comp (meas2_VS PV)
  have hc := meas2_coef measurable_c1 PV
  have hAm : StronglyMeasurable[sig2 PV] (fun ω =>
      w1 * ((aTerm PV ω).re + c1 (aOf ω) ω.2.2 * (obsV PV (Smap ω)).re) +
      w2 * ((aTerm PV ω).im + c1 (aOf ω) ω.2.2 * (obsV PV (Smap ω)).im)) :=
    ((measurable_const.mul (hreA.add (hc.mul hreV))).add
      (measurable_const.mul (himA.add (hc.mul himV)))).stronglyMeasurable
  have hAb : AB mS (fun ω =>
      w1 * ((aTerm PV ω).re + c1 (aOf ω) ω.2.2 * (obsV PV (Smap ω)).re) +
      w2 * ((aTerm PV ω).im + c1 (aOf ω) ω.2.2 * (obsV PV (Smap ω)).im)) := by
    obtain ⟨B1, hB1⟩ := Fy_bound 1
    obtain ⟨B0, hB0⟩ := Fy_bound 0
    refine ⟨((hAm.mono (sig2_le PV))).aestronglyMeasurable,
      |w1| * (B1 + 2 * B0) + |w2| * (B1 + 2 * B0), ?_⟩
    filter_upwards [ae_U01] with ω ⟨hx, hy⟩
    have hcb : |c1 (aOf ω) ω.2.2| ≤ 2 := (coef_bound (gdig_pos' hx) hy).1
    have hA1 : ‖aTerm PV ω‖ ≤ B1 := by simp only [aTerm, ContinuousLinearMap.id_apply]; exact hB1 _ _ _
    have hV1 : ‖obsV PV (Smap ω)‖ ≤ B0 := by simp only [obsV, ContinuousLinearMap.id_apply]; exact hB0 _ _ _
    have hre1 := (Complex.abs_re_le_norm (aTerm PV ω)).trans hA1
    have him1 := (Complex.abs_im_le_norm (aTerm PV ω)).trans hA1
    have hre2 := (Complex.abs_re_le_norm (obsV PV (Smap ω))).trans hV1
    have him2 := (Complex.abs_im_le_norm (obsV PV (Smap ω))).trans hV1
    have hB0n : 0 ≤ B0 := (norm_nonneg _).trans hV1
    calc |w1 * ((aTerm PV ω).re + c1 (aOf ω) ω.2.2 * (obsV PV (Smap ω)).re) +
          w2 * ((aTerm PV ω).im + c1 (aOf ω) ω.2.2 * (obsV PV (Smap ω)).im)|
        ≤ |w1| * (|(aTerm PV ω).re| + |c1 (aOf ω) ω.2.2| * |(obsV PV (Smap ω)).re|) +
          |w2| * (|(aTerm PV ω).im| + |c1 (aOf ω) ω.2.2| * |(obsV PV (Smap ω)).im|) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
            gcongr <;> exact (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ |w1| * (B1 + 2 * B0) + |w2| * (B1 + 2 * B0) := by
          have := mul_le_mul hcb hre2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
          have := mul_le_mul hcb him2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
          gcongr <;> linarith
  have hlm : StronglyMeasurable[sig2 PV] lamΩ := (meas2_coef measurable_lam PV).stronglyMeasurable
  -- cvar(X_w | sig2) = λ² cvar(X_w∘S | sig2)
  have haff := cvar_affine (sig2_le PV) hY hAm hAb hlm AB_lamΩ (Xw_rel w1 w2)
  have htot := condExp_cvar_le (sigV_le_sig2 PV) (sig2_le PV) hXb
  have h1 := cvar_ae_sigma (μ := mS) (comap_le_sig2 PV) (sig2_le PV) (sig2_le_ae PV)
    (Xw w1 w2 ∘ Smap)
  have h2 := cvar_comp_mp hS (sigV_le PV) hXb
  have h3 : (fun ω => qf (C11 ω) (C12 ω) (C22 ω) w1 w2) ∘ Smap =ᵐ[mS]
      cvar mS sV (Xw w1 w2) ∘ Smap :=
    hS.quasiMeasurePreserving.ae_eq_comp (cvar_Xw w1 w2).symm
  have heq : (fun ω => lamΩ ω ^ 2 * qf (C11 (Smap ω)) (C12 (Smap ω)) (C22 (Smap ω)) w1 w2)
      =ᵐ[mS] cvar mS (sig2 PV) (Xw w1 w2) := by
    filter_upwards [haff, h1, h2, h3] with ω ha hb hc hd
    rw [ha]; simp only [Pi.mul_apply, Pi.pow_apply]
    rw [hb, hc]; simp only [Function.comp_apply] at hd ⊢; rw [← hd]
  filter_upwards [condExp_congr_ae (m := sV) heq, htot, cvar_Xw w1 w2] with ω ha hb hc
  rw [ha, ← hc]; exact hb

theorem condExp_qf (w1 w2 : ℝ) :
    mS[fun ω => lamΩ ω ^ 2 * qf (C11 (Smap ω)) (C12 (Smap ω)) (C22 (Smap ω)) w1 w2|sV]
      =ᵐ[mS] fun ω => qf (D11 ω) (D12 ω) (D22 ω) w1 w2 := by
  have e : (fun ω => lamΩ ω ^ 2 * qf (C11 (Smap ω)) (C12 (Smap ω)) (C22 (Smap ω)) w1 w2) =
      fun ω => w1 ^ 2 * (lamΩ ω ^ 2 * C11 (Smap ω)) + (2 * w1 * w2) * (lamΩ ω ^ 2 * C12 (Smap ω)) +
        w2 ^ 2 * (lamΩ ω ^ 2 * C22 (Smap ω)) := by
    funext ω; simp only [qf]; ring
  rw [e]
  filter_upwards [condExp_lin3 (m := sV) (AB_lamC AB_C11).integrable (AB_lamC AB_C12).integrable
    (AB_lamC AB_C22).integrable (w1 ^ 2) (2 * w1 * w2) (w2 ^ 2)] with ω h
  rw [h]; unfold qf D11 D12 D22; ring

theorem ae_psd_CS : ∀ᵐ ω ∂mS, PSD (C11 (Smap ω)) (C12 (Smap ω)) (C22 (Smap ω)) :=
  measurePreserving_Smap.quasiMeasurePreserving.ae ae_psd_C

theorem fixed_w_D (w1 w2 : ℝ) :
    (∀ᵐ ω ∂mS, qf (D11 ω) (D12 ω) (D22 ω) w1 w2 ≤ qf (C11 ω) (C12 ω) (C22 ω) w1 w2) ∧
      (∀ᵐ ω ∂mS, 0 ≤ qf (D11 ω) (D12 ω) (D22 ω) w1 w2) := by
  constructor
  · filter_upwards [fixed_w_le w1 w2, condExp_qf w1 w2] with ω h1 h2
    rw [← h2]; exact h1
  · have h0 : 0 ≤ᵐ[mS] fun ω => lamΩ ω ^ 2 * qf (C11 (Smap ω)) (C12 (Smap ω)) (C22 (Smap ω)) w1 w2 := by
      filter_upwards [ae_psd_CS] with ω h
      exact mul_nonneg (sq_nonneg _) (h w1 w2)
    filter_upwards [condExp_nonneg (m := sV) h0, condExp_qf w1 w2] with ω h1 h2
    rw [← h2]; exact h1

theorem ae_psd_D_CD : ∀ᵐ ω ∂mS, PSD (D11 ω) (D12 ω) (D22 ω) ∧
    PSD (C11 ω - D11 ω) (C12 ω - D12 ω) (C22 ω - D22 ω) := by
  have hA : ∀ᵐ ω ∂mS, ∀ q : ℚ × ℚ, 0 ≤ qf (D11 ω) (D12 ω) (D22 ω) q.1 q.2 :=
    ae_all_iff.2 fun q => (fixed_w_D q.1 q.2).2
  have hB : ∀ᵐ ω ∂mS, ∀ q : ℚ × ℚ,
      0 ≤ qf (C11 ω - D11 ω) (C12 ω - D12 ω) (C22 ω - D22 ω) q.1 q.2 :=
    ae_all_iff.2 fun q => by
      filter_upwards [(fixed_w_D q.1 q.2).1] with ω h
      have e : qf (C11 ω - D11 ω) (C12 ω - D12 ω) (C22 ω - D22 ω) q.1 q.2 =
          qf (C11 ω) (C12 ω) (C22 ω) q.1 q.2 - qf (D11 ω) (D12 ω) (D22 ω) q.1 q.2 := by
        unfold qf; ring
      rw [e]; linarith
  filter_upwards [hA, hB] with ω h1 h2 using ⟨psd_of_rat h1, psd_of_rat h2⟩

/-- Pull-out of a random `σ(s,V)`-measurable vector. -/
theorem condExp_qf_rand {w1 w2 : Om → ℝ} (h1 : StronglyMeasurable[sV] w1)
    (h2 : StronglyMeasurable[sV] w2) (hb1 : AB mS w1) (hb2 : AB mS w2) :
    mS[fun ω => lamΩ ω ^ 2 * qf (C11 (Smap ω)) (C12 (Smap ω)) (C22 (Smap ω)) (w1 ω) (w2 ω)|sV]
      =ᵐ[mS] fun ω => qf (D11 ω) (D12 ω) (D22 ω) (w1 ω) (w2 ω) := by
  have e : (fun ω => lamΩ ω ^ 2 * qf (C11 (Smap ω)) (C12 (Smap ω)) (C22 (Smap ω)) (w1 ω) (w2 ω)) =
      (w1 ^ 2 * fun ω => lamΩ ω ^ 2 * C11 (Smap ω)) +
        ((2 • (w1 * w2)) * fun ω => lamΩ ω ^ 2 * C12 (Smap ω)) +
        (w2 ^ 2 * fun ω => lamΩ ω ^ 2 * C22 (Smap ω)) := by
    funext ω; simp only [qf, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply]
    ring
  rw [e]
  have f1 := hb1.pow2.mul (AB_lamC AB_C11)
  have f2 := ((hb1.mul hb2).congr (Eventually.of_forall fun _ => rfl)).add (hb1.mul hb2)
  have f2' : AB mS ((2 • (w1 * w2)) * fun ω => lamΩ ω ^ 2 * C12 (Smap ω)) := by
    have : (2 • (w1 * w2)) = w1 * w2 + w1 * w2 := two_nsmul _
    rw [this]; exact f2.mul (AB_lamC AB_C12)
  have f3 := hb2.pow2.mul (AB_lamC AB_C22)
  have s2 : StronglyMeasurable[sV] (2 • (w1 * w2)) := ((h1.mul h2).const_smul 2)
  have b2 : AB mS (2 • (w1 * w2)) := by
    have : (2 • (w1 * w2)) = w1 * w2 + w1 * w2 := two_nsmul _
    rw [this]; exact (hb1.mul hb2).add (hb1.mul hb2)
  filter_upwards [condExp_add (f1.integrable.add f2'.integrable) f3.integrable sV,
    condExp_add f1.integrable f2'.integrable sV,
    condExp_mul_left' (h1.pow 2) hb1.pow2 (AB_lamC AB_C11),
    condExp_mul_left' s2 b2 (AB_lamC AB_C12),
    condExp_mul_left' (h2.pow 2) hb2.pow2 (AB_lamC AB_C22)] with ω e1 e2 e3 e4 e5
  rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, e4, e5]
  simp only [qf, D11, D12, D22, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Kernel lemma**: a `σ(s,V)`-measurable kernel vector of `C` is a kernel vector of `C∘S`. -/
theorem kernel_lemma {w1 w2 : Om → ℝ} (h1 : StronglyMeasurable[sV] w1)
    (h2 : StronglyMeasurable[sV] w2) (hb1 : AB mS w1) (hb2 : AB mS w2) :
    ∀ᵐ ω ∂mS, qf (C11 ω) (C12 ω) (C22 ω) (w1 ω) (w2 ω) = 0 →
      qf (C11 (Smap ω)) (C12 (Smap ω)) (C22 (Smap ω)) (w1 ω) (w2 ω) = 0 := by
  have hqm : StronglyMeasurable[sV] fun ω => qf (C11 ω) (C12 ω) (C22 ω) (w1 ω) (w2 ω) := by
    unfold qf
    exact (((h1.pow 2).mul sm_C11).add (((h1.const_mul 2).mul h2).mul sm_C12)).add
      ((h2.pow 2).mul sm_C22)
  have hZ : MeasurableSet[sV] {ω | qf (C11 ω) (C12 ω) (C22 ω) (w1 ω) (w2 ω) = 0} :=
    hqm.measurable (measurableSet_singleton 0)
  set f : Om → ℝ := fun ω =>
    lamΩ ω ^ 2 * qf (C11 (Smap ω)) (C12 (Smap ω)) (C22 (Smap ω)) (w1 ω) (w2 ω)
  have hfb : AB mS f := by
    have e : f = (w1 ^ 2 * fun ω => lamΩ ω ^ 2 * C11 (Smap ω)) +
        ((w1 * w2 + w1 * w2) * fun ω => lamΩ ω ^ 2 * C12 (Smap ω)) +
        (w2 ^ 2 * fun ω => lamΩ ω ^ 2 * C22 (Smap ω)) := by
      funext ω; simp only [f, qf, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring
    rw [e]
    exact ((hb1.pow2.mul (AB_lamC AB_C11)).add
      (((hb1.mul hb2).add (hb1.mul hb2)).mul (AB_lamC AB_C12))).add
      (hb2.pow2.mul (AB_lamC AB_C22))
  have hf0 : 0 ≤ᵐ[mS] f := by
    filter_upwards [ae_psd_CS] with ω h
    exact mul_nonneg (sq_nonneg _) (h _ _)
  have hcond : ∀ᵐ ω ∂mS, ω ∈ {ω | qf (C11 ω) (C12 ω) (C22 ω) (w1 ω) (w2 ω) = 0} →
      mS[f|sV] ω = 0 := by
    filter_upwards [condExp_qf_rand h1 h2 hb1 hb2, ae_psd_D_CD] with ω he ⟨hD, hCD⟩ hω
    rw [he]
    have a1 := hD (w1 ω) (w2 ω)
    have a2 := hCD (w1 ω) (w2 ω)
    have e : qf (C11 ω - D11 ω) (C12 ω - D12 ω) (C22 ω - D22 ω) (w1 ω) (w2 ω) =
        qf (C11 ω) (C12 ω) (C22 ω) (w1 ω) (w2 ω) - qf (D11 ω) (D12 ω) (D22 ω) (w1 ω) (w2 ω) := by
      unfold qf; ring
    have hω' : qf (C11 ω) (C12 ω) (C22 ω) (w1 ω) (w2 ω) = 0 := hω
    rw [e, hω'] at a2
    linarith
  have hz := ae_zero_of_condExp_zero (sigV_le PV) hfb hf0 hZ hcond
  filter_upwards [hz, lamΩ_ne] with ω hz hl hq
  have := hz hq
  simp only [f] at this
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) hl
  · exact h

theorem Z0_inv : ∀ᵐ ω ∂mS, (C11 ω = 0 ∧ C22 ω = 0) → (C11 (Smap ω) = 0 ∧ C22 (Smap ω) = 0) := by
  have k1 := kernel_lemma (w1 := fun _ => 1) (w2 := fun _ => 0) stronglyMeasurable_const
    stronglyMeasurable_const (AB.const 1) (AB.const 0)
  have k2 := kernel_lemma (w1 := fun _ => 0) (w2 := fun _ => 1) stronglyMeasurable_const
    stronglyMeasurable_const (AB.const 0) (AB.const 1)
  filter_upwards [k1, k2] with ω h1 h2 hω
  simp only [qf] at h1 h2
  constructor
  · have := h1 (by rw [hω.1]; ring); linarith
  · have := h2 (by rw [hω.2]; ring); linarith

/-- A measurable unit-bounded kernel vector of a singular `C`. -/
def kv1 (ω : Om) : ℝ := if C11 ω = 0 then 1 else -C12 ω / (|C11 ω| + |C12 ω|)
def kv2 (ω : Om) : ℝ := if C11 ω = 0 then 0 else C11 ω / (|C11 ω| + |C12 ω|)

theorem sm_kv1 : StronglyMeasurable[sV] kv1 := by
  have hs : MeasurableSet[sV] {ω | C11 ω = 0} := sm_C11.measurable (measurableSet_singleton 0)
  exact (Measurable.ite hs measurable_const (sm_C12.measurable.neg.div
    ((continuous_abs.measurable.comp sm_C11.measurable).add
      (continuous_abs.measurable.comp sm_C12.measurable)))).stronglyMeasurable

theorem sm_kv2 : StronglyMeasurable[sV] kv2 := by
  have hs : MeasurableSet[sV] {ω | C11 ω = 0} := sm_C11.measurable (measurableSet_singleton 0)
  exact (Measurable.ite hs measurable_const (sm_C11.measurable.div
    ((continuous_abs.measurable.comp sm_C11.measurable).add
      (continuous_abs.measurable.comp sm_C12.measurable)))).stronglyMeasurable

theorem abs_div_sum_le (a b : ℝ) (ha : a ≠ 0) : |a / (|a| + |b|)| ≤ 1 ∧ |b / (|a| + |b|)| ≤ 1 := by
  have hpos : 0 < |a| + |b| := by positivity
  rw [abs_div, abs_div, abs_of_pos hpos, div_le_one hpos, div_le_one hpos]
  exact ⟨by linarith [abs_nonneg b], by linarith [abs_nonneg a]⟩

theorem AB_kv1 : AB mS kv1 := by
  refine AB.of_bound (sm_kv1.mono (sigV_le PV)).measurable (C := 1) fun ω => ?_
  unfold kv1; split_ifs with h
  · simp
  · rw [neg_div, abs_neg]; exact (abs_div_sum_le _ _ h).2

theorem AB_kv2 : AB mS kv2 := by
  refine AB.of_bound (sm_kv2.mono (sigV_le PV)).measurable (C := 1) fun ω => ?_
  unfold kv2; split_ifs with h
  · simp
  · exact (abs_div_sum_le _ _ h).1

theorem kv_ne (ω : Om) : kv1 ω ≠ 0 ∨ kv2 ω ≠ 0 := by
  unfold kv1 kv2; split_ifs with h
  · left; exact one_ne_zero
  · right; exact div_ne_zero h (by positivity)

theorem qf_kv {ω : Om} (hp : PSD (C11 ω) (C12 ω) (C22 ω))
    (hd : C11 ω * C22 ω - C12 ω ^ 2 = 0) : qf (C11 ω) (C12 ω) (C22 ω) (kv1 ω) (kv2 ω) = 0 := by
  unfold kv1 kv2; split_ifs with h
  · have hb : C12 ω = 0 := by
      have := hp.diag.2.2; rw [h, zero_mul] at this; nlinarith [sq_nonneg (C12 ω)]
    simp [qf, h, hb]
  · have hpos : 0 < |C11 ω| + |C12 ω| := by positivity
    unfold qf
    field_simp
    have : C12 ω ^ 2 = C11 ω * C22 ω := by linarith
    ring_nf; rw [this]; ring

theorem Zd_inv : ∀ᵐ ω ∂mS, C11 ω * C22 ω - C12 ω ^ 2 = 0 →
    C11 (Smap ω) * C22 (Smap ω) - C12 (Smap ω) ^ 2 = 0 := by
  filter_upwards [kernel_lemma sm_kv1 sm_kv2 AB_kv1 AB_kv2, ae_psd_C, ae_psd_CS] with ω hk hp hpS hd
  exact hpS.det_zero (hk (qf_kv hp hd)) (kv_ne ω)

/-! ### Rank one is impossible -/

/-- Entries of `I - C / tr C`. -/
def trC (ω : Om) : ℝ := C11 ω + C22 ω
def pi11 (ω : Om) : ℝ := 1 - C11 ω / trC ω
def pi12 (ω : Om) : ℝ := -C12 ω / trC ω
def pi22 (ω : Om) : ℝ := 1 - C22 ω / trC ω

theorem pi_eq_w {a b c w1 w2 : ℝ} (hp : PSD a b c) (hd : a * c - b ^ 2 = 0) (ht : 0 < a + c)
    (hq : qf a b c w1 w2 = 0) (hw : w1 ≠ 0 ∨ w2 ≠ 0) :
    1 - a / (a + c) = w1 ^ 2 / (w1 ^ 2 + w2 ^ 2) ∧ -b / (a + c) = w1 * w2 / (w1 ^ 2 + w2 ^ 2) ∧
      1 - c / (a + c) = w2 ^ 2 / (w1 ^ 2 + w2 ^ 2) := by
  obtain ⟨k1, k2⟩ := hp.sub_kernel hq
  have hn : 0 < w1 ^ 2 + w2 ^ 2 := by
    rcases hw with h | h
    · have := sq_pos_of_ne_zero h; positivity
    · have := sq_pos_of_ne_zero h; positivity
  have key : c * w2 ^ 2 = a * w1 ^ 2 := by
    by_cases ha : a = 0
    · have hb : b = 0 := by nlinarith [sq_nonneg b]
      rw [hb] at k2; rw [ha]
      have hc2 : c * w2 = 0 := by linarith
      rw [zero_mul, sq, ← mul_assoc, hc2, zero_mul]
    · have h1 : a ^ 2 * w1 ^ 2 = a * c * w2 ^ 2 := by
        have : a * w1 = -(b * w2) := by linarith
        have h2 : (a * w1) ^ 2 = b ^ 2 * w2 ^ 2 := by rw [this]; ring
        nlinarith
      have : a * (a * w1 ^ 2 - c * w2 ^ 2) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ha
      · linarith
  have key2 : -b * (w1 ^ 2 + w2 ^ 2) = (a + c) * (w1 * w2) := by
    have e1 : a * w1 * w2 = -(b * w2 ^ 2) := by linear_combination w2 * k1
    have e2 : c * w1 * w2 = -(b * w1 ^ 2) := by linear_combination w1 * k2
    linear_combination -e1 - e2
  have e1 : 1 - a / (a + c) = c / (a + c) := by field_simp; ring
  have e3 : 1 - c / (a + c) = a / (a + c) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, div_eq_div_iff ht.ne' hn.ne']; linear_combination key
  · rw [div_eq_div_iff ht.ne' hn.ne']; linear_combination key2
  · rw [e3, div_eq_div_iff ht.ne' hn.ne']; linear_combination -key

theorem pi_kernel {a b c : ℝ} (hd : a * c - b ^ 2 = 0) (ht : 0 < a + c) :
    a * (1 - a / (a + c)) + b * (-b / (a + c)) = 0 ∧ b * (1 - a / (a + c)) + c * (-b / (a + c)) = 0 ∧
      a * (-b / (a + c)) + b * (1 - c / (a + c)) = 0 ∧
        b * (-b / (a + c)) + c * (1 - c / (a + c)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;>
    first | linear_combination hd | linear_combination -hd | ring

theorem pi_bound {w1 w2 : ℝ} (hn : 0 < w1 ^ 2 + w2 ^ 2) :
    |w1 ^ 2 / (w1 ^ 2 + w2 ^ 2)| ≤ 1 ∧ |w1 * w2 / (w1 ^ 2 + w2 ^ 2)| ≤ 1 ∧
      |w2 ^ 2 / (w1 ^ 2 + w2 ^ 2)| ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_div, abs_of_pos hn, div_le_one hn]
  · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg w2]
  · rw [abs_mul]; nlinarith [sq_nonneg (|w1| - |w2|), sq_abs w1, sq_abs w2]
  · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg w1]

def clamp1 (t : ℝ) : ℝ := max (-1) (min 1 t)

theorem clamp1_of {t : ℝ} (h : |t| ≤ 1) : clamp1 t = t := by
  unfold clamp1; rw [abs_le] at h; rw [min_eq_right h.2, max_eq_right h.1]

theorem abs_clamp1 (t : ℝ) : |clamp1 t| ≤ 1 := by
  unfold clamp1; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

/-- Points where `C` and `C ∘ S` have rank one with a common kernel vector. -/
theorem rank_one_inv (h1 : ∀ᵐ ω ∂mS, C11 ω * C22 ω - C12 ω ^ 2 = 0)
    (h2 : ∀ᵐ ω ∂mS, 0 < trC ω) :
    ∀ᵐ ω ∂mS, pi11 (Smap ω) = pi11 ω ∧ pi12 (Smap ω) = pi12 ω ∧ pi22 (Smap ω) = pi22 ω := by
  have hS := measurePreserving_Smap.quasiMeasurePreserving
  filter_upwards [h1, h2, hS.ae h1, hS.ae h2, ae_psd_C, ae_psd_CS,
    kernel_lemma sm_kv1 sm_kv2 AB_kv1 AB_kv2] with ω hd ht hdS htS hp hpS hk
  have hq := qf_kv hp hd
  have hqS := hk hq
  have A := pi_eq_w hp hd ht hq (kv_ne ω)
  have B := pi_eq_w hpS hdS htS hqS (kv_ne ω)
  simp only [pi11, pi12, pi22, trC]
  exact ⟨B.1.trans A.1.symm, B.2.1.trans A.2.1.symm, B.2.2.trans A.2.2.symm⟩

theorem pi_good (h1 : ∀ᵐ ω ∂mS, C11 ω * C22 ω - C12 ω ^ 2 = 0) (h2 : ∀ᵐ ω ∂mS, 0 < trC ω) :
    ∀ᵐ ω ∂mS, |pi11 ω| ≤ 1 ∧ |pi12 ω| ≤ 1 ∧ |pi22 ω| ≤ 1 ∧ pi11 ω + pi22 ω = 1 := by
  filter_upwards [h1, h2, ae_psd_C] with ω hd ht hp
  have hq := qf_kv hp hd
  have hn : 0 < kv1 ω ^ 2 + kv2 ω ^ 2 := by
    rcases kv_ne ω with h | h
    · have := sq_pos_of_ne_zero h; positivity
    · have := sq_pos_of_ne_zero h; positivity
  have A := pi_eq_w hp hd ht hq (kv_ne ω)
  have Bd := pi_bound hn
  simp only [pi11, pi12, pi22, trC]
  rw [A.1, A.2.1, A.2.2]
  refine ⟨Bd.1, Bd.2.1, Bd.2.2, ?_⟩
  rw [← add_div, div_self hn.ne']

theorem measurable_pi : Measurable pi11 ∧ Measurable pi12 ∧ Measurable pi22 := by
  have m11 := (sm_C11.mono (sigV_le PV)).measurable
  have m12 := (sm_C12.mono (sigV_le PV)).measurable
  have m22 := (sm_C22.mono (sigV_le PV)).measurable
  exact ⟨by unfold pi11 trC; fun_prop, by unfold pi12 trC; fun_prop,
    by unfold pi22 trC; fun_prop⟩

theorem const_of_inv' {f : Om → ℝ} (hf : Measurable f) (hb : ∀ᵐ ω ∂mS, |f ω| ≤ 1)
    (hinv : ∀ᵐ ω ∂mS, f (Smap ω) = f ω) : ∃ c, ∀ᵐ ω ∂mS, f ω = c := by
  have hm : Measurable (clamp1 ∘ f) := (by unfold clamp1; fun_prop : Measurable clamp1).comp hf
  have hinv' : (clamp1 ∘ f) ∘ Smap =ᵐ[mS] clamp1 ∘ f := by
    filter_upwards [hinv] with ω h; simp [h]
  obtain ⟨c, hc⟩ := inv_const hm (fun ω => abs_clamp1 _) hinv'
  refine ⟨c, ?_⟩
  filter_upwards [hc, hb] with ω h1 h2
  rw [← h1]; simp [clamp1_of h2]

/-- In the rank-one case there is a fixed nonzero vector in the kernel of `C`. -/
theorem fixed_kernel (h1 : ∀ᵐ ω ∂mS, C11 ω * C22 ω - C12 ω ^ 2 = 0)
    (h2 : ∀ᵐ ω ∂mS, 0 < trC ω) :
    ∃ v1 v2 : ℝ, (v1 ≠ 0 ∨ v2 ≠ 0) ∧ ∀ᵐ ω ∂mS, C11 ω * v1 + C12 ω * v2 = 0 ∧
      C12 ω * v1 + C22 ω * v2 = 0 := by
  have hinv := rank_one_inv h1 h2
  have hg := pi_good h1 h2
  obtain ⟨p11, hp11⟩ := const_of_inv' measurable_pi.1 (by filter_upwards [hg] with ω h using h.1)
    (by filter_upwards [hinv] with ω h using h.1)
  obtain ⟨p12, hp12⟩ := const_of_inv' measurable_pi.2.1
    (by filter_upwards [hg] with ω h using h.2.1) (by filter_upwards [hinv] with ω h using h.2.1)
  obtain ⟨p22, hp22⟩ := const_of_inv' measurable_pi.2.2
    (by filter_upwards [hg] with ω h using h.2.2.1) (by filter_upwards [hinv] with ω h using h.2.2)
  have hall : ∀ᵐ ω ∂mS, (pi11 ω = p11 ∧ pi12 ω = p12 ∧ pi22 ω = p22) ∧
      (|pi11 ω| ≤ 1 ∧ |pi12 ω| ≤ 1 ∧ |pi22 ω| ≤ 1 ∧ pi11 ω + pi22 ω = 1) ∧
      C11 ω * C22 ω - C12 ω ^ 2 = 0 ∧ 0 < trC ω := by
    filter_upwards [hp11, hp12, hp22, hg, h1, h2] with ω a b c d e f using ⟨⟨a, b, c⟩, d, e, f⟩
  obtain ⟨ω0, hω0⟩ := hall.exists
  have hsum : p11 + p22 = 1 := by rw [← hω0.1.1, ← hω0.1.2.2]; exact hω0.2.1.2.2.2
  have hker : ∀ᵐ ω ∂mS, (C11 ω * p11 + C12 ω * p12 = 0 ∧ C12 ω * p11 + C22 ω * p12 = 0) ∧
      (C11 ω * p12 + C12 ω * p22 = 0 ∧ C12 ω * p12 + C22 ω * p22 = 0) := by
    filter_upwards [hall] with ω ⟨⟨a, b, c⟩, _, hd, ht⟩
    have K := pi_kernel hd ht
    simp only [pi11, pi12, pi22, trC] at a b c
    rw [← a, ← b, ← c]
    exact ⟨⟨K.1, K.2.1⟩, K.2.2.1, K.2.2.2⟩
  by_cases h11 : p11 = 0
  · refine ⟨p12, p22, Or.inr (by rw [h11] at hsum; linarith), ?_⟩
    filter_upwards [hker] with ω h using h.2
  · exact ⟨p11, p12, Or.inl h11, by filter_upwards [hker] with ω h using h.1⟩

/-! ### The rotation by `π/4` -/

def rotSt (k : St) : St := ⟨k.i, k.e, k.r + 1⟩
def rotInv (k : St) : St := ⟨k.i, k.e, k.r - 1⟩

theorem rotSt_rotInv (k : St) : rotSt (rotInv k) = k := by
  simp [rotSt, rotInv]
theorem rotInv_rotSt (k : St) : rotInv (rotSt k) = k := by
  simp [rotSt, rotInv]

theorem omap_rot (k : St) (z : ℂ) : omap (rotSt k) z = omega * omap k z := by
  have h1 : opow 1 = omega := by
    show omega ^ (1 : ZMod 8).val = omega
    rw [show (1 : ZMod 8).val = 1 from rfl, pow_one]
  rcases k with ⟨i, e, r⟩
  cases e <;> simp only [omap, rotSt, opow_add, h1, Bool.false_eq_true, if_false, if_true] <;> ring

theorem Fy_rot (n : ℕ) (k : St) (y x : ℝ) : Fy n (rotSt k) y x = omega * Fy n k y x := by
  simp only [Fy]; rw [omap_rot]; rfl

def tau (ω : Om) : Om := (rotSt ω.1, ω.2)

theorem measurePreserving_rotSt : MeasurePreserving rotSt unifSt unifSt := by
  refine ⟨measurable_of_countable _, ?_⟩
  refine Measure.ext_of_singleton fun a => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton a)]
  have : rotSt ⁻¹' {a} = {rotInv a} := by
    ext k; simp only [mem_preimage, mem_singleton_iff]
    constructor
    · rintro rfl; rw [rotInv_rotSt]
    · rintro rfl; rw [rotSt_rotInv]
  rw [this]; simp [unifSt]

theorem measurePreserving_tau : MeasurePreserving tau mS mS :=
  measurePreserving_rotSt.prod (MeasurePreserving.id nu)

theorem omega_re : omega.re = Real.sqrt 2 / 2 := by
  rw [omega, Complex.exp_re]
  have h1 : ((π : ℂ) * Complex.I / 4).re = 0 := by simp
  have h2 : ((π : ℂ) * Complex.I / 4).im = π / 4 := by simp
  rw [h1, h2, Real.exp_zero, one_mul, Real.cos_pi_div_four]

theorem omega_im : omega.im = Real.sqrt 2 / 2 := by
  rw [omega, Complex.exp_im]
  have h1 : ((π : ℂ) * Complex.I / 4).re = 0 := by simp
  have h2 : ((π : ℂ) * Complex.I / 4).im = π / 4 := by simp
  rw [h1, h2, Real.exp_zero, one_mul, Real.sin_pi_div_four]

theorem G_tau (ω : Om) : G1 (tau ω) = Real.sqrt 2 / 2 * G1 ω + -(Real.sqrt 2 / 2) * G2 ω ∧
    G2 (tau ω) = Real.sqrt 2 / 2 * G1 ω + Real.sqrt 2 / 2 * G2 ω := by
  simp only [G1, G2, obsG, tau, ContinuousLinearMap.id_apply, Fy_rot, Complex.mul_re,
    Complex.mul_im, omega_re, omega_im]
  constructor <;> ring

theorem comap_tau : sV.comap tau = sV := by
  apply le_antisymm
  · rintro s ⟨t, ⟨B, hB, rfl⟩, rfl⟩
    refine ⟨(fun q : St × ℝ × ℂ => (rotSt q.1, q.2.1, omega * q.2.2)) ⁻¹' B,
      ((measurable_of_countable rotSt).comp measurable_fst |>.prodMk
        (measurable_snd.fst.prodMk (measurable_const.mul measurable_snd.snd))) hB, ?_⟩
    ext ω; simp [obsMap, obsV, tau, Fy_rot]
  · rintro s ⟨B, hB, rfl⟩
    refine ⟨obsMap PV ⁻¹' ((fun q : St × ℝ × ℂ => (rotInv q.1, q.2.1, omega⁻¹ * q.2.2)) ⁻¹' B),
      ⟨_, ((measurable_of_countable rotInv).comp measurable_fst |>.prodMk
        (measurable_snd.fst.prodMk (measurable_const.mul measurable_snd.snd))) hB, rfl⟩, ?_⟩
    have hω : omega ≠ 0 := by
      intro h; have := norm_omega; rw [h, norm_zero] at this; exact zero_ne_one this
    ext ω
    simp [obsMap, obsV, tau, Fy_rot, rotInv_rotSt, inv_mul_cancel_left₀ hω]

theorem C_tau : ∀ᵐ ω ∂mS, C11 (tau ω) = (C11 ω - 2 * C12 ω + C22 ω) / 2 ∧
    C12 (tau ω) = (C11 ω - C22 ω) / 2 ∧ C22 (tau ω) = (C11 ω + 2 * C12 ω + C22 ω) / 2 := by
  have hT := measurePreserving_tau
  set s := Real.sqrt 2 / 2
  have hs : s * s = 1 / 2 := by
    simp only [s]; rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  have e1 : G1 ∘ tau = fun ω => s * G1 ω + -s * G2 ω := funext fun ω => (G_tau ω).1
  have e2 : G2 ∘ tau = fun ω => s * G1 ω + s * G2 ω := funext fun ω => (G_tau ω).2
  have t11 := ccov_comp_mp hT (sigV_le PV) AB_G1 AB_G1
  have t12 := ccov_comp_mp hT (sigV_le PV) AB_G1 AB_G2
  have t22 := ccov_comp_mp hT (sigV_le PV) AB_G2 AB_G2
  rw [comap_tau, e1] at t11 t12; rw [comap_tau, e2] at t22; rw [e2] at t12
  have b11 := ccov_bilin (μ := mS) (m := sV) (sigV_le PV) AB_G1 AB_G2 s (-s) s (-s)
  have b12 := ccov_bilin (μ := mS) (m := sV) (sigV_le PV) AB_G1 AB_G2 s (-s) s s
  have b22 := ccov_bilin (μ := mS) (m := sV) (sigV_le PV) AB_G1 AB_G2 s s s s
  filter_upwards [t11, t12, t22, b11, b12, b22] with ω a1 a2 a3 c1 c2 c3
  simp only [Function.comp_apply] at a1 a2 a3
  rw [ccov_comm (μ := mS) (m := sV) G2 G1] at c1 c2 c3
  refine ⟨?_, ?_, ?_⟩
  · simp only [C11, C12, C22]; rw [← a1, c1]
    have : s * s * ccov mS sV G1 G1 ω + s * -s * ccov mS sV G1 G2 ω + -s * s * ccov mS sV G1 G2 ω +
      -s * -s * ccov mS sV G2 G2 ω = s * s * (ccov mS sV G1 G1 ω - 2 * ccov mS sV G1 G2 ω +
        ccov mS sV G2 G2 ω) := by ring
    rw [this, hs]; ring
  · simp only [C11, C12, C22]; rw [← a2, c2]
    have : s * s * ccov mS sV G1 G1 ω + s * s * ccov mS sV G1 G2 ω + -s * s * ccov mS sV G1 G2 ω +
      -s * s * ccov mS sV G2 G2 ω = s * s * (ccov mS sV G1 G1 ω - ccov mS sV G2 G2 ω) := by ring
    rw [this, hs]; ring
  · simp only [C11, C12, C22]; rw [← a3, c3]
    have : s * s * ccov mS sV G1 G1 ω + s * s * ccov mS sV G1 G2 ω + s * s * ccov mS sV G1 G2 ω +
      s * s * ccov mS sV G2 G2 ω = s * s * (ccov mS sV G1 G1 ω + 2 * ccov mS sV G1 G2 ω +
        ccov mS sV G2 G2 ω) := by ring
    rw [this, hs]; ring

theorem zero_of_two_kernels {a b c v1 v2 : ℝ} (hv : v1 ≠ 0 ∨ v2 ≠ 0)
    (k1 : a * v1 + b * v2 = 0) (k2 : b * v1 + c * v2 = 0)
    (k3 : (a - 2 * b + c) / 2 * v1 + (a - c) / 2 * v2 = 0)
    (k4 : (a - c) / 2 * v1 + (a + 2 * b + c) / 2 * v2 = 0) : a = 0 ∧ c = 0 := by
  have hn : 0 < v1 ^ 2 + v2 ^ 2 := by
    rcases hv with h | h
    · have := sq_pos_of_ne_zero h; positivity
    · have := sq_pos_of_ne_zero h; positivity
  have ea : a * (v1 ^ 2 + v2 ^ 2) = 0 := by linear_combination v1 * k1 + v2 * (k3 + k4 - k1)
  have ec : c * (v1 ^ 2 + v2 ^ 2) = 0 := by linear_combination v2 * k2 + v1 * (k2 + k3 - k4)
  exact ⟨(mul_eq_zero.1 ea).resolve_right hn.ne', (mul_eq_zero.1 ec).resolve_right hn.ne'⟩

theorem rank_one_false (h1 : ∀ᵐ ω ∂mS, C11 ω * C22 ω - C12 ω ^ 2 = 0)
    (h2 : ∀ᵐ ω ∂mS, 0 < trC ω) : False := by
  obtain ⟨v1, v2, hv, hk⟩ := fixed_kernel h1 h2
  have hkT := measurePreserving_tau.quasiMeasurePreserving.ae hk
  have hbad : ∀ᵐ ω ∂mS, False := by
    filter_upwards [hk, hkT, C_tau, h2] with ω ⟨k1, k2⟩ ⟨k3, k4⟩ ⟨t1, t2, t3⟩ ht
    rw [t1, t2] at k3; rw [t2, t3] at k4
    obtain ⟨ha, hc⟩ := zero_of_two_kernels hv k1 k2 k3 k4
    simp only [trC] at ht; linarith
  have := ae_iff.1 hbad
  simp only [not_false_eq_true, Set.ofPred_true, measure_univ] at this
  exact one_ne_zero this

/-- **Proposition 3.4 for the planar observation**: the conditional covariance of the parameter
derivative given `(s, V)` vanishes a.e. or is positive definite a.e. -/
theorem rank_dichotomy_two :
    (∀ᵐ ω ∂mS, C11 ω = 0 ∧ C12 ω = 0 ∧ C22 ω = 0) ∨
      (∀ᵐ ω ∂mS, 0 < C11 ω ∧ 0 < C11 ω * C22 ω - C12 ω ^ 2) := by
  have m11 := (sm_C11.mono (sigV_le PV)).measurable
  have m12 := (sm_C12.mono (sigV_le PV)).measurable
  have m22 := (sm_C22.mono (sigV_le PV)).measurable
  have hZ0 : MeasurableSet {ω : Om | C11 ω = 0 ∧ C22 ω = 0} :=
    (m11 (measurableSet_singleton 0)).inter (m22 (measurableSet_singleton 0))
  rcases ae_set_dichotomy hZ0 Z0_inv with h | h
  · left
    filter_upwards [h, ae_psd_C] with ω ⟨ha, hc⟩ hp
    have hb := hp.diag.2.2
    rw [ha, zero_mul] at hb
    exact ⟨ha, pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hb (sq_nonneg _)), hc⟩
  · have ht : ∀ᵐ ω ∂mS, 0 < trC ω := by
      filter_upwards [h, ae_psd_C] with ω hω hp
      obtain ⟨ha, hc, -⟩ := hp.diag
      simp only [trC]
      by_contra hle
      exact hω ⟨by linarith, by linarith⟩
    have hZd : MeasurableSet {ω : Om | C11 ω * C22 ω - C12 ω ^ 2 = 0} :=
      ((m11.mul m22).sub (m12.pow_const 2)) (measurableSet_singleton 0)
    rcases ae_set_dichotomy hZd Zd_inv with h' | h'
    · exact (rank_one_false h' ht).elim
    · right
      filter_upwards [h', ae_psd_C] with ω hd hp
      obtain ⟨ha, hc, hb⟩ := hp.diag
      have hdpos : 0 < C11 ω * C22 ω - C12 ω ^ 2 :=
        lt_of_le_of_ne (by linarith) (Ne.symm hd)
      refine ⟨?_, hdpos⟩
      by_contra hle
      have h0 : C11 ω = 0 := le_antisymm (not_lt.1 hle) ha
      rw [h0, zero_mul] at hdpos
      nlinarith [sq_nonneg (C12 ω)]

end RiemannCurve
