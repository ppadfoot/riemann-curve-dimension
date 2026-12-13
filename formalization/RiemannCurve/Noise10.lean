import RiemannCurve.Noise9
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # The noise estimate, part 10: orthogonality in coordinates and approximation

For an orthonormal basis `bs` of `E` we write `G_i = ⟪G, bs i⟫`, `μ_i = E[G_i | s, V]` and
`C_ij = Cov(G_i, G_j | s, V)`.  We prove the orthogonality relations used in the proof of
Proposition 4.1 for general integrands of polynomial growth in the noisy observation, and the
approximation of bounded `σ(s, V)`-measurable functions by smooth functions of `(s, V)`. -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem obsG_eq_fG (P : ℂ →L[ℝ] E) (ω : Om) : obsG P ω = fG P 1 ω.1 ω.2.2 ω.2.1 := rfl

theorem obsV_eq_Vf (P : ℂ →L[ℝ] E) (ω : Om) : obsV P ω = Vf P ω.1 ω.2.2 ω.2.1 := rfl

theorem norm_obsG_le' (P : ℂ →L[ℝ] E) (ω : Om) : ‖obsG P ω‖ ≤ BG P 1 := norm_fG_le P 1 _ _ _

theorem norm_obsV_le' (P : ℂ →L[ℝ] E) (ω : Om) : ‖obsV P ω‖ ≤ Rb P := norm_Vf_le P _ _ _

theorem Rb_nonneg (P : ℂ →L[ℝ] E) : 0 ≤ Rb P := (norm_nonneg _).trans (norm_Vf_le P ⟨.three, false, 0⟩ 0 0)

theorem Kpoly_nonneg {r : ℝ} (hr : 0 < r) {R : ℝ} (hR : 0 ≤ R) (m : ℕ) : 0 ≤ Kpoly E r R m :=
  mul_nonneg (by positivity) (integral_nonneg fun w => mul_nonneg (gk_pos hr.ne' w).le (by positivity))

/-- A function of `(s, V, Q)` is integrable under the noisy law if it has polynomial growth in `Q`. -/
theorem integrable_sVQ (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) {F : St → ℝ → E → E → ℝ}
    (hFm : ∀ k, Measurable fun p : ℝ × E × E => F k p.1 p.2.1 p.2.2) {C : ℝ} {m : ℕ}
    (hFb : ∀ k, ∀ y ∈ U01, ∀ v, ‖v‖ ≤ Rb P → ∀ z, |F k y v z| ≤ C * (1 + ‖z‖) ^ m) :
    Integrable (fun q => F q.1.1 q.1.2.2 (obsV P q.1) (Qn P q)) (nuR E r) := by
  have h0 : Measurable fun p : St × (ℝ × E × E) => F p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    measurable_from_prod_countable_right hFm
  have hG : Measurable (Function.uncurry fun (ω : Om) (z : E) => F ω.1 ω.2.2 (obsV P ω) z) := by
    have := h0.comp (measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk
      (((measurable_obsV P).comp measurable_fst).prodMk measurable_snd)))
    exact this
  exact integrable_nuR_poly P hr hG fun ω _ hy z => hFb ω.1 ω.2.2 hy _ (norm_obsV_le' P ω) z

/-- **Orthogonality to functions of the noisy observation**, general form:
`E[(A - E[A | s, V]) F(s, V, Q)] = 0` for `F` of polynomial growth in `Q`. -/
theorem orth_sigV (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) {A : Om → ℝ} (hA : AB mS A)
    {F : St → ℝ → E → E → ℝ} (hFm : ∀ k, Measurable fun p : ℝ × E × E => F k p.1 p.2.1 p.2.2)
    {C : ℝ} {m : ℕ} (hFb : ∀ k, ∀ y ∈ U01, ∀ v, ‖v‖ ≤ Rb P → ∀ z, |F k y v z| ≤ C * (1 + ‖z‖) ^ m) :
    ∫ q, (A q.1 - mS[A|sigV P] q.1) * F q.1.1 q.1.2.2 (obsV P q.1) (Qn P q) ∂(nuR E r) = 0 := by
  classical
  have hRb := Rb_nonneg P
  have hC : 0 ≤ C := by
    have h := hFb ⟨.three, false, 0⟩ (1 / 2) ⟨by norm_num, by norm_num⟩ 0 (by rw [norm_zero]; exact hRb) 0
    simp only [norm_zero, add_zero, one_pow, mul_one] at h
    exact (abs_nonneg _).trans h
  set S : Set (St × ℝ × E) := {p | p.2.1 ∈ U01 ∧ ‖p.2.2‖ ≤ Rb P}
  have hS : MeasurableSet S :=
    (measurable_snd.fst measurableSet_U01).inter (measurableSet_le measurable_snd.snd.norm measurable_const)
  have h0 : Measurable fun p : St × (ℝ × E × E) => F p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    measurable_from_prod_countable_right hFm
  set Ψ : St × ℝ × E → E → ℝ := fun p ζ => if p ∈ S then F p.1 p.2.1 p.2.2 (p.2.2 + ζ) else 0
  have hΨm : Measurable (Function.uncurry Ψ) := by
    refine Measurable.ite (measurable_fst hS) ?_ measurable_const
    exact h0.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      (measurable_fst.snd.snd.prodMk (measurable_fst.snd.snd.add measurable_snd))))
  have hae : (fun q : Om × E => (A q.1 - mS[A|sigV P] q.1) * F q.1.1 q.1.2.2 (obsV P q.1) (Qn P q))
      =ᵐ[nuR E r] fun q => (A q.1 - mS[A|sigV P] q.1) * Ψ (obsMap P q.1) q.2 := by
    filter_upwards [ae_U01_nuR (E := E) r] with q hq
    have hmem : obsMap P q.1 ∈ S := ⟨hq.2, norm_obsV_le' P q.1⟩
    simp only [Ψ, if_pos hmem]; rfl
  rw [integral_congr_ae hae]
  refine nuR_condExp_orth P hr hA hΨm ?_ (B := C * Kpoly E r (Rb P) m) ?_
  · set G : Om → E → ℝ := fun ω z => if obsMap P ω ∈ S then F ω.1 ω.2.2 (obsV P ω) z else 0
    have e : (fun q : Om × E => Ψ (obsMap P q.1) q.2) = fun q => G q.1 (Qn P q) := by
      funext q; rfl
    rw [e]
    have hGm : Measurable (Function.uncurry G) := by
      refine Measurable.ite ((measurable_obsMap P).comp measurable_fst hS) ?_ measurable_const
      exact h0.comp (measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk
        (((measurable_obsV P).comp measurable_fst).prodMk measurable_snd)))
    refine integrable_nuR_poly P hr hGm (C := C) (p := m) fun ω _ _ z => ?_
    simp only [G]
    split_ifs with h
    · exact hFb _ _ h.1 _ h.2 z
    · rw [abs_zero]; positivity
  · intro p
    by_cases hp : p ∈ S
    · simp only [Ψ, if_pos hp]
      rw [integral_gaussM]
      have hint : Integrable fun ζ : E => gk r ζ * (C * (1 + ‖p.2.2 + ζ‖) ^ m) := by
        have h := ((integrable_gk_poly_shift (E := E) hr p.2.2 m).comp_add_right p.2.2).const_mul C
        refine h.congr (Eventually.of_forall fun ζ => ?_)
        simp only [add_sub_cancel_right]; rw [add_comm ζ]; ring
      calc |∫ ζ, gk r ζ * F p.1 p.2.1 p.2.2 (p.2.2 + ζ)|
          ≤ ∫ ζ, |gk r ζ * F p.1 p.2.1 p.2.2 (p.2.2 + ζ)| := abs_integral_le_integral_abs
        _ ≤ ∫ ζ, gk r ζ * (C * (1 + ‖p.2.2 + ζ‖) ^ m) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hint
            (Eventually.of_forall fun ζ => ?_)
          dsimp only
          rw [abs_mul, abs_of_pos (gk_pos hr.ne' ζ)]
          exact mul_le_mul_of_nonneg_left (hFb _ _ hp.1 _ hp.2 _) (gk_pos hr.ne' ζ).le
        _ = C * ∫ z, gk r (z - p.2.2) * (1 + ‖z‖) ^ m := by
          rw [← integral_const_mul,
            ← integral_add_right_eq_self (fun z => C * (gk r (z - p.2.2) * (1 + ‖z‖) ^ m)) p.2.2]
          congr 1; funext ζ; simp only [add_sub_cancel_right]; rw [add_comm ζ]; ring
        _ ≤ C * Kpoly E r (Rb P) m := mul_le_mul_of_nonneg_left (integral_gk_poly_shift_le hr hp.2 m) hC
    · simp only [Ψ, if_neg hp, integral_zero, abs_zero]
      exact mul_nonneg hC (Kpoly_nonneg hr hRb m)

/-! ### Coordinates -/

variable {ι : Type*} [Fintype ι]

/-- The coordinates `G_i = ⟪G, bs i⟫` of the tangent observation. -/
def Gc (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) (i : ι) (ω : Om) : ℝ := ⟪obsG P ω, bs i⟫

/-- The conditional means `μ_i = E[G_i | s, V]`. -/
def μc (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) (i : ι) : Om → ℝ := mS[Gc P bs i|sigV P]

/-- The conditional covariance matrix `C_ij = Cov(G_i, G_j | s, V)`. -/
def Cv (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) (i j : ι) : Om → ℝ :=
  ccov mS (sigV P) (Gc P bs i) (Gc P bs j)

theorem abs_inner_bs_le (bs : OrthonormalBasis ι ℝ E) (x : E) (i : ι) : |⟪x, bs i⟫| ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm x (bs i)
  rwa [bs.orthonormal.1 i, mul_one] at h

theorem abs_Gc_le (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) (i : ι) (ω : Om) :
    |Gc P bs i ω| ≤ BG P 1 :=
  (abs_inner_bs_le bs _ i).trans (norm_obsG_le' P ω)

theorem measurable_Gc (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) (i : ι) : Measurable (Gc P bs i) :=
  Measurable.inner (𝕜 := ℝ) (measurable_obsG P) measurable_const

theorem AB_Gc (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) (i : ι) : AB mS (Gc P bs i) :=
  AB.of_bound (measurable_Gc P bs i) (abs_Gc_le P bs i)

theorem stronglyMeasurable_μc (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) (i : ι) :
    StronglyMeasurable[sigV P] (μc P bs i) := stronglyMeasurable_condExp

theorem measurable_μc (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) (i : ι) : Measurable (μc P bs i) :=
  ((stronglyMeasurable_μc P bs i).mono (sigV_le P)).measurable

theorem measurable_Cc (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) (i j : ι) : Measurable (Cv P bs i j) :=
  ((stronglyMeasurable_ccov (μ := mS) (m := sigV P) _ _).mono (sigV_le P)).measurable

theorem ae_abs_μc_le (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) (i : ι) :
    ∀ᵐ ω ∂mS, |μc P bs i ω| ≤ BG P 1 := by
  have h : ∀ᵐ ω ∂mS, |Gc P bs i ω| ≤ ((⟨BG P 1, BG_nonneg P 1⟩ : NNReal) : ℝ) :=
    Eventually.of_forall (abs_Gc_le P bs i)
  exact ae_bdd_condExp_of_ae_bdd (m := sigV P) h

theorem ae_abs_Cc_le (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) (i j : ι) :
    ∀ᵐ ω ∂mS, |Cv P bs i j ω| ≤ (2 * BG P 1) ^ 2 := by
  have hB := BG_nonneg P 1
  have h : ∀ᵐ ω ∂mS, |((Gc P bs i - μc P bs i) * (Gc P bs j - μc P bs j)) ω| ≤
      ((⟨(2 * BG P 1) ^ 2, by positivity⟩ : NNReal) : ℝ) := by
    filter_upwards [ae_abs_μc_le P bs i, ae_abs_μc_le P bs j] with ω h1 h2
    simp only [Pi.mul_apply, Pi.sub_apply, NNReal.coe_mk, abs_mul]
    have a1 : |Gc P bs i ω - μc P bs i ω| ≤ 2 * BG P 1 :=
      (abs_sub _ _).trans (by linarith [abs_Gc_le P bs i ω])
    have a2 : |Gc P bs j ω - μc P bs j ω| ≤ 2 * BG P 1 :=
      (abs_sub _ _).trans (by linarith [abs_Gc_le P bs j ω])
    rw [sq]; exact mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
  exact ae_bdd_condExp_of_ae_bdd (m := sigV P) h

/-- `E[(G_i - μ_i) G_j | s, V] = C_ij`. -/
theorem condExp_GG (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) (i j : ι) :
    mS[fun ω => (Gc P bs i ω - μc P bs i ω) * Gc P bs j ω|sigV P] =ᵐ[mS] Cv P bs i j := by
  have hm := sigV_le P
  have hGi := AB_Gc P bs i
  have hGj := AB_Gc P bs j
  have hμi : AB mS (μc P bs i) := hGi.condExp hm
  have hμj : AB mS (μc P bs j) := hGj.condExp hm
  have e : (fun ω => (Gc P bs i ω - μc P bs i ω) * Gc P bs j ω) =
      (Gc P bs i - μc P bs i) * (Gc P bs j - μc P bs j) + μc P bs j * (Gc P bs i - μc P bs i) := by
    funext ω; simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]; ring
  rw [e]
  have i1 := ((hGi.sub hμi).mul (hGj.sub hμj)).integrable
  have i2 := (hμj.mul (hGi.sub hμi)).integrable
  have h4 : mS[μc P bs i|sigV P] = μc P bs i :=
    condExp_of_stronglyMeasurable hm (stronglyMeasurable_μc P bs i) hμi.integrable
  filter_upwards [condExp_add i1 i2 (sigV P),
    condExp_mul_left' (stronglyMeasurable_μc P bs j) hμj (hGi.sub hμi),
    condExp_sub hGi.integrable hμi.integrable (sigV P)] with ω h1 h2 h3
  rw [h1, Pi.add_apply, h2, Pi.mul_apply, h3, Pi.sub_apply, h4]
  simp only [μc, Cv, ccov, sub_self, mul_zero, add_zero]

/-- A bounded function of `ω` lifted to the noisy space. -/
theorem AB.lift {A : Om → ℝ} (hA : AB mS A) (r : ℝ) :
    AEStronglyMeasurable (fun q : Om × E => A q.1) (nuR E r) ∧
      ∃ C, ∀ᵐ q ∂(nuR E r), ‖A q.1‖ ≤ C := by
  obtain ⟨h1, C, hC⟩ := hA
  refine ⟨h1.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (μ := mS) (ν := gaussM E r)),
    C, ?_⟩
  have := (Measure.quasiMeasurePreserving_fst (μ := mS) (ν := gaussM E r)).ae hC
  filter_upwards [this] with q hq; rw [Real.norm_eq_abs]; exact hq

/-- **Orthogonality, first form**: `E[(G_i - μ_i) F(s, V, Q)] = 0`. -/
theorem orthG (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) {r : ℝ} (hr : 0 < r) (i : ι)
    {F : St → ℝ → E → E → ℝ} (hFm : ∀ k, Measurable fun p : ℝ × E × E => F k p.1 p.2.1 p.2.2)
    {C : ℝ} {m : ℕ} (hFb : ∀ k, ∀ y ∈ U01, ∀ v, ‖v‖ ≤ Rb P → ∀ z, |F k y v z| ≤ C * (1 + ‖z‖) ^ m) :
    ∫ q, (Gc P bs i q.1 - μc P bs i q.1) * F q.1.1 q.1.2.2 (obsV P q.1) (Qn P q) ∂(nuR E r) = 0 :=
  orth_sigV P hr (AB_Gc P bs i) hFm hFb

/-- **Orthogonality, second form**: `E[(G_i - μ_i) G_j F(s, V, Q)] = E[C_ij F(s, V, Q)]`. -/
theorem orthGG (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) {r : ℝ} (hr : 0 < r) (i j : ι)
    {F : St → ℝ → E → E → ℝ} (hFm : ∀ k, Measurable fun p : ℝ × E × E => F k p.1 p.2.1 p.2.2)
    {C : ℝ} {m : ℕ} (hFb : ∀ k, ∀ y ∈ U01, ∀ v, ‖v‖ ≤ Rb P → ∀ z, |F k y v z| ≤ C * (1 + ‖z‖) ^ m) :
    ∫ q, (Gc P bs i q.1 - μc P bs i q.1) * Gc P bs j q.1 * F q.1.1 q.1.2.2 (obsV P q.1) (Qn P q) ∂(nuR E r) =
      ∫ q, Cv P bs i j q.1 * F q.1.1 q.1.2.2 (obsV P q.1) (Qn P q) ∂(nuR E r) := by
  set A : Om → ℝ := fun ω => (Gc P bs i ω - μc P bs i ω) * Gc P bs j ω
  have hA : AB mS A := ((AB_Gc P bs i).sub ((AB_Gc P bs i).condExp (sigV_le P))).mul (AB_Gc P bs j)
  have hAc : AB mS (mS[A|sigV P]) := hA.condExp (sigV_le P)
  have hF := integrable_sVQ P hr hFm hFb
  have h0 := orth_sigV P hr hA hFm hFb
  obtain ⟨a1, c1, hc1⟩ := hA.lift (E := E) r
  obtain ⟨a2, c2, hc2⟩ := hAc.lift (E := E) r
  have i1 : Integrable (fun q : Om × E => A q.1 * F q.1.1 q.1.2.2 (obsV P q.1) (Qn P q)) (nuR E r) :=
    hF.bdd_mul (c := c1) a1 hc1
  have i2 : Integrable (fun q : Om × E => mS[A|sigV P] q.1 * F q.1.1 q.1.2.2 (obsV P q.1) (Qn P q))
      (nuR E r) := hF.bdd_mul (c := c2) a2 hc2
  simp only [sub_mul] at h0
  rw [integral_sub i1 i2, sub_eq_zero] at h0
  rw [show (fun q : Om × E => (Gc P bs i q.1 - μc P bs i q.1) * Gc P bs j q.1 *
      F q.1.1 q.1.2.2 (obsV P q.1) (Qn P q)) = fun q => A q.1 * F q.1.1 q.1.2.2 (obsV P q.1) (Qn P q)
      from rfl, h0]
  refine integral_congr_ae ?_
  have := (Measure.quasiMeasurePreserving_fst (μ := mS) (ν := gaussM E r)).ae (condExp_GG P bs i j)
  filter_upwards [this] with q hq
  rw [show mS[A|sigV P] q.1 = Cv P bs i j q.1 from hq]

/-! ### Smooth approximation of `σ(s, V)`-measurable functions -/

/-- **Smooth approximation** in `L²(m)` of a bounded `σ(s, V)`-measurable function by smooth,
compactly supported functions of `(y, V)` at each finite state. -/
theorem exists_smooth_sigV (P : ℂ →L[ℝ] E) {A : Om → ℝ} (hA : StronglyMeasurable[sigV P] A) {K : ℝ}
    (hK : ∀ᵐ ω ∂mS, |A ω| ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : St → ℝ × E → ℝ, (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k)) ∧ (∀ k, HasCompactSupport (g k)) ∧
      (∀ k u, |g k u| ≤ K + 1) ∧ ∫ ω, (A ω - g ω.1 (ω.2.2, obsV P ω)) ^ 2 ∂mS ≤ ε := by
  have hK0 : 0 ≤ K := by obtain ⟨ω, hω⟩ := hK.exists; exact (abs_nonneg _).trans hω
  have hA' : StronglyMeasurable[(inferInstance : MeasurableSpace (St × ℝ × E)).comap (obsMap P)] A := hA
  obtain ⟨h, hhm, hAh⟩ := StronglyMeasurable.exists_eq_measurable_comp (f := obsMap P) hA'
  set ψ : St × ℝ × E → ℝ := fun p => max (-K) (min K (h p))
  have hψm : Measurable ψ := measurable_const.max (measurable_const.min hhm.measurable)
  have hψb : ∀ p, |ψ p| ≤ K := fun p =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hAψ : ∀ᵐ ω ∂mS, A ω = ψ (obsMap P ω) := by
    filter_upwards [hK] with ω hω
    have e : A ω = h (obsMap P ω) := by rw [hAh]; rfl
    rw [abs_le] at hω
    simp only [ψ, ← e]; rw [min_eq_right hω.2, max_eq_right hω.1]
  set ε' := ε / (2 * K + 1)
  have hε' : 0 < ε' := div_pos hε (by linarith)
  choose g hgc hgs hgb hgi using fun k => exists_smooth_approx (lawK P k) (ψ := fun u => ψ (k, u))
    (hψm.comp measurable_prodMk_left) (fun u => hψb (k, u)) hε'
  refine ⟨g, hgc, hgs, hgb, ?_⟩
  have hgm : Measurable fun p : St × ℝ × E => g p.1 p.2 :=
    measurable_from_prod_countable_right fun k => (hgc k).continuous.measurable
  set Φ : St × ℝ × E → ℝ := fun p => |ψ p - g p.1 p.2|
  have hΦm : Measurable Φ := continuous_abs.measurable.comp (hψm.sub hgm)
  have hL1 : ∫ ω, Φ (obsMap P ω) ∂mS ≤ ε' := by
    refine (integrable_of_lintegral_le (f := fun ω => Φ (obsMap P ω)) (hΦm.comp (measurable_obsMap P))
      (fun _ => abs_nonneg _) hε'.le ?_).2
    rw [lintegral_obsMap P (F := fun p => ENNReal.ofReal (Φ p)) (ENNReal.measurable_ofReal.comp hΦm)]
    have hk : ∀ k, ∫⁻ u, ENNReal.ofReal (Φ (k, u)) ∂(lawK P k) ≤ ENNReal.ofReal ε' := fun k => by
      have hint : Integrable (fun u => Φ (k, u)) (lawK P k) :=
        Integrable.of_bound (hΦm.comp measurable_prodMk_left).aestronglyMeasurable (2 * K + 1)
          (Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_abs]
            exact (abs_sub _ _).trans (by linarith [hψb (k, u), hgb k u]))
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hgi k)
    calc (Fintype.card St : ℝ≥0∞)⁻¹ * ∑ k, ∫⁻ u, ENNReal.ofReal (Φ (k, u)) ∂(lawK P k)
        ≤ (Fintype.card St : ℝ≥0∞)⁻¹ * ∑ _k : St, ENNReal.ofReal ε' := by
          gcongr with k; exact hk k
      _ = ENNReal.ofReal ε' := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  have hAm : Measurable A := (hA.mono (sigV_le P)).measurable
  have hgV : Measurable fun ω : Om => g ω.1 (ω.2.2, obsV P ω) := hgm.comp (measurable_obsMap P)
  have hint1 : Integrable (fun ω => (A ω - g ω.1 (ω.2.2, obsV P ω)) ^ 2) mS := by
    refine Integrable.of_bound ((hAm.sub hgV).pow_const 2).aestronglyMeasurable ((2 * K + 1) ^ 2) ?_
    filter_upwards [hK] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hgb ω.1 (ω.2.2, obsV P ω)])) 2
  have hint2 : Integrable (fun ω => (2 * K + 1) * Φ (obsMap P ω)) mS :=
    (Integrable.of_bound (f := fun ω => Φ (obsMap P ω)) (hΦm.comp (measurable_obsMap P)).aestronglyMeasurable
      (2 * K + 1) (Eventually.of_forall fun ω => by
        simp only [Φ]
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith [hψb (obsMap P ω), hgb (obsMap P ω).1 (obsMap P ω).2]))).const_mul _
  calc ∫ ω, (A ω - g ω.1 (ω.2.2, obsV P ω)) ^ 2 ∂mS ≤ ∫ ω, (2 * K + 1) * Φ (obsMap P ω) ∂mS := by
        refine integral_mono_ae hint1 hint2 ?_
        filter_upwards [hK, hAψ] with ω h1 h2
        have hle : |A ω - g ω.1 (ω.2.2, obsV P ω)| ≤ 2 * K + 1 :=
          (abs_sub _ _).trans (by linarith [hgb ω.1 (ω.2.2, obsV P ω)])
        have hΦ : Φ (obsMap P ω) = |A ω - g ω.1 (ω.2.2, obsV P ω)| := by rw [h2]; rfl
        rw [hΦ, ← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    _ = (2 * K + 1) * ∫ ω, Φ (obsMap P ω) ∂mS := integral_const_mul _ _
    _ ≤ (2 * K + 1) * ε' := mul_le_mul_of_nonneg_left hL1 (by linarith)
    _ = ε := by simp only [ε']; field_simp

/-- The squared error of a smooth approximation at the noisy observation. -/
theorem sq_err_nuR (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) {A : Om → ℝ} (hAm : Measurable A) {K : ℝ}
    (hK : ∀ᵐ ω ∂mS, |A ω| ≤ K) {g : St → ℝ × E → ℝ} (hgm : ∀ k, Measurable (g k))
    (hgb : ∀ k u, |g k u| ≤ K + 1) :
    ∫ q, (A q.1 - g q.1.1 (q.1.2.2, Qn P q)) ^ 2 ∂(nuR E r) ≤
      2 * ∫ ω, (A ω - g ω.1 (ω.2.2, obsV P ω)) ^ 2 ∂mS +
        2 * ∫ q, (g q.1.1 (q.1.2.2, Qn P q) - g q.1.1 (q.1.2.2, obsV P q.1)) ^ 2 ∂(nuR E r) := by
  have := nuR_prob (E := E) hr
  have := gaussM_prob (E := E) hr
  have hK0 : 0 ≤ K := by obtain ⟨ω, hω⟩ := hK.exists; exact (abs_nonneg _).trans hω
  have hg2 : Measurable fun p : St × ℝ × E => g p.1 p.2 := measurable_from_prod_countable_right hgm
  have hgQ : Measurable fun q : Om × E => g q.1.1 (q.1.2.2, Qn P q) :=
    hg2.comp (measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk (measurable_Qn P)))
  have hgV : Measurable fun q : Om × E => g q.1.1 (q.1.2.2, obsV P q.1) :=
    hg2.comp (measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk ((measurable_obsV P).comp measurable_fst)))
  have hAq : Measurable fun q : Om × E => A q.1 := hAm.comp measurable_fst
  have hKq := (Measure.quasiMeasurePreserving_fst (μ := mS) (ν := gaussM E r)).ae hK
  have bnd : ∀ {f : Om × E → ℝ}, Measurable f → (∀ᵐ q ∂(nuR E r), |f q| ≤ 2 * K + 2) →
      Integrable (fun q => f q ^ 2) (nuR E r) := fun {f} hf hb =>
    Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable ((2 * K + 2) ^ 2) (by
      filter_upwards [hb] with q hq
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hq 2)
  have i0 := bnd (f := fun q => A q.1 - g q.1.1 (q.1.2.2, Qn P q)) (hAq.sub hgQ) (by
    filter_upwards [hKq] with q hq
    exact (abs_sub _ _).trans (by linarith [hgb q.1.1 (q.1.2.2, Qn P q)]))
  have i1 := bnd (f := fun q => A q.1 - g q.1.1 (q.1.2.2, obsV P q.1)) (hAq.sub hgV) (by
    filter_upwards [hKq] with q hq
    exact (abs_sub _ _).trans (by linarith [hgb q.1.1 (q.1.2.2, obsV P q.1)]))
  have i2 := bnd (f := fun q => g q.1.1 (q.1.2.2, Qn P q) - g q.1.1 (q.1.2.2, obsV P q.1)) (hgQ.sub hgV) (Eventually.of_forall fun q =>
    (abs_sub _ _).trans (by linarith [hgb q.1.1 (q.1.2.2, Qn P q), hgb q.1.1 (q.1.2.2, obsV P q.1)]))
  have e1 : ∫ q, (A q.1 - g q.1.1 (q.1.2.2, obsV P q.1)) ^ 2 ∂(nuR E r) =
      ∫ ω, (A ω - g ω.1 (ω.2.2, obsV P ω)) ^ 2 ∂mS := by
    unfold nuR
    rw [integral_fun_fst (fun ω : Om => (A ω - g ω.1 (ω.2.2, obsV P ω)) ^ 2), probReal_univ, one_smul]
  rw [← e1, ← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
  refine integral_mono i0 ((i1.const_mul 2).add (i2.const_mul 2)) fun q => ?_
  simp only
  nlinarith [sq_nonneg (A q.1 - 2 * g q.1.1 (q.1.2.2, obsV P q.1) + g q.1.1 (q.1.2.2, Qn P q))]

end RiemannCurve
