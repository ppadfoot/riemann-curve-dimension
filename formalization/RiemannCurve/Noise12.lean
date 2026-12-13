import RiemannCurve.Noise11

/-! # The noise estimate, part 12: the main estimate for fixed approximations

With smooth approximations `b = Σ g_i e_i` of `μ` and `B_ij` of `C_ij`, integration by parts and
the three orthogonality identities give
`E[χ MᵀCM] = -r E[R] - E[χ ⟪μ - b(Q), D⟫] + E[χ ⟪b(Q) - μ, M⟫ ⟪Z, G⟫] - E[χ Σ (C - B(Q))_ij M_i (Z_j - M_j)]`,
and each term on the right is estimated by the approximation errors and the uniform moment bounds. -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {ι : Type*} [Fintype ι]

/-- The vector approximation `b = Σ g_i e_i`. -/
def bv (bs : OrthonormalBasis ι ℝ E) (g : ι → St → ℝ × E → ℝ) (k : St) (y : ℝ) (z : E) : E :=
  ∑ i, g i k (y, z) • bs i

/-- Its `y`-derivative. -/
def bvD (bs : OrthonormalBasis ι ℝ E) (g : ι → St → ℝ × E → ℝ) (k : St) (y : ℝ) (z : E) : E :=
  ∑ i, yD (g i k) (y, z) • bs i

theorem smoothB_bv (bs : OrthonormalBasis ι ℝ E) {g : ι → St → ℝ × E → ℝ}
    (hgc : ∀ i k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g i k)) (hgs : ∀ i k, HasCompactSupport (g i k))
    (k : St) : SmoothB (bv bs g k) (bvD bs g k) :=
  smoothB_of bs (g := fun i => g i k) (fun i => hgc i k) (fun i => hgs i k)

theorem exists_bound_bv (bs : OrthonormalBasis ι ℝ E) {g : ι → St → ℝ × E → ℝ}
    (hgc : ∀ i k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g i k)) (hgs : ∀ i k, HasCompactSupport (g i k)) :
    ∃ Bb, ∀ k y z, ‖bv bs g k y z‖ ≤ Bb ∧ ‖bvD bs g k y z‖ ≤ Bb := by
  choose Bk hBk using fun k => (smoothB_bv bs hgc hgs k).bdd
  have h0 : ∀ k, 0 ≤ Bk k := fun k => (norm_nonneg _).trans (hBk k 0 0).1
  refine ⟨∑ k, Bk k, fun k y z => ?_⟩
  have hle : Bk k ≤ ∑ k, Bk k := Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ k)
  exact ⟨(hBk k y z).1.trans hle, (hBk k y z).2.trans hle⟩

theorem μv_sub_bv (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) (g : ι → St → ℝ × E → ℝ) (ω : Om)
    (k : St) (y : ℝ) (z : E) :
    μv P bs ω - bv bs g k y z = ∑ i, (μc P bs i ω - g i k (y, z)) • bs i := by
  rw [μv, bv, ← Finset.sum_sub_distrib]
  simp_rw [sub_smul]

theorem abs_inner_μv_sub_bv_le (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) (g : ι → St → ℝ × E → ℝ)
    (ω : Om) (k : St) (y : ℝ) (z w : E) :
    |⟪μv P bs ω - bv bs g k y z, w⟫| ≤ ∑ i, |μc P bs i ω - g i k (y, z)| * ‖w‖ := by
  rw [μv_sub_bv, inner_sum_smul_bs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_inner_bs_le bs w i) (abs_nonneg _)

/-- The arithmetic-geometric mean inequality with a weight. -/
theorem amgm {t : ℝ} (ht : 0 < t) (a b : ℝ) : a * b ≤ (t * a ^ 2 + b ^ 2 / t) / 2 := by
  have h := sq_nonneg (t * a - b)
  have e : t * a ^ 2 + b ^ 2 / t - 2 * (a * b) = (t * a - b) ^ 2 / t := by
    field_simp; ring
  have : 0 ≤ (t * a - b) ^ 2 / t := div_nonneg h ht.le
  linarith

/-- The constant bounding `∫ domW`. -/
def cWd (P : ℂ →L[ℝ] E) : ℝ := 1 + 2 * gmom E 4 + 2 * (2 + 3 * BG P 1) ^ 2 * (1 + gmom E 4)

theorem cWd_nonneg (P : ℂ →L[ℝ] E) : 0 ≤ cWd P := by
  have := gmom_nonneg (E := E) 4; unfold cWd; positivity

theorem ae_noise_facts (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) (r : ℝ) :
    ∀ᵐ q ∂(nuR E r), (q.1.2.1 ∈ U01 ∧ q.1.2.2 ∈ U01) ∧ (∀ i, |μc P bs i q.1| ≤ BG P 1) ∧
      ∀ i j, |Cv P bs i j q.1| ≤ (2 * BG P 1) ^ 2 := by
  have h1 : ∀ᵐ ω ∂mS, (∀ i, |μc P bs i ω| ≤ BG P 1) ∧ ∀ i j, |Cv P bs i j ω| ≤ (2 * BG P 1) ^ 2 := by
    rw [eventually_and, ae_all_iff, ae_all_iff]
    exact ⟨ae_abs_μc_le P bs, fun i => ae_all_iff.2 fun j => ae_abs_Cc_le P bs i j⟩
  have h2 := (Measure.quasiMeasurePreserving_fst (μ := mS) (ν := gaussM E r)).ae h1
  filter_upwards [ae_U01_nuR (E := E) r, h2] with q hq hq2
  exact ⟨hq, hq2⟩

set_option maxHeartbeats 4000000 in
/-- **The main estimate** for fixed approximations `g` of `μ` and `B` of `C`. -/
theorem T0_bound (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {α : ℝ} (χ : Cutoff α) {g : ι → St → ℝ × E → ℝ}
    (hgc : ∀ i k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g i k)) (hgs : ∀ i k, HasCompactSupport (g i k))
    {Kg : ℝ} (hgb : ∀ i k u, |g i k u| ≤ Kg) {Bb : ℝ}
    (hBb : ∀ k y z, ‖bv bs g k y z‖ ≤ Bb ∧ ‖bvD bs g k y z‖ ≤ Bb)
    {B : ι → ι → St → ℝ × E → ℝ} (hBm : ∀ i j k, Measurable (B i j k)) {KB : ℝ} (hKB : 0 ≤ KB)
    (hBB : ∀ i j k u, |B i j k u| ≤ KB) {t : ℝ} (ht : 0 < t) :
    |∫ q, χ.χ q.1.2.2 * ∑ i, ∑ j, Cv P bs i j q.1 * ⟪Mq P r q, bs i⟫ * ⟪Mq P r q, bs j⟫ ∂(nuR E r)| ≤
      r * (((χ.C' + 2) * (BG P 1 + Bb) + (BG P 2 + Bb)) * cWd P) +
        (1 + BG P 1) / 2 * ∑ i, (t * ∫ q, (μc P bs i q.1 - g i q.1.1 (q.1.2.2, Qn P q)) ^ 2 ∂(nuR E r) +
          cWd P / t) +
        ∑ i, ∑ j, (t * ∫ q, (Cv P bs i j q.1 - B i j q.1.1 (q.1.2.2, Qn P q)) ^ 2 ∂(nuR E r) +
          4 * cWd P / t) / 2 := by
  have := nuR_prob (E := E) hr
  have hB1 := BG_nonneg P 1
  have hB2 := BG_nonneg P 2
  have hRb := Rb_nonneg P
  have hBb0 : 0 ≤ Bb := (norm_nonneg _).trans (hBb ⟨.three, false, 0⟩ 0 0).1
  have hC'0 : 0 ≤ χ.C' := (abs_nonneg _).trans (χ.bound' 0)
  have hsm := smoothB_bv bs hgc hgs
  have hgm : ∀ i, Measurable fun p : St × ℝ × E => g i p.1 p.2 := fun i =>
    measurable_from_prod_countable_right fun k => (hgc i k).continuous.measurable
  have hBm2 : ∀ i j, Measurable fun p : St × ℝ × E => B i j p.1 p.2 := fun i j =>
    measurable_from_prod_countable_right (hBm i j)
  have hQm : Measurable fun q : Om × E => (q.1.1, q.1.2.2, Qn P q) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk (measurable_Qn P))
  obtain ⟨iW, bW⟩ := domW_bound P hr hr1
  -- the pieces
  set M := Mq P r
  set Z := Zq P r
  set D := Dq P r
  set χq : Om × E → ℝ := fun q => χ.χ q.1.2.2
  set bQ : Om × E → E := fun q => bv bs g q.1.1 q.1.2.2 (Qn P q)
  set e : ι → Om × E → ℝ := fun i q => μc P bs i q.1 - g i q.1.1 (q.1.2.2, Qn P q)
  set ec : ι → ι → Om × E → ℝ := fun i j q => Cv P bs i j q.1 - B i j q.1.1 (q.1.2.2, Qn P q)
  set f0 : Om × E → ℝ := fun q => χq q * ∑ i, ∑ j, Cv P bs i j q.1 * ⟪M q, bs i⟫ * ⟪M q, bs j⟫
  set fa : Om × E → ℝ := fun q => χq q * ∑ i, ∑ j, Cv P bs i j q.1 * ⟪M q, bs i⟫ * ⟪Z q, bs j⟫
  set fc : Om × E → ℝ := fun q => χq q * ∑ i, ∑ j, B i j q.1.1 (q.1.2.2, Qn P q) * ⟪M q, bs i⟫ *
    (⟪Z q, bs j⟫ - ⟪M q, bs j⟫)
  set fb : Om × E → ℝ := fun q => χq q * ∑ i, ∑ j, ec i j q * ⟪M q, bs i⟫ * (⟪Z q, bs j⟫ - ⟪M q, bs j⟫)
  set fd : Om × E → ℝ := fun q => χq q * (⟪obsG P q.1 - μv P bs q.1, M q⟫ * ⟪Z q, obsG P q.1⟫)
  set fe : Om × E → ℝ := fun q => χq q * ⟪obsG P q.1 - μv P bs q.1, D q⟫
  set ffg : Om × E → ℝ := fun q => χq q * ⟪μv P bs q.1 - bQ q, D q⟫ -
    χq q * (⟪bQ q - μv P bs q.1, M q⟫ * ⟪Z q, obsG P q.1⟫)
  set Lq : Om × E → ℝ := fun q => Lf P r χ (bv bs g) q.1 (Qn P q)
  set Rq : Om × E → ℝ := fun q => Rf P r χ (bv bs g) (bvD bs g) q.1 (Qn P q)
  -- identities and integrability
  obtain ⟨ia, id, hda⟩ := orth_GμMZG P bs hr χ
  obtain ⟨ic, hc0⟩ := orth_BMZM P bs hr χ hBm hKB hBB
  obtain ⟨ie, he0⟩ := orth_GμD P bs hr hr1 χ
  have hibp := ibp_nuR P hr hr1 χ hsm hBb
  have iL : Integrable Lq (nuR E r) := by
    have hm := measurable_Lf P r χ (b := bv bs g) fun k => (hsm k).meas
    exact integrable_nuR_poly P hr hm fun ω _ _ z => abs_Lf_le P hr hr1 χ (fun k y z => (hBb k y z).1) ω z
  have i0 : Integrable f0 (nuR E r) := by
    have hm : Measurable f0 := by
      refine (χ.measurable.comp measurable_fst.snd.snd).mul (Finset.measurable_sum _ fun i _ =>
        Finset.measurable_sum _ fun j _ => ?_)
      exact (((measurable_Cc P bs i j).comp measurable_fst).mul
        (Measurable.inner (𝕜 := ℝ) (measurable_Mq P r) measurable_const)).mul
        (Measurable.inner (𝕜 := ℝ) (measurable_Mq P r) measurable_const)
    refine ((Mq2_bound P hr).1.const_mul ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) *
      (2 * BG P 1) ^ 2))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_noise_facts P bs r] with q hq
    rw [Real.norm_eq_abs]
    simp only [f0, χq]
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (χ.bound _)).trans ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ j, Cv P bs i j q.1 * ⟪M q, bs i⟫ * ⟪M q, bs j⟫|
        ≤ ∑ _i : ι, (Fintype.card ι : ℝ) * ((2 * BG P 1) ^ 2 * ‖M q‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j, |Cv P bs i j q.1 * ⟪M q, bs i⟫ * ⟪M q, bs j⟫|
              ≤ ∑ _j : ι, (2 * BG P 1) ^ 2 * ‖M q‖ ^ 2 := Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_mul, show ‖M q‖ ^ 2 = ‖M q‖ * ‖M q‖ from sq _, ← mul_assoc]
                exact mul_le_mul (mul_le_mul (hq.2.2 i j) (abs_inner_bs_le bs _ i) (abs_nonneg _)
                  (by positivity)) (abs_inner_bs_le bs _ j) (abs_nonneg _) (by positivity)
            _ = (Fintype.card ι : ℝ) * ((2 * BG P 1) ^ 2 * ‖M q‖ ^ 2) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (2 * BG P 1) ^ 2) * ‖M q‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have ia' : Integrable fa (nuR E r) := ia
  have id' : Integrable fd (nuR E r) := id
  have ic' : Integrable fc (nuR E r) := ic
  have ie' : Integrable fe (nuR E r) := ie
  -- pointwise identities
  have I1 : fb = fun q => fa q - f0 q - fc q := by
    funext q
    simp only [fb, fa, f0, fc, ec]
    rw [← mul_sub, ← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have I2 : ffg = fun q => Lq q - fe q - fd q := by
    funext q
    simp only [ffg, Lq, fe, fd, Lf, χq, M, Z, D, bQ, Mq, Zq, Dq, inner_sub_left, real_inner_smul_left]
    ring
  -- integral identities
  have hfb : ∫ q, fb q ∂(nuR E r) = ∫ q, fa q ∂(nuR E r) - ∫ q, f0 q ∂(nuR E r) - ∫ q, fc q ∂(nuR E r) := by
    calc ∫ q, fb q ∂(nuR E r) = ∫ q, (fa q - f0 q - fc q) ∂(nuR E r) := by rw [I1]
      _ = ∫ q, (fa q - f0 q) ∂(nuR E r) - ∫ q, fc q ∂(nuR E r) := integral_sub (ia'.sub i0) ic'
      _ = _ := by rw [integral_sub ia' i0]
  have hffg : ∫ q, ffg q ∂(nuR E r) = ∫ q, Lq q ∂(nuR E r) - ∫ q, fe q ∂(nuR E r) - ∫ q, fd q ∂(nuR E r) := by
    calc ∫ q, ffg q ∂(nuR E r) = ∫ q, (Lq q - fe q - fd q) ∂(nuR E r) := by rw [I2]
      _ = ∫ q, (Lq q - fe q) ∂(nuR E r) - ∫ q, fd q ∂(nuR E r) := integral_sub (iL.sub ie') id'
      _ = _ := by rw [integral_sub iL ie']
  have hmain : ∫ q, f0 q ∂(nuR E r) = -r * ∫ q, Rq q ∂(nuR E r) - ∫ q, ffg q ∂(nuR E r) -
      ∫ q, fb q ∂(nuR E r) := by
    have h1 : ∫ q, Lq q ∂(nuR E r) = -r * ∫ q, Rq q ∂(nuR E r) := hibp
    rw [hfb, hffg, h1, he0, hc0, hda]; ring
  -- bounds
  have hW : ∀ q, ‖M q‖ * ‖Z q‖ ≤ domW P r q ∧ ‖M q‖ ^ 2 ≤ domW P r q ∧ ‖M q‖ ≤ domW P r q ∧
      ‖D q‖ ≤ domW P r q ∧ ‖M q‖ ^ 2 * ‖Z q‖ ^ 2 ≤ domW P r q ∧ ‖Z q‖ ≤ domW P r q :=
    norm_M_Z_le P r
  have hD2 : ∀ q, ‖D q‖ ^ 2 ≤ domW P r q := fun q => by
    have : domW P r q = 1 + ‖M q‖ ^ 4 + ‖Z q‖ ^ 4 + ‖D q‖ ^ 2 := rfl
    rw [this]; nlinarith [pow_nonneg (norm_nonneg (M q)) 4, pow_nonneg (norm_nonneg (Z q)) 4]
  have hM4 : ∀ q, ‖M q‖ ^ 4 ≤ domW P r q := fun q => by
    have : domW P r q = 1 + ‖M q‖ ^ 4 + ‖Z q‖ ^ 4 + ‖D q‖ ^ 2 := rfl
    rw [this]; nlinarith [pow_nonneg (norm_nonneg (D q)) 2, pow_nonneg (norm_nonneg (Z q)) 4]
  -- (a) the remainder of integration by parts
  have bR : |∫ q, Rq q ∂(nuR E r)| ≤ ((χ.C' + 2) * (BG P 1 + Bb) + (BG P 2 + Bb)) * cWd P := by
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (iW.const_mul (((χ.C' + 2) * (BG P 1 + Bb) + (BG P 2 + Bb)))) ?_).trans ?_
    · filter_upwards [ae_noise_facts P bs r] with q hq
      simp only [Rq, Rf]
      have hx : q.1.2.1 ∈ Icc (0 : ℝ) 1 := ⟨hq.1.1.1.le, hq.1.1.2.le⟩
      have hβ : |χ.χ' q.1.2.2 + bet q.1.2.1 q.1.2.2 * χ.χ q.1.2.2| ≤ χ.C' + 2 := by
        refine (abs_add_le _ _).trans (add_le_add (χ.bound' _) ?_)
        rw [abs_mul]
        exact (mul_le_mul (abs_bet_le hx hq.1.2.1.le) (χ.bound _) (abs_nonneg _) (by norm_num)).trans
          (by norm_num)
      have h1 : |⟪obsG P q.1 - bv bs g q.1.1 q.1.2.2 (Qn P q), Mn P q.1.1 r q.1.2.2 (Qn P q)⟫| ≤
          (BG P 1 + Bb) * domW P r q := by
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_sub_le _ _).trans
          (add_le_add (norm_obsG_le' P q.1) (hBb _ _ _).1)) (hW q).2.2.1 (norm_nonneg _) (by positivity))
      have h2 : |⟪fG P 2 q.1.1 q.1.2.2 q.1.2.1 - bvD bs g q.1.1 q.1.2.2 (Qn P q),
          Mn P q.1.1 r q.1.2.2 (Qn P q)⟫| ≤ (BG P 2 + Bb) * domW P r q := by
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_sub_le _ _).trans
          (add_le_add (norm_fG_le P 2 _ _ _) (hBb _ _ _).2)) (hW q).2.2.1 (norm_nonneg _) (by positivity))
      have hW1 := domW_nonneg P r q
      calc |(χ.χ' q.1.2.2 + bet q.1.2.1 q.1.2.2 * χ.χ q.1.2.2) *
              ⟪obsG P q.1 - bv bs g q.1.1 q.1.2.2 (Qn P q), Mn P q.1.1 r q.1.2.2 (Qn P q)⟫ +
            χ.χ q.1.2.2 * ⟪fG P 2 q.1.1 q.1.2.2 q.1.2.1 - bvD bs g q.1.1 q.1.2.2 (Qn P q),
              Mn P q.1.1 r q.1.2.2 (Qn P q)⟫|
          ≤ (χ.C' + 2) * ((BG P 1 + Bb) * domW P r q) + 1 * ((BG P 2 + Bb) * domW P r q) := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; exact mul_le_mul hβ h1 (abs_nonneg _) (by linarith)
            · rw [abs_mul]; exact mul_le_mul (χ.bound _) h2 (abs_nonneg _) zero_le_one
        _ = ((χ.C' + 2) * (BG P 1 + Bb) + (BG P 2 + Bb)) * domW P r q := by ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left bW (by positivity)
  -- (b) the approximation of μ
  have ie2 : ∀ i, Integrable (fun q => e i q ^ 2) (nuR E r) := fun i => by
    have hm : Measurable fun q => e i q ^ 2 :=
      (((measurable_μc P bs i).comp measurable_fst).sub ((hgm i).comp hQm)).pow_const 2
    refine Integrable.of_bound hm.aestronglyMeasurable ((BG P 1 + Kg) ^ 2) ?_
    filter_upwards [ae_noise_facts P bs r] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hq.2.1 i) (hgb _ _ _))) 2
  have bF : |∫ q, ffg q ∂(nuR E r)| ≤ (1 + BG P 1) / 2 * ∑ i, (t * ∫ q, e i q ^ 2 ∂(nuR E r) + cWd P / t) := by
    have hdom : Integrable (fun q => (1 + BG P 1) / 2 * ∑ i, (t * e i q ^ 2 + domW P r q / t)) (nuR E r) :=
      (integrable_finset_sum _ fun i _ => ((ie2 i).const_mul t).add (iW.div_const t)).const_mul _
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hdom ?_).trans ?_
    · refine Eventually.of_forall fun q => ?_
      simp only [ffg, χq]
      have hneg : ⟪bQ q - μv P bs q.1, M q⟫ = -⟪μv P bs q.1 - bQ q, M q⟫ := by
        rw [← inner_neg_left, neg_sub]
      rw [hneg]
      have a1 := abs_inner_μv_sub_bv_le P bs g q.1 q.1.1 q.1.2.2 (Qn P q) (D q)
      have a2 := abs_inner_μv_sub_bv_le P bs g q.1 q.1.1 q.1.2.2 (Qn P q) (M q)
      have a3 : |⟪Z q, obsG P q.1⟫| ≤ ‖Z q‖ * BG P 1 :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_obsG_le' P q.1) (norm_nonneg _))
      have hχ := χ.bound q.1.2.2
      calc |χ.χ q.1.2.2 * ⟪μv P bs q.1 - bQ q, D q⟫ -
            χ.χ q.1.2.2 * (-⟪μv P bs q.1 - bQ q, M q⟫ * ⟪Z q, obsG P q.1⟫)|
          ≤ |⟪μv P bs q.1 - bQ q, D q⟫| + |⟪μv P bs q.1 - bQ q, M q⟫| * |⟪Z q, obsG P q.1⟫| := by
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hχ
            · rw [abs_mul, abs_mul, abs_neg]; exact mul_le_of_le_one_left (by positivity) hχ
        _ ≤ (∑ i, |e i q| * ‖D q‖) + (∑ i, |e i q| * ‖M q‖) * (‖Z q‖ * BG P 1) :=
            add_le_add a1 (mul_le_mul a2 a3 (abs_nonneg _) (by positivity))
        _ = ∑ i, (|e i q| * ‖D q‖ + BG P 1 * (|e i q| * (‖M q‖ * ‖Z q‖))) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_; ring
        _ ≤ ∑ i, (1 + BG P 1) / 2 * (t * e i q ^ 2 + domW P r q / t) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have b1 := amgm ht |e i q| ‖D q‖
            have b2 := amgm ht |e i q| (‖M q‖ * ‖Z q‖)
            rw [sq_abs] at b1 b2
            have c1 : ‖D q‖ ^ 2 / t ≤ domW P r q / t := div_le_div_of_nonneg_right (hD2 q) ht.le
            have c2 : (‖M q‖ * ‖Z q‖) ^ 2 / t ≤ domW P r q / t := by
              rw [mul_pow]; exact div_le_div_of_nonneg_right (hW q).2.2.2.2.1 ht.le
            nlinarith
        _ = (1 + BG P 1) / 2 * ∑ i, (t * e i q ^ 2 + domW P r q / t) := by rw [Finset.mul_sum]
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [integral_finset_sum (s := Finset.univ) (f := fun i q => t * e i q ^ 2 + domW P r q / t)
        fun i _ => ((ie2 i).const_mul t).add (iW.div_const t)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_add (f := fun q => t * e i q ^ 2) (g := fun q => domW P r q / t)
        ((ie2 i).const_mul t) (iW.div_const t), integral_const_mul, integral_div]
      gcongr; exact bW
  -- (c) the approximation of C
  have iec2 : ∀ i j, Integrable (fun q => ec i j q ^ 2) (nuR E r) := fun i j => by
    have hm : Measurable fun q => ec i j q ^ 2 :=
      (((measurable_Cc P bs i j).comp measurable_fst).sub ((hBm2 i j).comp hQm)).pow_const 2
    refine Integrable.of_bound hm.aestronglyMeasurable (((2 * BG P 1) ^ 2 + KB) ^ 2) ?_
    filter_upwards [ae_noise_facts P bs r] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hq.2.2 i j) (hBB _ _ _ _))) 2
  have bB : |∫ q, fb q ∂(nuR E r)| ≤ ∑ i, ∑ j, (t * ∫ q, ec i j q ^ 2 ∂(nuR E r) + 4 * cWd P / t) / 2 := by
    have hdom : Integrable (fun q => ∑ i, ∑ j, (t * ec i j q ^ 2 + 4 * domW P r q / t) / 2) (nuR E r) :=
      integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
        (((iec2 i j).const_mul t).add ((iW.const_mul 4).div_const t)).div_const 2
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hdom ?_).trans ?_
    · refine Eventually.of_forall fun q => ?_
      simp only [fb, χq]
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (χ.bound _)).trans ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have hMi := abs_inner_bs_le bs (M q) i
      have hZM : |⟪Z q, bs j⟫ - ⟪M q, bs j⟫| ≤ ‖Z q‖ + ‖M q‖ :=
        (abs_sub _ _).trans (add_le_add (abs_inner_bs_le bs _ j) (abs_inner_bs_le bs _ j))
      have b1 := amgm ht |ec i j q| (‖M q‖ * (‖Z q‖ + ‖M q‖))
      rw [sq_abs] at b1
      have c1 : (‖M q‖ * (‖Z q‖ + ‖M q‖)) ^ 2 ≤ 4 * domW P r q := by
        have h1 := (hW q).2.2.2.2.1
        have h2 := hM4 q
        have h3 := two_mul_le_add_sq (‖M q‖ * ‖Z q‖) (‖M q‖ ^ 2)
        have e1 : (‖M q‖ * (‖Z q‖ + ‖M q‖)) ^ 2 =
            (‖M q‖ * ‖Z q‖) ^ 2 + 2 * (‖M q‖ * ‖Z q‖) * ‖M q‖ ^ 2 + (‖M q‖ ^ 2) ^ 2 := by ring
        have e2 : (‖M q‖ * ‖Z q‖) ^ 2 = ‖M q‖ ^ 2 * ‖Z q‖ ^ 2 := by ring
        have e3 : (‖M q‖ ^ 2) ^ 2 = ‖M q‖ ^ 4 := by ring
        rw [e1]; rw [e2, e3] at h3 ⊢; linarith
      have c2 : (‖M q‖ * (‖Z q‖ + ‖M q‖)) ^ 2 / t ≤ 4 * domW P r q / t :=
        div_le_div_of_nonneg_right c1 ht.le
      calc |ec i j q * ⟪M q, bs i⟫ * (⟪Z q, bs j⟫ - ⟪M q, bs j⟫)|
          ≤ |ec i j q| * (‖M q‖ * (‖Z q‖ + ‖M q‖)) := by
            rw [abs_mul, abs_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hMi hZM (abs_nonneg _) (norm_nonneg _))
              (abs_nonneg _)
        _ ≤ (t * ec i j q ^ 2 + 4 * domW P r q / t) / 2 := by linarith
    · rw [integral_finset_sum (s := Finset.univ)
        (f := fun i q => ∑ j, (t * ec i j q ^ 2 + 4 * domW P r q / t) / 2)
        fun i _ => integrable_finset_sum _ fun j _ =>
        (((iec2 i j).const_mul t).add ((iW.const_mul 4).div_const t)).div_const 2]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_finset_sum (s := Finset.univ) (f := fun j q => (t * ec i j q ^ 2 + 4 * domW P r q / t) / 2)
        fun j _ => (((iec2 i j).const_mul t).add ((iW.const_mul 4).div_const t)).div_const 2]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [integral_div, integral_add (f := fun q => t * ec i j q ^ 2) (g := fun q => 4 * domW P r q / t)
        ((iec2 i j).const_mul t) ((iW.const_mul 4).div_const t),
        integral_const_mul, integral_div, integral_const_mul]
      gcongr; exact bW
  -- conclusion
  have hgoal : ∫ q, χ.χ q.1.2.2 * ∑ i, ∑ j, Cv P bs i j q.1 * ⟪Mq P r q, bs i⟫ * ⟪Mq P r q, bs j⟫ ∂(nuR E r) =
      ∫ q, f0 q ∂(nuR E r) := rfl
  rw [hgoal, hmain]
  calc |-r * ∫ q, Rq q ∂(nuR E r) - ∫ q, ffg q ∂(nuR E r) - ∫ q, fb q ∂(nuR E r)|
      ≤ r * |∫ q, Rq q ∂(nuR E r)| + |∫ q, ffg q ∂(nuR E r)| + |∫ q, fb q ∂(nuR E r)| := by
        have := abs_sub (-r * ∫ q, Rq q ∂(nuR E r) - ∫ q, ffg q ∂(nuR E r)) (∫ q, fb q ∂(nuR E r))
        have := abs_sub (-r * ∫ q, Rq q ∂(nuR E r)) (∫ q, ffg q ∂(nuR E r))
        rw [abs_mul, abs_neg, abs_of_pos hr] at this
        linarith
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left bR hr.le
        linarith

end RiemannCurve
