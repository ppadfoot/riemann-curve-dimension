import RiemannCurve.Noise10

/-! # The noise estimate, part 11: the three orthogonality identities in vector form -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem Cutoff.continuous {α : ℝ} (χ : Cutoff α) : Continuous χ.χ :=
  continuous_iff_continuousAt.2 fun y => (χ.deriv y).continuousAt

theorem Cutoff.measurable {α : ℝ} (χ : Cutoff α) : Measurable χ.χ := χ.continuous.measurable

variable {ι : Type*} [Fintype ι]

/-- The vector of conditional means `μ = Σ μ_i e_i`. -/
def μv (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) (ω : Om) : E := ∑ i, μc P bs i ω • bs i

theorem measurable_μv (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) : Measurable (μv P bs) :=
  Finset.measurable_sum _ fun i _ => (measurable_μc P bs i).smul_const _

theorem inner_sum_smul_bs (bs : OrthonormalBasis ι ℝ E) (c : ι → ℝ) (w : E) :
    ⟪∑ i, c i • bs i, w⟫ = ∑ i, c i * ⟪w, bs i⟫ := by
  rw [sum_inner]; congr 1; funext i; rw [real_inner_smul_left, real_inner_comm]

theorem obsG_expand (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) (ω : Om) :
    obsG P ω = ∑ i, Gc P bs i ω • bs i := by
  conv_lhs => rw [← bs.sum_repr' (obsG P ω)]
  congr 1; funext i; rw [Gc, real_inner_comm]

theorem G_sub_μv (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) (ω : Om) :
    obsG P ω - μv P bs ω = ∑ i, (Gc P bs i ω - μc P bs i ω) • bs i := by
  rw [obsG_expand P bs ω, μv, ← Finset.sum_sub_distrib]
  simp_rw [sub_smul]

theorem inner_obsG (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) (ω : Om) (w : E) :
    ⟪w, obsG P ω⟫ = ∑ j, Gc P bs j ω * ⟪w, bs j⟫ := by
  rw [real_inner_comm, obsG_expand P bs ω, inner_sum_smul_bs]

theorem norm_sum_smul_bs_le (bs : OrthonormalBasis ι ℝ E) (c : ι → ℝ) :
    ‖∑ i, c i • bs i‖ ≤ ∑ i, |c i| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, bs.orthonormal.1 i, mul_one, Real.norm_eq_abs]

theorem integrable_AB_sVQ (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) {A : Om → ℝ} (hA : AB mS A)
    {F : St → ℝ → E → E → ℝ} (hFm : ∀ k, Measurable fun p : ℝ × E × E => F k p.1 p.2.1 p.2.2)
    {C : ℝ} {m : ℕ} (hFb : ∀ k, ∀ y ∈ U01, ∀ v, ‖v‖ ≤ Rb P → ∀ z, |F k y v z| ≤ C * (1 + ‖z‖) ^ m) :
    Integrable (fun q => A q.1 * F q.1.1 q.1.2.2 (obsV P q.1) (Qn P q)) (nuR E r) := by
  obtain ⟨a, c, hc⟩ := hA.lift (E := E) r
  exact (integrable_sVQ P hr hFm hFb).bdd_mul (c := c) a hc

theorem norm_smul_sub_le (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) {v : E} (hv : ‖v‖ ≤ Rb P) (z : E) :
    ‖r⁻¹ • (z - v)‖ ≤ (1 + Rb P) / r * (1 + ‖z‖) := by
  have hRb := Rb_nonneg P
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), div_mul_eq_mul_div, inv_mul_eq_div]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  nlinarith [norm_nonneg z]

/-! ### First identity: `E[χ ⟪G - μ, D⟫] = 0` -/

theorem orth_GμD (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {α : ℝ} (χ : Cutoff α) :
    Integrable (fun q => χ.χ q.1.2.2 * ⟪obsG P q.1 - μv P bs q.1, Dq P r q⟫) (nuR E r) ∧
      ∫ q, χ.χ q.1.2.2 * ⟪obsG P q.1 - μv P bs q.1, Dq P r q⟫ ∂(nuR E r) = 0 := by
  have hRb := Rb_nonneg P
  have hB1 := BG_nonneg P 1
  set F : ι → St → ℝ → E → E → ℝ := fun i k y _ z => χ.χ y * ⟪Drn P k r y z, bs i⟫
  have hFm : ∀ i k, Measurable fun p : ℝ × E × E => F i k p.1 p.2.1 p.2.2 := fun i k => by
    have h1 := (measurable_Drn2 P k r).comp (measurable_fst.prodMk measurable_snd.snd :
      Measurable fun p : ℝ × E × E => (p.1, p.2.2))
    exact (χ.measurable.comp measurable_fst).mul (Measurable.inner (𝕜 := ℝ) h1 measurable_const)
  set C := (2 + 3 * BG P 1) * (1 + (1 + Rb P) ^ 2 / r ^ 2)
  have hFb : ∀ i k, ∀ y ∈ U01, ∀ v, ‖v‖ ≤ Rb P → ∀ z, |F i k y v z| ≤ C * (1 + ‖z‖) ^ 2 := by
    intro i k y hy v _ z
    simp only [F]
    rw [abs_mul]
    have h1 := abs_inner_bs_le bs (Drn P k r y z) i
    have h2 := norm_Drn_le_crude P k hr hr1 hy z
    have h3 : (‖z‖ + Rb P) ^ 2 ≤ (1 + Rb P) ^ 2 * (1 + ‖z‖) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (norm_add_le_poly _ hRb z) 2
    have h4 : 1 ≤ (1 + ‖z‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg z])
    have h5 : (2 + 3 * BG P 1) * (1 + (‖z‖ + Rb P) ^ 2 / r ^ 2) ≤ C * (1 + ‖z‖) ^ 2 := by
      simp only [C]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [add_mul, one_mul, div_mul_eq_mul_div]
      gcongr
    calc |χ.χ y| * |⟪Drn P k r y z, bs i⟫| ≤ 1 * ‖Drn P k r y z‖ :=
          mul_le_mul (χ.bound y) h1 (abs_nonneg _) zero_le_one
      _ ≤ C * (1 + ‖z‖) ^ 2 := by rw [one_mul]; exact h2.trans h5
  have hpt : (fun q : Om × E => χ.χ q.1.2.2 * ⟪obsG P q.1 - μv P bs q.1, Dq P r q⟫) =
      fun q => ∑ i, (Gc P bs i q.1 - μc P bs i q.1) * F i q.1.1 q.1.2.2 (obsV P q.1) (Qn P q) := by
    funext q
    rw [G_sub_μv, inner_sum_smul_bs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [F, Dq]; ring
  have hint : ∀ i, Integrable (fun q : Om × E =>
      (Gc P bs i q.1 - μc P bs i q.1) * F i q.1.1 q.1.2.2 (obsV P q.1) (Qn P q)) (nuR E r) := fun i =>
    integrable_AB_sVQ P hr ((AB_Gc P bs i).sub ((AB_Gc P bs i).condExp (sigV_le P))) (hFm i) (hFb i)
  rw [hpt]
  refine ⟨integrable_finset_sum _ fun i _ => hint i, ?_⟩
  rw [integral_finset_sum _ fun i _ => hint i]
  exact Finset.sum_eq_zero fun i _ => orthG P bs hr i (hFm i) (hFb i)

/-! ### Second identity: `E[χ ⟪G - μ, M⟫ ⟪Z, G⟫] = E[χ Σ C_ij M_i Z_j]` -/

theorem orth_GμMZG (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) {r : ℝ} (hr : 0 < r)
    {α : ℝ} (χ : Cutoff α) :
    Integrable (fun q => χ.χ q.1.2.2 * ∑ i, ∑ j, Cv P bs i j q.1 * ⟪Mq P r q, bs i⟫ * ⟪Zq P r q, bs j⟫)
        (nuR E r) ∧
      Integrable (fun q => χ.χ q.1.2.2 * (⟪obsG P q.1 - μv P bs q.1, Mq P r q⟫ * ⟪Zq P r q, obsG P q.1⟫))
        (nuR E r) ∧
      ∫ q, χ.χ q.1.2.2 * (⟪obsG P q.1 - μv P bs q.1, Mq P r q⟫ * ⟪Zq P r q, obsG P q.1⟫) ∂(nuR E r) =
        ∫ q, χ.χ q.1.2.2 * ∑ i, ∑ j, Cv P bs i j q.1 * ⟪Mq P r q, bs i⟫ * ⟪Zq P r q, bs j⟫ ∂(nuR E r) := by
  have hRb := Rb_nonneg P
  set F : ι → ι → St → ℝ → E → E → ℝ := fun i j k y v z =>
    χ.χ y * ⟪Mn P k r y z, bs i⟫ * ⟪r⁻¹ • (z - v), bs j⟫
  have hFm : ∀ i j k, Measurable fun p : ℝ × E × E => F i j k p.1 p.2.1 p.2.2 := fun i j k => by
    have h1 := (measurable_Mn2 P k r).comp (measurable_fst.prodMk measurable_snd.snd :
      Measurable fun p : ℝ × E × E => (p.1, p.2.2))
    have h2 : Measurable fun p : ℝ × E × E => r⁻¹ • (p.2.2 - p.2.1) :=
      (measurable_snd.snd.sub measurable_snd.fst).const_smul _
    exact ((χ.measurable.comp measurable_fst).mul (Measurable.inner (𝕜 := ℝ) h1 measurable_const)).mul
      (Measurable.inner (𝕜 := ℝ) h2 measurable_const)
  set C := ((1 + Rb P) / r) ^ 2
  have hFb : ∀ i j k, ∀ y ∈ U01, ∀ v, ‖v‖ ≤ Rb P → ∀ z, |F i j k y v z| ≤ C * (1 + ‖z‖) ^ 2 := by
    intro i j k y hy v hv z
    simp only [F]
    rw [abs_mul, abs_mul]
    have h1 : |⟪Mn P k r y z, bs i⟫| ≤ (1 + Rb P) / r * (1 + ‖z‖) := by
      refine (abs_inner_bs_le bs _ i).trans ((norm_Mn_le_crude P k hr hy z).trans ?_)
      rw [div_mul_eq_mul_div]; gcongr; exact norm_add_le_poly _ hRb z
    have h2 : |⟪r⁻¹ • (z - v), bs j⟫| ≤ (1 + Rb P) / r * (1 + ‖z‖) :=
      (abs_inner_bs_le bs _ j).trans (norm_smul_sub_le P hr hv z)
    have h0 : 0 ≤ (1 + Rb P) / r * (1 + ‖z‖) := by positivity
    calc |χ.χ y| * |⟪Mn P k r y z, bs i⟫| * |⟪r⁻¹ • (z - v), bs j⟫|
        ≤ 1 * ((1 + Rb P) / r * (1 + ‖z‖)) * ((1 + Rb P) / r * (1 + ‖z‖)) := by
          gcongr; exact χ.bound y
      _ = C * (1 + ‖z‖) ^ 2 := by simp only [C]; ring
  have ptA : (fun q : Om × E => χ.χ q.1.2.2 * ∑ i, ∑ j, Cv P bs i j q.1 * ⟪Mq P r q, bs i⟫ *
      ⟪Zq P r q, bs j⟫) = fun q => ∑ i, ∑ j, Cv P bs i j q.1 * F i j q.1.1 q.1.2.2 (obsV P q.1) (Qn P q) := by
    funext q
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F, Mq, Zq]; ring
  have ptD : (fun q : Om × E => χ.χ q.1.2.2 * (⟪obsG P q.1 - μv P bs q.1, Mq P r q⟫ *
      ⟪Zq P r q, obsG P q.1⟫)) = fun q => ∑ i, ∑ j, (Gc P bs i q.1 - μc P bs i q.1) * Gc P bs j q.1 *
        F i j q.1.1 q.1.2.2 (obsV P q.1) (Qn P q) := by
    funext q
    rw [G_sub_μv, inner_sum_smul_bs, inner_obsG P bs q.1, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F, Mq, Zq]; ring
  have hAij : ∀ i j, AB mS (fun ω => (Gc P bs i ω - μc P bs i ω) * Gc P bs j ω) := fun i j =>
    ((AB_Gc P bs i).sub ((AB_Gc P bs i).condExp (sigV_le P))).mul (AB_Gc P bs j)
  have hCij : ∀ i j, AB mS (Cv P bs i j) := fun i j =>
    (AB_Gc P bs i).ccov (sigV_le P) (AB_Gc P bs j)
  have iA : ∀ i j, Integrable (fun q : Om × E =>
      Cv P bs i j q.1 * F i j q.1.1 q.1.2.2 (obsV P q.1) (Qn P q)) (nuR E r) := fun i j =>
    integrable_AB_sVQ P hr (hCij i j) (hFm i j) (hFb i j)
  have iD : ∀ i j, Integrable (fun q : Om × E => (Gc P bs i q.1 - μc P bs i q.1) * Gc P bs j q.1 *
      F i j q.1.1 q.1.2.2 (obsV P q.1) (Qn P q)) (nuR E r) := fun i j =>
    integrable_AB_sVQ P hr (hAij i j) (hFm i j) (hFb i j)
  rw [ptA, ptD]
  refine ⟨integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => iA i j,
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => iD i j, ?_⟩
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => iD i j,
    integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => iA i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => iD i j, integral_finset_sum _ fun j _ => iA i j]
  exact Finset.sum_congr rfl fun j _ => orthGG P bs hr i j (hFm i j) (hFb i j)

/-! ### Third identity: `E[χ Σ B_ij(Q) M_i (Z_j - M_j)] = 0` -/

theorem orth_BMZM (P : ℂ →L[ℝ] E) (bs : OrthonormalBasis ι ℝ E) {r : ℝ} (hr : 0 < r)
    {α : ℝ} (χ : Cutoff α) {B : ι → ι → St → ℝ × E → ℝ} (hBm : ∀ i j k, Measurable (B i j k))
    {KB : ℝ} (hKB : 0 ≤ KB) (hBb : ∀ i j k u, |B i j k u| ≤ KB) :
    Integrable (fun q => χ.χ q.1.2.2 * ∑ i, ∑ j, B i j q.1.1 (q.1.2.2, Qn P q) * ⟪Mq P r q, bs i⟫ *
        (⟪Zq P r q, bs j⟫ - ⟪Mq P r q, bs j⟫)) (nuR E r) ∧
      ∫ q, χ.χ q.1.2.2 * ∑ i, ∑ j, B i j q.1.1 (q.1.2.2, Qn P q) * ⟪Mq P r q, bs i⟫ *
        (⟪Zq P r q, bs j⟫ - ⟪Mq P r q, bs j⟫) ∂(nuR E r) = 0 := by
  have hRb := Rb_nonneg P
  set Ψ : St → ℝ → E → E := fun k y z =>
    ∑ j, (χ.χ y * ∑ i, B i j k (y, z) * ⟪Mn P k r y z, bs i⟫) • bs j
  have hΨm : ∀ k, Measurable (Function.uncurry (Ψ k)) := fun k => by
    refine Finset.measurable_sum _ fun j _ => Measurable.smul_const ?_ _
    refine (χ.measurable.comp measurable_fst).mul (Finset.measurable_sum _ fun i _ => ?_)
    exact (hBm i j k).mul (Measurable.inner (𝕜 := ℝ) (measurable_Mn2 P k r) measurable_const)
  set CΨ := (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (KB * ((1 + Rb P) / r)))
  have hΨb : ∀ k, ∀ y ∈ U01, ∀ z, ‖Ψ k y z‖ ≤ CΨ * (1 + ‖z‖) ^ 1 := by
    intro k y hy z
    have hM : ‖Mn P k r y z‖ ≤ (1 + Rb P) / r * (1 + ‖z‖) := by
      refine (norm_Mn_le_crude P k hr hy z).trans ?_
      rw [div_mul_eq_mul_div]; gcongr; exact norm_add_le_poly _ hRb z
    have hterm : ∀ j, |χ.χ y * ∑ i, B i j k (y, z) * ⟪Mn P k r y z, bs i⟫| ≤
        (Fintype.card ι : ℝ) * (KB * ((1 + Rb P) / r * (1 + ‖z‖))) := fun j => by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (χ.bound y)).trans ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |B i j k (y, z) * ⟪Mn P k r y z, bs i⟫|
          ≤ ∑ _i : ι, KB * ((1 + Rb P) / r * (1 + ‖z‖)) := Finset.sum_le_sum fun i _ => by
            rw [abs_mul]
            exact mul_le_mul (hBb i j k _) ((abs_inner_bs_le bs _ i).trans hM) (abs_nonneg _) hKB
        _ = (Fintype.card ι : ℝ) * (KB * ((1 + Rb P) / r * (1 + ‖z‖))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (norm_sum_smul_bs_le bs _).trans ?_
    calc ∑ j, |χ.χ y * ∑ i, B i j k (y, z) * ⟪Mn P k r y z, bs i⟫|
        ≤ ∑ _j : ι, (Fintype.card ι : ℝ) * (KB * ((1 + Rb P) / r * (1 + ‖z‖))) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = CΨ * (1 + ‖z‖) ^ 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp only [CΨ]; ring
  have h0 := nuR_posterior_orth P hr hΨm hΨb
  have hpt : (fun q : Om × E => χ.χ q.1.2.2 * ∑ i, ∑ j, B i j q.1.1 (q.1.2.2, Qn P q) *
      ⟪Mq P r q, bs i⟫ * (⟪Zq P r q, bs j⟫ - ⟪Mq P r q, bs j⟫)) = fun q =>
      ⟪Ψ q.1.1 q.1.2.2 (Qn P q), r⁻¹ • (Qn P q - obsV P q.1) - Mn P q.1.1 r q.1.2.2 (Qn P q)⟫ := by
    funext q
    simp only [Ψ]
    rw [inner_sum_smul_bs]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Mq, Zq, inner_sub_left]; ring
  rw [hpt]
  refine ⟨?_, h0⟩
  set G : Om → E → ℝ := fun ω z => ⟪Ψ ω.1 ω.2.2 z, r⁻¹ • (z - obsV P ω) - Mn P ω.1 r ω.2.2 z⟫
  have hGm : Measurable (Function.uncurry G) := by
    have hΨ := measurable_stateE hΨm
    have hM := measurable_stateE (G := fun k y z => Mn P k r y z) fun k => measurable_Mn2 P k r
    have hV : Measurable fun q : Om × E => obsV P q.1 := (measurable_obsV P).comp measurable_fst
    exact Measurable.inner (𝕜 := ℝ) hΨ (((measurable_snd.sub hV).const_smul r⁻¹).sub hM)
  refine integrable_nuR_poly P hr hGm (C := CΨ * (2 * (1 + Rb P) / r)) (p := 2) fun ω _ hy z => ?_
  have h1 := hΨb ω.1 ω.2.2 hy z
  have hM : ‖Mn P ω.1 r ω.2.2 z‖ ≤ (1 + Rb P) / r * (1 + ‖z‖) := by
    refine (norm_Mn_le_crude P ω.1 hr hy z).trans ?_
    rw [div_mul_eq_mul_div]; gcongr; exact norm_add_le_poly _ hRb z
  have h2 : ‖r⁻¹ • (z - obsV P ω) - Mn P ω.1 r ω.2.2 z‖ ≤ 2 * (1 + Rb P) / r * (1 + ‖z‖) := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_smul_sub_le P hr (norm_obsV_le' P ω) z
    have e : 2 * (1 + Rb P) / r * (1 + ‖z‖) = (1 + Rb P) / r * (1 + ‖z‖) + (1 + Rb P) / r * (1 + ‖z‖) := by
      ring
    rw [e]; exact add_le_add this hM
  calc |G ω z| ≤ ‖Ψ ω.1 ω.2.2 z‖ * ‖r⁻¹ • (z - obsV P ω) - Mn P ω.1 r ω.2.2 z‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ (CΨ * (1 + ‖z‖) ^ 1) * (2 * (1 + Rb P) / r * (1 + ‖z‖)) :=
        mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = CΨ * (2 * (1 + Rb P) / r) * (1 + ‖z‖) ^ 2 := by ring

end RiemannCurve
