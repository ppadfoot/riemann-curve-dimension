import RiemannCurve.Transfer3

/-! # The transfer, part 4: good sets and small balls for the observed curve

For a coding of cost `b` the points whose Birkhoff averages from `y = 0` are close to `b` and
to `χ/2` from time `l` on form sets `A_l` exhausting `[0,1]`.  At the radii
`r_N = exp(-(3χ/4 + δ)N)` the predicted observations are uniformly close to the true ones, the
products of the coding probabilities along the words of points of `A_l` in a ball are large, and
the mass of the ball is at most `exp(-(χ - δ - b - 2ε)N)`. -/
noncomputable section
namespace RiemannCurve
open MeasureTheory Set Metric Filter Real Finset
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The observed base curve, defined on all of `ℝ`. -/
def Fobs (P : ℂ →L[ℝ] E) (g : ℝ → E) (x : ℝ) : E := P (Fy 0 k0 0 x) + g x

theorem Fc_eq_Fb (P : ℂ →L[ℝ] E) (g : ℝ → E) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : Fobs P g x = Fb P g x := by
  rw [Fobs, Fb, Fy0_eq_fS ⟨le_rfl, zero_le_one⟩ hx]

theorem continuous_Fc (P : ℂ →L[ℝ] E) {g : ℝ → E} (hg : Continuous g) : Continuous (Fobs P g) :=
  (P.continuous.comp ((continuous_Fy 0 k0).comp (continuous_const.prodMk continuous_id))).add hg

/-- Birkhoff sums along the orbit from `(k₀, x, 0)`. -/
def bsG (C : Coding E) (P : ℂ →L[ℝ] E) (N : ℕ) (x : ℝ) : ℝ := birkhoffSum Smap (Gπ C P) N (k0, (x, 0))

def bsL (N : ℕ) (x : ℝ) : ℝ := birkhoffSum Smap Lg N (k0, (x, 0))

theorem measurable_orbit0 : Measurable fun x : ℝ => ((k0, (x, 0)) : Om) :=
  measurable_const.prodMk (measurable_id.prodMk measurable_const)

theorem measurable_bsG (C : Coding E) (P : ℂ →L[ℝ] E) (N : ℕ) : Measurable (bsG C P N) :=
  (measurable_birkhoffSum measurable_Smap (measurable_Gπ C P) N).comp measurable_orbit0

theorem measurable_bsL (N : ℕ) : Measurable (bsL N) :=
  (measurable_birkhoffSum measurable_Smap measurable_Lg N).comp measurable_orbit0

/-- The good sets. -/
def good (C : Coding E) (P : ℂ →L[ℝ] E) (b τ : ℝ) (l : ℕ) : Set ℝ :=
  {x | x ∈ U01 ∧ Irrational x ∧ ∀ N : ℕ, l ≤ N →
    |bsG C P N x - N * b| ≤ N * τ ∧ |bsL N x - N * (chi / 2)| ≤ N * τ}

theorem measurableSet_good (C : Coding E) (P : ℂ →L[ℝ] E) (b τ : ℝ) (l : ℕ) :
    MeasurableSet (good C P b τ l) := by
  have hirr : MeasurableSet {x : ℝ | Irrational x} := by
    have : {x : ℝ | Irrational x} = (range ((↑) : ℚ → ℝ))ᶜ := by
      ext x; simp [Irrational]
    rw [this]; exact (countable_range _).measurableSet.compl
  have hN : ∀ N : ℕ, MeasurableSet {x : ℝ | l ≤ N →
      |bsG C P N x - N * b| ≤ N * τ ∧ |bsL N x - N * (chi / 2)| ≤ N * τ} := fun N => by
    by_cases h : l ≤ N
    · simp only [h, true_implies]
      exact (measurableSet_le (continuous_abs.measurable.comp ((measurable_bsG C P N).sub_const _))
        measurable_const).inter (measurableSet_le (continuous_abs.measurable.comp
          ((measurable_bsL N).sub_const _)) measurable_const)
    · simp only [h, false_implies, setOf_true, MeasurableSet.univ]
  have : good C P b τ l = U01 ∩ ({x | Irrational x} ∩ ⋂ N : ℕ, {x : ℝ | l ≤ N →
      |bsG C P N x - N * b| ≤ N * τ ∧ |bsL N x - N * (chi / 2)| ≤ N * τ}) := by
    ext x; simp only [good, mem_setOf_eq, mem_inter_iff, mem_iInter]
  rw [this]
  exact measurableSet_U01.inter (hirr.inter (MeasurableSet.iInter hN))

theorem ae_mem_good (C : Coding E) (P : ℂ →L[ℝ] E) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᵐ x ∂(volume.restrict U01), ∃ l, x ∈ good C P (∫ ω, Gπ C P ω ∂mS) τ l := by
  have hL := ae_avg_zero integrable_Lg measurable_Lg (fun ε hε => ⟨ε, hε, fun k x y y' hx hy hy' hyy =>
    (abs_Lg_sub_le hx hy hy').trans_lt hyy⟩) k0
  filter_upwards [ae_coding_avg C P k0, hL, ae_irr, ae_restrict_mem measurableSet_U01]
    with x h1 h2 hirr hU
  rw [integral_Lg, show Elog = chi / 2 by rw [chi_eq]; ring] at h2
  have e1 := (Metric.tendsto_atTop.1 h1) τ hτ
  have e2 := (Metric.tendsto_atTop.1 h2) τ hτ
  obtain ⟨l1, hl1⟩ := e1
  obtain ⟨l2, hl2⟩ := e2
  refine ⟨max l1 l2, hU, hirr.2, fun N hN => ?_⟩
  have hN1 := hl1 N (le_of_max_le_left hN)
  have hN2 := hl2 N (le_of_max_le_right hN)
  rw [Real.dist_eq] at hN1 hN2
  by_cases hN0 : N = 0
  · subst hN0; simp [bsG, bsL, birkhoffSum]
  have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  simp only [birkhoffAverage, smul_eq_mul] at hN1 hN2
  constructor
  · have e : bsG C P N x - N * ∫ ω, Gπ C P ω ∂mS =
        N * ((N : ℝ)⁻¹ * birkhoffSum Smap (Gπ C P) N (k0, (x, 0)) - ∫ ω, Gπ C P ω ∂mS) := by
      simp only [bsG]; field_simp
    rw [e, abs_mul, abs_of_pos hNp]
    exact mul_le_mul_of_nonneg_left hN1.le hNp.le
  · have e : bsL N x - N * (chi / 2) = N * ((N : ℝ)⁻¹ * birkhoffSum Smap Lg N (k0, (x, 0)) - chi / 2) := by
      simp only [bsL]; field_simp
    rw [e, abs_mul, abs_of_pos hNp]
    exact mul_le_mul_of_nonneg_left hN2.le hNp.le

theorem good_cover (C : Coding E) (P : ℂ →L[ℝ] E) {τ : ℝ} (hτ : 0 < τ) :
    (volume.restrict U01) (⋃ l, good C P (∫ ω, Gπ C P ω ∂mS) τ l)ᶜ = 0 := by
  have h := ae_mem_good C P hτ
  rw [ae_iff] at h
  refine measure_mono_null (fun x hx => ?_) h
  simp only [mem_compl_iff, mem_iUnion, not_exists] at hx
  simpa using hx

/-! ### Orbit bookkeeping -/

theorem orbit_fst (j : ℕ) (x : ℝ) : (Smap^[j] (k0, (x, 0))).1 = kW (wordOf j x) k0 := by
  rw [orbit_eq]

theorem orbit_snd_fst (j : ℕ) (x : ℝ) : (Smap^[j] (k0, (x, 0))).2.1 = gauss^[j] x := by
  rw [orbit_eq]

theorem orbit_snd_snd (j : ℕ) (x : ℝ) : (Smap^[j] (k0, (x, 0))).2.2 = parW (wordOf j x) 0 := by
  rw [orbit_eq]

theorem Gπ_orbit (C : Coding E) (P : ℂ →L[ℝ] E) (j : ℕ) (x : ℝ) :
    Gπ C P (Smap^[j] (k0, (x, 0))) = -log (C.pr (gdig (gauss^[j] x) - 1)
      (kW (wordOf j x) k0, parW (wordOf j x) 0, obsV P (Smap^[j] (k0, (x, 0))))) := by
  simp only [Gπ, obsMap, aOf]
  rw [orbit_fst, orbit_snd_fst, orbit_snd_snd]

/-- The node probabilities for the centre `z`. -/
def ρz (C : Coding E) (P : ℂ →L[ℝ] E) (g : ℝ → E) (z : E) (w : List ℕ) (a : ℕ) : ℝ :=
  C.pr (a - 1) (kW w k0, parW w 0, zc P g z w)

theorem ρz_nonneg (C : Coding E) (P : ℂ →L[ℝ] E) (g : ℝ → E) (z : E) (w : List ℕ) (a : ℕ) :
    0 ≤ ρz C P g z w a := (C.pos _ _).le

theorem ρz_pos (C : Coding E) (P : ℂ →L[ℝ] E) (g : ℝ → E) (z : E) (w : List ℕ) (a : ℕ) :
    0 < ρz C P g z w a := C.pos _ _

theorem ρz_sum (C : Coding E) (P : ℂ →L[ℝ] E) (g : ℝ → E) (z : E) (w : List ℕ) :
    ∑' a, ENNReal.ofReal (ρz C P g z w (a + 1)) ≤ 1 := by
  simp only [ρz, Nat.add_sub_cancel]; exact C.sum _

theorem neg_log_Pw_eq (C : Coding E) (P : ℂ →L[ℝ] E) (g : ℝ → E) (z : E) {x : ℝ} (hx : Irr x)
    (m n : ℕ) :
    -log (Pw (ρz C P g z) (wordOf m x) ((wordOf (m + n) x).drop m)) =
      ∑ i ∈ range n, -log (C.pr (gdig (gauss^[m + i] x) - 1)
        (kW (wordOf (m + i) x) k0, parW (wordOf (m + i) x) 0, zc P g z (wordOf (m + i) x))) := by
  unfold Pw
  have hlen : ((wordOf (m + n) x).drop m).length = n := by simp [length_wordOf]
  rw [hlen, Real.log_prod (fun i _ => (ρz_pos C P g z _ _).ne'), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < n := mem_range.1 hi
  have h1 : wordOf m x ++ ((wordOf (m + n) x).drop m).take i = wordOf (m + i) x := by
    rw [List.take_drop, ← wordOf_take (m + n) (m + i) x (by omega), wordOf_take (m + i) m x (by omega),
      List.take_append_drop]
  have h2 : ((wordOf (m + n) x).drop m).getD i 0 = gdig (gauss^[m + i] x) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
      getD_wordOf _ _ _ (by omega)]
  rw [h1, h2]; rfl

/-! ### Uniform control of the prediction errors -/

/-- The common tolerance. -/
theorem pred_close (C : Coding E) (P : ℂ →L[ℝ] E) {g : ℝ → E} {L : ℝ≥0} (hg : LipschitzWith L g)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ : τ ≤ δ / 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ N1 J : ℕ, 1 ≤ J ∧ ∀ N : ℕ, N1 ≤ N → ∀ x : ℝ, Irr x →
      log (mQ (wordOf N x) : ℝ) ≤ N * (chi / 2 + τ) → ∀ z : E,
        ‖Fb P g x - z‖ < exp (-((3 * chi / 4 + δ) * N)) → ∀ j : ℕ, J ≤ j → j ≤ N →
          |log (C.pr (gdig (gauss^[j] x) - 1) (kW (wordOf j x) k0, parW (wordOf j x) 0,
              zc P g z (wordOf j x))) -
            log (C.pr (gdig (gauss^[j] x) - 1) (kW (wordOf j x) k0, parW (wordOf j x) 0,
              obsV P (Smap^[j] (k0, (x, 0)))))| < ε := by
  set R := Rb P + 1 + L
  obtain ⟨δ', hδ', hmod⟩ := C.modulus R ε hε
  -- the cut-off for the Lipschitz part
  obtain ⟨J, hJ⟩ := exists_nat_gt (4 * ((L : ℝ) + 1) ^ 2 / δ' ^ 2)
  -- the cut-off for the scaling part
  have hlim : Tendsto (fun N : ℕ => exp (-(δ / 2 * N))) atTop (𝓝 0) := by
    have := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity : (0 : ℝ) < δ / 2)))
    exact this.congr fun N => by simp [Function.comp]
  obtain ⟨N1, hN1⟩ := ((tendsto_order.1 hlim).2 (min (δ' / 2) 1) (lt_min (by positivity) one_pos)).exists_forall_of_atTop
  refine ⟨N1, max J 1, le_max_right _ _, fun N hN x hx hq z hz j hj hjN => ?_⟩
  have hJj : J ≤ j := le_trans (le_max_left _ _) hj
  have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hj
  set qj : ℝ := (mQ (wordOf j x) : ℝ) with hqj_def
  set qN : ℝ := (mQ (wordOf N x) : ℝ)
  have hqj1 : 1 ≤ qj := by
    have := mQ_pos (digits_wordOf j hx)
    show (1 : ℝ) ≤ (mQ (wordOf j x) : ℝ); exact_mod_cast this
  have hqjj : (j : ℝ) ≤ qj := by
    have h := (mQ_ge_length (digits_wordOf j hx)).1
    rw [length_wordOf] at h
    show (j : ℝ) ≤ (mQ (wordOf j x) : ℝ); exact_mod_cast h
  -- `q_j ≤ q_N`
  have hqjN : qj ≤ qN := by
    have hl : log qj ≤ log qN := by
      simp only [qj, qN]
      rw [log_mQ_eq j k0 hx, log_mQ_eq N k0 hx]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjN
      rw [birkhoffSum_add]
      have h0 : 0 ≤ birkhoffSum Smap Lg d (Smap^[j] (k0, (x, 0))) := by
        refine Finset.sum_nonneg fun i _ => ?_
        rw [← Function.iterate_add_apply, orbit_eq]
        have hirr := iterate_irr (i + j) hx
        have ha : (1 : ℝ) ≤ gdig (gauss^[i + j] x) := by exact_mod_cast gdig_pos hirr
        have hy := parW_mem (digits_wordOf (i + j) hx) ⟨le_rfl, zero_le_one⟩
        exact log_nonneg (by simp only [aOf]; linarith [hy.1])
      linarith
    exact (log_le_log_iff (by linarith) (by have := mQ_pos (digits_wordOf N hx); positivity)).1 hl
  -- the scaling part
  have hsc : qj ^ (3 / 2 : ℝ) * ‖Fb P g x - z‖ < min (δ' / 2) 1 := by
    have hqN0 : 0 < qN := by linarith
    calc qj ^ (3 / 2 : ℝ) * ‖Fb P g x - z‖ ≤ qN ^ (3 / 2 : ℝ) * exp (-((3 * chi / 4 + δ) * N)) :=
          mul_le_mul (rpow_le_rpow (by linarith) hqjN (by norm_num)) hz.le (norm_nonneg _) (by positivity)
      _ ≤ exp (-(δ / 2 * N)) := by
          rw [← exp_log hqN0, ← exp_mul, ← exp_add]
          refine exp_le_exp.2 ?_
          have : (N : ℝ) * τ ≤ N * (δ / 3) := mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg _)
          nlinarith
      _ < min (δ' / 2) 1 := hN1 N hN
  -- the Lipschitz part
  have hlip : (L : ℝ) * (qj ^ (3 / 2 : ℝ) / qj ^ 2) < δ' / 2 ∧ (L : ℝ) * (qj ^ (3 / 2 : ℝ) / qj ^ 2) ≤ L := by
    have e : qj ^ (3 / 2 : ℝ) / qj ^ 2 = 1 / sqrt qj := by
      rw [sqrt_eq_rpow, ← rpow_natCast qj 2, ← rpow_sub (by linarith), one_div, ← rpow_neg (by linarith)]
      congr 1; norm_num
    rw [e]
    have hs : 1 ≤ sqrt qj := by rw [show (1 : ℝ) = sqrt 1 by simp]; exact sqrt_le_sqrt hqj1
    refine ⟨?_, mul_le_of_le_one_right L.2 ((div_le_one (by linarith)).2 hs)⟩
    have hJq : 4 * ((L : ℝ) + 1) ^ 2 / δ' ^ 2 < qj := by
      have : (J : ℝ) ≤ j := by exact_mod_cast hJj
      linarith
    rw [div_lt_iff₀ (by positivity)] at hJq
    have hsq : 2 * ((L : ℝ) + 1) < δ' * sqrt qj := by
      have h1 : (2 * ((L : ℝ) + 1)) ^ 2 < (δ' * sqrt qj) ^ 2 := by
        rw [mul_pow, mul_pow, sq_sqrt (by linarith)]; nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
    rw [mul_one_div, div_lt_iff₀ (by linarith)]
    nlinarith [L.2]
  have herr := norm_zc_sub_le P hg z hx j
  rw [← hqj_def] at herr
  have hclose : ‖zc P g z (wordOf j x) - obsV P (Smap^[j] (k0, (x, 0)))‖ < δ' := by
    have := min_le_left (δ' / 2) 1
    linarith
  have hV : ‖obsV P (Smap^[j] (k0, (x, 0)))‖ ≤ Rb P := norm_obsV_le' P _
  have hZ : ‖zc P g z (wordOf j x)‖ ≤ R := by
    have h1 : ‖zc P g z (wordOf j x) - obsV P (Smap^[j] (k0, (x, 0)))‖ ≤ 1 + L := by
      have := min_le_right (δ' / 2) 1
      linarith [hlip.2]
    have := norm_le_norm_add_norm_sub' (zc P g z (wordOf j x)) (obsV P (Smap^[j] (k0, (x, 0))))
    simp only [R]; linarith
  exact hmod _ _ _ _ _ (parW_mem (digits_wordOf j hx) ⟨le_rfl, zero_le_one⟩) hZ
    (hV.trans (by simp only [R]; linarith [NNReal.coe_nonneg L])) hclose

/-! ### The mass bound and small balls for the image -/

theorem log_mQ_bounds (C : Coding E) (P : ℂ →L[ℝ] E) {b τ : ℝ} {l N : ℕ} {x : ℝ}
    (hx : x ∈ good C P b τ l) (hN : l ≤ N) :
    |log (mQ (wordOf N x) : ℝ) - N * (chi / 2)| ≤ N * τ := by
  have hirr : Irr x := ⟨hx.1, hx.2.1⟩
  rw [log_mQ_eq N k0 hirr]
  exact (hx.2.2 N hN).2

theorem mass_image (C : Coding E) (P : ℂ →L[ℝ] E) {g : ℝ → E} {L : ℝ≥0} (hg : LipschitzWith L g)
    {δ τ ε : ℝ} (hδ : 0 < δ) (hτ : τ ≤ δ / 3) (hτε : τ ≤ ε / 2) (hτ0 : 0 ≤ τ) (hε : 0 < ε) :
    ∃ N2 : ℕ, ∀ N : ℕ, N2 ≤ N → ∀ l : ℕ, l ≤ N → ∀ z : E,
      volume (good C P (∫ ω, Gπ C P ω ∂mS) τ l ∩ {x | ‖Fobs P g x - z‖ < exp (-((3 * chi / 4 + δ) * N))}) ≤
        ENNReal.ofReal (exp (-((chi - δ - (∫ ω, Gπ C P ω ∂mS) - 2 * ε) * N))) := by
  set b := ∫ ω, Gπ C P ω ∂mS
  obtain ⟨N1, J, hJ1, hpred⟩ := pred_close C P hg hδ hτ (half_pos hε)
  obtain ⟨Co, hCo⟩ := C.osc
  have hCo0 : 0 ≤ Co := (abs_nonneg _).trans (hCo 0 (k0, 0, 0) (k0, 0, 0))
  obtain ⟨N3, hN3⟩ := exists_nat_gt (2 * (J * Co) / ε)
  refine ⟨max N1 N3, fun N hN l hl z => ?_⟩
  have hN1 : N1 ≤ N := le_of_max_le_left hN
  have hN3' : (N3 : ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
  have hT : 0 < exp ((chi - δ) * N) := exp_pos _
  have key := mass_from_prefix (ρz_nonneg C P g z) (ρz_sum C P g z) [] 0 N hT
    (M := N * (b + 2 * ε)) (good C P b τ l ∩ {x | ‖Fobs P g x - z‖ < exp (-((3 * chi / 4 + δ) * N))}) (by
      rintro x ⟨hxg, hxz⟩
      have hirr : Irr x := ⟨hxg.1, hxg.2.1⟩
      have hlq := log_mQ_bounds C P hxg hl
      refine ⟨hirr, rfl, ?_, ?_⟩
      · -- the length of the cylinder
        have hq0 : (0 : ℝ) < mQ (wordOf (0 + N) x) := by
          have := mQ_pos (digits_wordOf (0 + N) hirr); positivity
        rw [zero_add] at hq0 ⊢
        rw [← exp_log hq0, ← exp_nat_mul]
        refine exp_le_exp.2 ?_
        rw [abs_le] at hlq
        have : (N : ℝ) * τ ≤ N * (δ / 3) := mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg _)
        push_cast; nlinarith
      · -- the product of the coding probabilities
        have hxz' : ‖Fb P g x - z‖ < exp (-((3 * chi / 4 + δ) * N)) := by
          rwa [← Fc_eq_Fb P g ⟨hxg.1.1.le, hxg.1.2.le⟩]
        have hP := neg_log_Pw_eq C P g z hirr 0 N
        simp only [zero_add] at hP
        have hpos : 0 < Pw (ρz C P g z) [] ((wordOf N x).drop 0) :=
          prod_pos fun i _ => C.pos _ _
        simp only [wordOf, zero_add] at hpos ⊢
        rw [show (wordOf 0 x) = [] from rfl] at hP
        rw [← exp_log hpos]
        refine exp_le_exp.2 ?_
        have hsum : ∑ i ∈ range N, -log (C.pr (gdig (gauss^[i] x) - 1)
            (kW (wordOf i x) k0, parW (wordOf i x) 0, zc P g z (wordOf i x))) ≤
            bsG C P N x + (J * Co + N * (ε / 2)) := by
          have e : bsG C P N x = ∑ i ∈ range N, Gπ C P (Smap^[i] (k0, (x, 0))) := rfl
          rw [e]
          have hsplit : ∀ i ∈ range N, -log (C.pr (gdig (gauss^[i] x) - 1)
              (kW (wordOf i x) k0, parW (wordOf i x) 0, zc P g z (wordOf i x))) ≤
              Gπ C P (Smap^[i] (k0, (x, 0))) + (if i < J then Co else ε / 2) := by
            intro i hi
            rw [Gπ_orbit]
            split_ifs with hiJ
            · have := hCo (gdig (gauss^[i] x) - 1)
                (kW (wordOf i x) k0, parW (wordOf i x) 0, obsV P (Smap^[i] (k0, (x, 0))))
                (kW (wordOf i x) k0, parW (wordOf i x) 0, zc P g z (wordOf i x))
              rw [abs_le] at this; linarith
            · have := hpred N hN1 x hirr (by rw [abs_le] at hlq; linarith) z hxz' i (not_lt.1 hiJ)
                (mem_range.1 hi).le
              rw [abs_lt] at this; linarith
          refine (Finset.sum_le_sum hsplit).trans ?_
          rw [Finset.sum_add_distrib]
          gcongr
          calc ∑ i ∈ range N, (if i < J then Co else ε / 2)
              ≤ ∑ i ∈ range N, ((if i < J then Co else 0) + ε / 2) := Finset.sum_le_sum fun i _ => by
                split_ifs <;> linarith
            _ = ∑ i ∈ range N, (if i < J then Co else 0) + N * (ε / 2) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
            _ ≤ J * Co + N * (ε / 2) := by
                gcongr
                calc ∑ i ∈ range N, (if i < J then Co else 0) ≤ ∑ i ∈ range J, Co := by
                      rw [← Finset.sum_filter]
                      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
                        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; exact hi.2) fun _ _ _ => hCo0)
                  _ = J * Co := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
        have hG := (hxg.2.2 N hl).1
        rw [abs_le] at hG
        have hJC : (J : ℝ) * Co ≤ N * (ε / 2) := by
          rw [div_lt_iff₀ hε] at hN3
          nlinarith
        have : (N : ℝ) * τ ≤ N * (ε / 2) := mul_le_mul_of_nonneg_left hτε (Nat.cast_nonneg _)
        rw [← hP] at hsum
        linarith)
  refine key.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [← exp_sub]; congr 1; ring

/-- **Small balls for the image of a good set.** -/
theorem smallBalls_good (C : Coding E) (P : ℂ →L[ℝ] E) {g : ℝ → E} {L : ℝ≥0} (hg : LipschitzWith L g)
    {δ τ ε : ℝ} (hδ : 0 < δ) (hτ : τ ≤ δ / 3) (hτε : τ ≤ ε / 2) (hτ0 : 0 ≤ τ) (hε : 0 < ε)
    (hα : 0 ≤ chi - δ - (∫ ω, Gπ C P ω ∂mS) - 2 * ε) (l : ℕ) :
    SmallBalls (((volume.restrict U01).restrict (good C P (∫ ω, Gπ C P ω ∂mS) τ l)).map (Fobs P g))
      ((chi - δ - (∫ ω, Gπ C P ω ∂mS) - 2 * ε) / (3 * chi / 4 + δ)) := by
  have hχ := chi_pos
  obtain ⟨N2, hN2⟩ := mass_image C P hg hδ hτ hτε hτ0 hε
  have hFm : Measurable (Fobs P g) := (continuous_Fc P hg.continuous).measurable
  have : IsFiniteMeasure (volume.restrict U01) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, U01, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have hfin : ∀ (z : E) (r : ℝ), (((volume.restrict U01).restrict
      (good C P (∫ ω, Gπ C P ω ∂mS) τ l)).map (Fobs P g)) (ball z r) ≠ ⊤ := fun z r => measure_ne_top _ _
  have hrad : ∀ N : ℕ, max N2 l ≤ N → ∀ z : E, ((((volume.restrict U01).restrict
      (good C P (∫ ω, Gπ C P ω ∂mS) τ l)).map (Fobs P g)) (ball z (exp (-((3 * chi / 4 + δ) * N))))).toReal ≤
        1 * exp (-((chi - δ - (∫ ω, Gπ C P ω ∂mS) - 2 * ε) * N)) := by
    intro N hN z
    rw [one_mul, Measure.map_apply hFm measurableSet_ball, Measure.restrict_apply (hFm measurableSet_ball),
      Measure.restrict_apply ((hFm measurableSet_ball).inter (measurableSet_good _ _ _ _ _))]
    refine ENNReal.toReal_le_of_le_ofReal (exp_pos _).le ?_
    refine (measure_mono ?_).trans (hN2 N (le_of_max_le_left hN) l (le_of_max_le_right hN) z)
    intro x hx
    exact ⟨hx.1.2, by simpa [dist_eq_norm] using hx.1.1⟩
  obtain ⟨Cc, r0, hr0, hunif⟩ := uniform_of_radii (ν := ((volume.restrict U01).restrict
      (good C P (∫ ω, Gπ C P ω ∂mS) τ l)).map (Fobs P g)) (by positivity : 0 < 3 * chi / 4 + δ) hα
    zero_le_one hrad hfin
  exact smallBalls_of_uniform hr0 hunif

/-- **Small balls for the observed curve**, at the exponent given by the coding cost. -/
theorem smallBalls_Fc (C : Coding E) (P : ℂ →L[ℝ] E) {g : ℝ → E} {L : ℝ≥0} (hg : LipschitzWith L g)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hα : 0 ≤ chi - δ - (∫ ω, Gπ C P ω ∂mS) - 2 * ε) :
    SmallBalls ((volume.restrict U01).map (Fobs P g))
      ((chi - δ - (∫ ω, Gπ C P ω ∂mS) - 2 * ε) / (3 * chi / 4 + δ)) := by
  set τ := min (δ / 3) (ε / 2)
  have hτ0 : 0 < τ := lt_min (by positivity) (by positivity)
  have : IsFiniteMeasure (volume.restrict U01) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, U01, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  exact smallBalls_of_exhaust (continuous_Fc P hg.continuous).measurable
    (fun l => measurableSet_good C P _ τ l) (good_cover C P hτ0)
    (fun l => smallBalls_good C P hg hδ (min_le_left _ _) (min_le_right _ _) hτ0.le hε hα l)

end RiemannCurve
