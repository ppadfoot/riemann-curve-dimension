import RiemannCurve.Entropy

/-! # Continuous codings of the digit (Lemma 6.1)

`exists_coding_le` turns any measurable sub-probability vector of class probabilities into a
continuous coding `psiD` whose cost exceeds the cost of the vector only by the mixing loss, the
tail cost and an arbitrarily small error.  Applied to the posterior smoothed at a small noise
level it gives codings of cost at most `χ/4 + ε` for a real observation. -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem abs_clamp01_sub_le {g i : ℝ} (hi : i ∈ Icc (0 : ℝ) 1) : |max 0 (min 1 g) - i| ≤ |g - i| := by
  rcases le_total g 0 with h | h
  · rw [min_eq_right (by linarith), max_eq_left h, zero_sub, abs_neg, abs_of_nonneg hi.1,
      abs_of_nonpos (by linarith [hi.1])]; linarith
  rcases le_total g 1 with h1 | h1
  · rw [min_eq_right h1, max_eq_right h]
  · rw [min_eq_left h1, max_eq_right zero_le_one, abs_of_nonneg (by linarith [hi.2]),
      abs_of_nonneg (by linarith [hi.2])]; linarith

theorem exists_cont_approx_fun (μ : Measure (ℝ × E)) [IsFiniteMeasure μ] {f : ℝ × E → ℝ}
    (hf : Measurable f) {B : ℝ} (hfb : ∀ u, |f u| ≤ B) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ g : ℝ × E → ℝ, Continuous g ∧ ∫⁻ u, ENNReal.ofReal |f u - g u| ∂μ ≤ ENNReal.ofReal ε' := by
  have hL : MemLp f 1 μ := MemLp.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hfb u)
  obtain ⟨g, hg, -⟩ := MemLp.exists_boundedContinuous_eLpNorm_sub_le (μ := μ) (p := 1)
    ENNReal.one_ne_top hL (ENNReal.ofReal_pos.2 hε').ne'
  refine ⟨g, g.continuous, ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm] at hg
  simpa only [Pi.sub_apply, Real.enorm_eq_ofReal_abs] using hg

theorem log_sub_le_of_ge {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    log b - log a ≤ |b - a| / m := by
  have ha0 : 0 < a := lt_of_lt_of_le hm ha
  have hb0 : 0 < b := lt_of_lt_of_le hm hb
  rw [← log_div hb0.ne' ha0.ne']
  refine (log_le_sub_one_of_pos (div_pos hb0 ha0)).trans ?_
  rw [div_sub_one ha0.ne']
  calc (b - a) / a ≤ |b - a| / a := div_le_div_of_nonneg_right (le_abs_self _) ha0.le
    _ ≤ |b - a| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm ha

theorem neg_log_one_sub_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) : -log (1 - η) ≤ 2 * η := by
  have hp : 0 < 1 - η := by linarith
  rw [← log_inv]
  refine (log_le_sub_one_of_pos (inv_pos.2 hp)).trans ?_
  rw [inv_eq_one_div, div_sub_one hp.ne', div_le_iff₀ hp]
  nlinarith

/-- **Continuous codings from measurable class probabilities.** -/
theorem exists_coding_le (P : ℂ →L[ℝ] E) {K : ℕ} {F : ℕ → St × ℝ × E → ℝ}
    (hFm : ∀ c, Measurable (F c)) (hF0 : ∀ c p, 0 ≤ F c p)
    (hFs : ∀ p, ∑ c ∈ Finset.range (K + 1), F c p ≤ 1)
    (hFpos : ∀ᵐ ω ∂mS, 0 < F (min (aOf ω - 1) K) (obsMap P ω))
    (hFi : Integrable (fun ω => -log (F (min (aOf ω - 1) K) (obsMap P ω))) mS)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : St → ℕ → ℝ × E → ℝ, (∀ k c, Continuous (g k c)) ∧
      ∫ ω, -log (psiD K η g (aOf ω - 1) (obsMap P ω)) ∂mS ≤
        ∫ ω, -log (F (min (aOf ω - 1) K) (obsMap P ω)) ∂mS - log (1 - η) +
          ∫ ω, {ω : Om | K ≤ aOf ω - 1}.indicator (fun ω => 2 * log ((aOf ω : ℝ) + 2)) ω ∂mS + ε := by
  have hη1 : η ≤ 1 := by linarith
  have hF1 : ∀ c ∈ Finset.range (K + 1), ∀ p, F c p ≤ 1 := fun c hc p =>
    (Finset.single_le_sum (fun c _ => hF0 c p) hc).trans (hFs p)
  set Λ := ((K : ℝ) + 1) / η
  have hΛ : 0 < Λ := by positivity
  set ε' := ε / (2 * Λ * ((K : ℝ) + 1) + 1)
  have hε' : 0 < ε' := by positivity
  have hex : ∀ k c, ∃ g : ℝ × E → ℝ, Continuous g ∧
      ∫⁻ u, ENNReal.ofReal |max 0 (min 1 (F c (k, u))) - g u| ∂(lawK P k) ≤ ENNReal.ofReal ε' :=
    fun k c => exists_cont_approx_fun (lawK P k) (B := 1) (f := fun u => max 0 (min 1 (F c (k, u))))
      ((measurable_const.max (measurable_const.min (hFm c))).comp measurable_prodMk_left)
      (fun u => abs_le.2 ⟨by linarith [le_max_left 0 (min 1 (F c (k, u)))],
        max_le zero_le_one (min_le_left _ _)⟩) hε'
  choose g hgc hg using hex
  refine ⟨g, hgc, ?_⟩
  -- the discrepancy
  set D : Om → ℝ := fun ω => ∑ c ∈ Finset.range (K + 1), |hcl g c (obsMap P ω) - F c (obsMap P ω)|
  have hDm : Measurable D := Finset.measurable_sum _ fun c _ =>
    continuous_abs.measurable.comp (((measurable_hcl g hgc c).sub (hFm c)).comp (measurable_obsMap P))
  have hterm : ∀ c ∈ Finset.range (K + 1),
      ∫⁻ ω, ENNReal.ofReal |hcl g c (obsMap P ω) - F c (obsMap P ω)| ∂mS ≤ ENNReal.ofReal ε' := by
    intro c hc
    have hFm' : Measurable fun p : St × ℝ × E => ENNReal.ofReal |hcl g c p - F c p| :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((measurable_hcl g hgc c).sub (hFm c)))
    rw [lintegral_obsMap P hFm']
    have hk : ∀ k, ∫⁻ u, ENNReal.ofReal |hcl g c (k, u) - F c (k, u)| ∂(lawK P k) ≤ ENNReal.ofReal ε' := by
      intro k
      refine le_trans (lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_) (hg k c)
      have hi : F c (k, u) ∈ Icc (0 : ℝ) 1 := ⟨hF0 c _, hF1 c hc _⟩
      have e : max 0 (min 1 (F c (k, u))) = F c (k, u) := by
        rw [min_eq_right hi.2, max_eq_right hi.1]
      rw [e, abs_sub_comm (F c (k, u))]
      exact abs_clamp01_sub_le hi
    calc (Fintype.card St : ℝ≥0∞)⁻¹ * ∑ k, ∫⁻ u, ENNReal.ofReal |hcl g c (k, u) - F c (k, u)| ∂(lawK P k)
        ≤ (Fintype.card St : ℝ≥0∞)⁻¹ * ∑ _k : St, ENNReal.ofReal ε' := by gcongr with k; exact hk k
      _ = ENNReal.ofReal ε' := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  have hD0 : ∀ ω, 0 ≤ D ω := fun ω => Finset.sum_nonneg fun c _ => abs_nonneg _
  have hDi : Integrable D mS ∧ ∫ ω, D ω ∂mS ≤ ((K : ℝ) + 1) * ε' := by
    refine integrable_of_lintegral_le hDm hD0 (by positivity) ?_
    have e : ∀ ω, ENNReal.ofReal (D ω) = ∑ c ∈ Finset.range (K + 1),
        ENNReal.ofReal |hcl g c (obsMap P ω) - F c (obsMap P ω)| := fun ω =>
      ENNReal.ofReal_sum_of_nonneg fun c _ => abs_nonneg _
    simp only [e]
    have hmc : ∀ c ∈ Finset.range (K + 1), Measurable fun ω : Om =>
        ENNReal.ofReal |hcl g c (obsMap P ω) - F c (obsMap P ω)| := fun c _ =>
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        (((measurable_hcl g hgc c).sub (hFm c)).comp (measurable_obsMap P)))
    rw [lintegral_finsetSum _ hmc]
    calc ∑ c ∈ Finset.range (K + 1), ∫⁻ ω, ENNReal.ofReal |hcl g c (obsMap P ω) - F c (obsMap P ω)| ∂mS
        ≤ ∑ _c ∈ Finset.range (K + 1), ENNReal.ofReal ε' := Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (((K : ℝ) + 1) * ε') := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [ENNReal.ofReal_add (by positivity) zero_le_one]; simp
  -- the pointwise bound
  set tail : Om → ℝ := {ω : Om | K ≤ aOf ω - 1}.indicator (fun ω => 2 * log ((aOf ω : ℝ) + 2))
  have hpt : ∀ᵐ ω ∂mS, -log (psiD K η g (aOf ω - 1) (obsMap P ω)) ≤
      -log (F (min (aOf ω - 1) K) (obsMap P ω)) - log (1 - η) + 2 * Λ * D ω + tail ω := by
    filter_upwards [hFpos] with ω hω
    set n := aOf ω - 1
    set p := obsMap P ω
    set c0 := min n K
    have hc0 : c0 ∈ Finset.range (K + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _))
    set m := η / ((K : ℝ) + 1)
    have hm : 0 < m := by positivity
    have hpc := psiC_ge (K := K) hη1 g c0 p
    unfold psiD
    rw [log_mul (lt_of_lt_of_le hm hpc).ne' (vw_pos K n).ne', neg_add]
    have hv : -log (vw K n) ≤ tail ω := by
      refine (neg_log_vw_le K n).trans ?_
      simp only [tail, indicator, mem_ofPred_eq]
      split_ifs with h
      · have := log_digit_sub_le ω; linarith
      · exact le_rfl
    -- comparison with the mixed class probability
    set b := (1 - η) * F c0 p + m
    have hb : m ≤ b := by have := hF0 c0 p; nlinarith
    have hS : Ssum K g p ≤ 1 + D ω := by
      have h1 : Ssum K g p - ∑ c ∈ Finset.range (K + 1), F c p ≤ D ω := by
        unfold Ssum
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun c _ => le_abs_self _
      linarith [hFs p]
    have hcl0 := hcl_mem g c0 p
    have hdiff : |psiC K η g c0 p - b| ≤ 2 * D ω := by
      have hM : (1 : ℝ) ≤ max 1 (Ssum K g p) := le_max_left _ _
      have hM0 : (0 : ℝ) < max 1 (Ssum K g p) := lt_of_lt_of_le one_pos hM
      have hMle : max 1 (Ssum K g p) ≤ 1 + D ω := max_le (by linarith [hD0 ω]) hS
      have hd1 : |hcl g c0 p - F c0 p| ≤ D ω :=
        Finset.single_le_sum (f := fun c => |hcl g c p - F c p|) (fun c _ => abs_nonneg _) hc0
      have e : psiC K η g c0 p - b = (1 - η) * ((hcl g c0 p - F c0 p) / max 1 (Ssum K g p) -
          F c0 p * (1 - 1 / max 1 (Ssum K g p))) := by
        have hMne : max 1 (Ssum K g p) ≠ 0 := hM0.ne'
        simp only [psiC, b, m]
        field_simp
        ring
      rw [e, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - η)]
      have hF01 : F c0 p ∈ Icc (0 : ℝ) 1 := ⟨hF0 c0 p, hF1 c0 hc0 p⟩
      have t1 : |(hcl g c0 p - F c0 p) / max 1 (Ssum K g p)| ≤ D ω := by
        rw [abs_div, abs_of_pos hM0]
        exact (div_le_self (abs_nonneg _) hM).trans hd1
      have t2 : |F c0 p * (1 - 1 / max 1 (Ssum K g p))| ≤ D ω := by
        have h1 : 0 ≤ 1 - 1 / max 1 (Ssum K g p) := by
          rw [sub_nonneg, div_le_one hM0]; exact hM
        have h2 : 1 - 1 / max 1 (Ssum K g p) ≤ D ω := by
          rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hM0]
          nlinarith [hD0 ω]
        rw [abs_mul, abs_of_nonneg hF01.1, abs_of_nonneg h1]
        exact (mul_le_of_le_one_left h1 hF01.2).trans h2
      calc (1 - η) * |(hcl g c0 p - F c0 p) / max 1 (Ssum K g p) - F c0 p * (1 - 1 / max 1 (Ssum K g p))|
          ≤ 1 * (D ω + D ω) := by
            refine mul_le_mul (by linarith) ((abs_sub _ _).trans (add_le_add t1 t2)) (abs_nonneg _) zero_le_one
        _ = 2 * D ω := by ring
    have hlog1 : log b - log (psiC K η g c0 p) ≤ 2 * Λ * D ω := by
      refine (log_sub_le_of_ge hm hpc hb).trans ?_
      rw [abs_sub_comm]
      calc |psiC K η g c0 p - b| / m ≤ 2 * D ω / m := div_le_div_of_nonneg_right hdiff hm.le
        _ = 2 * Λ * D ω := by simp only [Λ, m]; field_simp
    have hlog2 : -log b ≤ -log (F c0 p) - log (1 - η) := by
      have hpos : 0 < (1 - η) * F c0 p := mul_pos (by linarith) hω
      have : log ((1 - η) * F c0 p) ≤ log b := log_le_log hpos (by linarith)
      rw [log_mul (by linarith) hω.ne'] at this
      linarith
    linarith
  -- integrate
  have hIpsi : Integrable (fun ω => -log (psiD K η g (aOf ω - 1) (obsMap P ω))) mS := by
    refine ((integrable_const (log (((K : ℝ) + 1) / η))).add (integrable_log_digit.const_mul 2)).mono'
      ((measurable_digit_index_real (G := fun n q => -log (psiD K η g n (obsMap P q.1)))
        (fun n => (Real.measurable_log.comp ((measurable_psiD K η g hgc n).comp
          ((measurable_obsMap P).comp measurable_fst))).neg)).comp
        (measurable_id.prodMk (measurable_const (a := (0 : E))))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_neg_log_psiD_le hη0 hη g _ _).trans ?_
    have := log_digit_sub_le ω
    simp only [Pi.add_apply]; linarith
  have hItail : Integrable tail mS := (integrable_log_digit.const_mul 2).indicator
    (measurableSet_le measurable_const (measurable_aOf.sub_const 1))
  have hR : Integrable (fun ω => -log (F (min (aOf ω - 1) K) (obsMap P ω)) - log (1 - η) +
      2 * Λ * D ω + tail ω) mS :=
    ((hFi.sub (integrable_const _)).add (hDi.1.const_mul _)).add hItail
  have hint := integral_mono_ae hIpsi hR hpt
  have hRint : ∫ ω, (-log (F (min (aOf ω - 1) K) (obsMap P ω)) - log (1 - η) + 2 * Λ * D ω + tail ω) ∂mS =
      ∫ ω, -log (F (min (aOf ω - 1) K) (obsMap P ω)) ∂mS - log (1 - η) + 2 * Λ * ∫ ω, D ω ∂mS +
        ∫ ω, tail ω ∂mS := by
    rw [integral_add (f := fun ω => -log (F (min (aOf ω - 1) K) (obsMap P ω)) - log (1 - η) + 2 * Λ * D ω)
        (g := tail) ((hFi.sub (integrable_const _)).add (hDi.1.const_mul _)) hItail,
      integral_add (f := fun ω => -log (F (min (aOf ω - 1) K) (obsMap P ω)) - log (1 - η))
        (g := fun ω => 2 * Λ * D ω) (hFi.sub (integrable_const _)) (hDi.1.const_mul _),
      integral_sub hFi (integrable_const _), integral_const, integral_const_mul]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  rw [hRint] at hint
  have hDb : 2 * Λ * ∫ ω, D ω ∂mS ≤ ε := by
    calc 2 * Λ * ∫ ω, D ω ∂mS ≤ 2 * Λ * (((K : ℝ) + 1) * ε') :=
          mul_le_mul_of_nonneg_left hDi.2 (by positivity)
      _ = ε * (2 * Λ * ((K : ℝ) + 1) / (2 * Λ * ((K : ℝ) + 1) + 1)) := by
          simp only [ε']; field_simp
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hε.le
      _ = ε := mul_one ε
  linarith

/-! ### The smoothed posterior -/

/-- The posterior of the digit given `Q_r`, averaged over the noise. -/
def psm (P : ℂ →L[ℝ] E) (r : ℝ) (n : ℕ) (p : St × ℝ × E) : ℝ :=
  ∫ ζ, gk r ζ * piR P r n p.1 p.2.1 (p.2.2 + ζ)

theorem piR_nonneg (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (n : ℕ) (k : St) (y : ℝ) (z : E) :
    0 ≤ piR P r n k y z :=
  div_nonneg (mix_nonneg _ hr z) (mix_nonneg _ hr z)

theorem measurable_psm (P : ℂ →L[ℝ] E) (r : ℝ) (n : ℕ) : Measurable (psm P r n) := by
  have hgk : Continuous fun ζ : E => gk r ζ := by unfold gk; fun_prop
  have h : Measurable fun q : (St × ℝ × E) × E => gk r q.2 * piR P r n q.1.1 q.1.2.1 (q.1.2.2 + q.2) := by
    have h1 := (measurable_piR P r n).comp ((measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      (measurable_fst.snd.snd.add measurable_snd))) :
        Measurable fun q : (St × ℝ × E) × E => (q.1.1, q.1.2.1, q.1.2.2 + q.2))
    exact (hgk.measurable.comp measurable_snd).mul h1
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem integrable_psm_integrand (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (n : ℕ) (p : St × ℝ × E) :
    Integrable fun ζ : E => gk r ζ * piR P r n p.1 p.2.1 (p.2.2 + ζ) := by
  refine (integrable_gk hr).mono' ?_ (Eventually.of_forall fun ζ => ?_)
  · have hgk : Continuous fun ζ : E => gk r ζ := by unfold gk; fun_prop
    exact (hgk.measurable.mul ((measurable_piR_z P r n p.1 p.2.1).comp
      (measurable_const.add measurable_id))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gk_pos hr.ne' ζ),
      abs_of_nonneg (piR_nonneg P hr _ _ _ _)]
    exact mul_le_of_le_one_right (gk_pos hr.ne' ζ).le (piR_le_one P hr _ _ _ _)

theorem psm_pos (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (n : ℕ) {p : St × ℝ × E} (hy : p.2.1 ∈ U01) :
    0 < psm P r n p := by
  unfold psm
  have hpos : ∀ ζ : E, 0 < gk r ζ * piR P r n p.1 p.2.1 (p.2.2 + ζ) := fun ζ =>
    mul_pos (gk_pos hr.ne' ζ) (piR_pos P hr n p.1 hy _)
  rw [integral_pos_iff_support_of_nonneg (fun ζ => (hpos ζ).le) (integrable_psm_integrand P hr n p)]
  have : Function.support (fun ζ : E => gk r ζ * piR P r n p.1 p.2.1 (p.2.2 + ζ)) = univ :=
    eq_univ_of_forall fun ζ => (hpos ζ).ne'
  rw [this, Measure.measure_univ_pos]; exact NeZero.ne _

theorem tsum_ofReal_piR_le (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (k : St) (y : ℝ) (z : E) :
    ∑' n, ENNReal.ofReal (piR P r n k y z) ≤ 1 := by
  have := (adm_nuS P k y).fin
  have key : ∀ ν : Measure E, IsFiniteMeasure ν →
      ENNReal.ofReal (mix ν r z) = ∫⁻ c, ENNReal.ofReal (gk r (z - c)) ∂ν := fun ν _ =>
    ofReal_integral_eq_lintegral_ofReal (integrable_gk_shift ν hr z)
      (Eventually.of_forall fun c => (gk_pos hr.ne' _).le)
  have hsum : ∑' n, ENNReal.ofReal (mix (nuS P k y (Ia n)) r z) = ENNReal.ofReal (mix (nuS P k y U01) r z) := by
    rw [key _ inferInstance, nuS_sum, lintegral_sum_measure]
    congr 1; funext n
    have : IsFiniteMeasure (nuS P k y (Ia n)) := isFiniteMeasure_of_le _ (nuS_Ia_le P _ _ _)
    exact key _ this
  by_cases hM : mix (nuS P k y U01) r z = 0
  · have : ∀ n, piR P r n k y z = 0 := fun n => by simp [piR, hM]
    simp [this]
  have hM0 : 0 < mix (nuS P k y U01) r z := lt_of_le_of_ne (mix_nonneg _ hr z) (Ne.symm hM)
  have e : ∀ n, ENNReal.ofReal (piR P r n k y z) =
      ENNReal.ofReal (mix (nuS P k y (Ia n)) r z) / ENNReal.ofReal (mix (nuS P k y U01) r z) := fun n => by
    rw [piR, ENNReal.ofReal_div_of_pos hM0]
  simp only [e, ENNReal.div_eq_inv_mul]
  rw [ENNReal.tsum_mul_left, hsum, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hM0).ne' ENNReal.ofReal_ne_top]

theorem tsum_ofReal_psm_le (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (p : St × ℝ × E) :
    ∑' n, ENNReal.ofReal (psm P r n p) ≤ 1 := by
  have hgk : Continuous fun ζ : E => gk r ζ := by unfold gk; fun_prop
  have e : ∀ n, ENNReal.ofReal (psm P r n p) =
      ∫⁻ ζ, ENNReal.ofReal (gk r ζ) * ENNReal.ofReal (piR P r n p.1 p.2.1 (p.2.2 + ζ)) := fun n => by
    rw [psm, ofReal_integral_eq_lintegral_ofReal (integrable_psm_integrand P hr n p)
      (Eventually.of_forall fun ζ => mul_nonneg (gk_pos hr.ne' ζ).le (piR_nonneg P hr _ _ _ _))]
    congr 1; funext ζ; rw [ENNReal.ofReal_mul (gk_pos hr.ne' ζ).le]
  simp only [e]
  rw [← lintegral_tsum (f := fun n ζ => ENNReal.ofReal (gk r ζ) *
      ENNReal.ofReal (piR P r n p.1 p.2.1 (p.2.2 + ζ))) fun n =>
    ((ENNReal.measurable_ofReal.comp hgk.measurable).mul
      (ENNReal.measurable_ofReal.comp ((measurable_piR_z P r n p.1 p.2.1).comp
        (measurable_const.add measurable_id)))).aemeasurable]
  calc ∫⁻ ζ, ∑' n, ENNReal.ofReal (gk r ζ) * ENNReal.ofReal (piR P r n p.1 p.2.1 (p.2.2 + ζ))
      ≤ ∫⁻ ζ, ENNReal.ofReal (gk r ζ) := lintegral_mono fun ζ => by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_of_le_one_right' (tsum_ofReal_piR_le P hr _ _ _)
    _ = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gk hr)
          (Eventually.of_forall fun ζ => (gk_pos hr.ne' ζ).le), integral_gk hr, ENNReal.ofReal_one]

theorem sum_psm_le (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (s : Finset ℕ) (p : St × ℝ × E) :
    ∑ n ∈ s, psm P r n p ≤ 1 := by
  have h0 : ∀ n, 0 ≤ psm P r n p := fun n =>
    integral_nonneg fun ζ => mul_nonneg (gk_pos hr.ne' ζ).le (piR_nonneg P hr _ _ _ _)
  have h := (ENNReal.sum_le_tsum s).trans (tsum_ofReal_psm_le P hr p)
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => h0 n] at h
  exact ENNReal.ofReal_le_one.1 h

/-- **Jensen's inequality** for the smoothed posterior. -/
theorem ofReal_neg_log_psm_le (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (n : ℕ) {p : St × ℝ × E}
    (hy : p.2.1 ∈ U01) :
    ENNReal.ofReal (-log (psm P r n p)) ≤
      ∫⁻ ζ, ENNReal.ofReal (gk r ζ * -log (piR P r n p.1 p.2.1 (p.2.2 + ζ))) := by
  set m := psm P r n p
  have hm : 0 < m := psm_pos P hr n hy
  have hgk : Continuous fun ζ : E => gk r ζ := by unfold gk; fun_prop
  have hfm : Measurable fun ζ : E => gk r ζ * -log (piR P r n p.1 p.2.1 (p.2.2 + ζ)) :=
    hgk.measurable.mul (Real.measurable_log.comp ((measurable_piR_z P r n p.1 p.2.1).comp
      (measurable_const.add measurable_id))).neg
  have hf0 : ∀ ζ, 0 ≤ gk r ζ * -log (piR P r n p.1 p.2.1 (p.2.2 + ζ)) := fun ζ =>
    mul_nonneg (gk_pos hr.ne' ζ).le (neg_nonneg.2 (log_nonpos (piR_nonneg P hr _ _ _ _) (piR_le_one P hr _ _ _ _)))
  by_cases hint : Integrable (fun ζ : E => gk r ζ * -log (piR P r n p.1 p.2.1 (p.2.2 + ζ)))
  · rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf0)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hA : Integrable fun ζ : E => gk r ζ * (-log m - (piR P r n p.1 p.2.1 (p.2.2 + ζ) - m) / m) := by
      have h1 := (integrable_gk (E := E) hr).const_mul (-log m + 1)
      have h2 := (integrable_psm_integrand P hr n p).div_const m
      refine (h1.sub h2).congr (Eventually.of_forall fun ζ => ?_)
      simp only [Pi.sub_apply]; field_simp; ring
    calc -log m = ∫ ζ, gk r ζ * (-log m - (piR P r n p.1 p.2.1 (p.2.2 + ζ) - m) / m) := by
          have e : ∀ ζ : E, gk r ζ * (-log m - (piR P r n p.1 p.2.1 (p.2.2 + ζ) - m) / m) =
              (-log m + 1) * gk r ζ - gk r ζ * piR P r n p.1 p.2.1 (p.2.2 + ζ) / m := fun ζ => by
            field_simp; ring
          simp only [e]
          rw [integral_sub ((integrable_gk hr).const_mul _) ((integrable_psm_integrand P hr n p).div_const m),
            integral_const_mul, integral_gk hr, integral_div]
          change -log m = (-log m + 1) * 1 - m / m
          rw [div_self hm.ne']; ring
      _ ≤ ∫ ζ, gk r ζ * -log (piR P r n p.1 p.2.1 (p.2.2 + ζ)) := by
          refine integral_mono hA hint fun ζ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (gk_pos hr.ne' ζ).le
          have hx := piR_pos P hr n p.1 hy (p.2.2 + ζ)
          have := log_le_sub_one_of_pos (div_pos hx hm)
          rw [log_div hx.ne' hm.ne', div_sub_one hm.ne'] at this
          linarith
  · have : ∫⁻ ζ, ENNReal.ofReal (gk r ζ * -log (piR P r n p.1 p.2.1 (p.2.2 + ζ))) = ⊤ := by
      by_contra hne
      exact hint ⟨hfm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf0)).2
        (lt_top_iff_ne_top.2 hne)⟩
    rw [this]; exact le_top

/-- The class probabilities of the smoothed posterior, with the digits from `K + 1` on grouped. -/
def Fcl (P : ℂ →L[ℝ] E) (r : ℝ) (K c : ℕ) (p : St × ℝ × E) : ℝ :=
  if c < K then psm P r c p else 1 - ∑ c' ∈ Finset.range K, psm P r c' p

theorem measurable_Fcl (P : ℂ →L[ℝ] E) (r : ℝ) (K c : ℕ) : Measurable (Fcl P r K c) := by
  unfold Fcl
  split_ifs
  · exact measurable_psm P r c
  · exact measurable_const.sub (Finset.measurable_sum _ fun c' _ => measurable_psm P r c')

theorem Fcl_nonneg (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (K c : ℕ) (p : St × ℝ × E) : 0 ≤ Fcl P r K c p := by
  unfold Fcl
  split_ifs
  · exact integral_nonneg fun ζ => mul_nonneg (gk_pos hr.ne' ζ).le (piR_nonneg P hr _ _ _ _)
  · linarith [sum_psm_le P hr (Finset.range K) p]

theorem sum_Fcl (P : ℂ →L[ℝ] E) (r : ℝ) (K : ℕ) (p : St × ℝ × E) :
    ∑ c ∈ Finset.range (K + 1), Fcl P r K c p = 1 := by
  rw [Finset.sum_range_succ]
  have e : ∑ c ∈ Finset.range K, Fcl P r K c p = ∑ c ∈ Finset.range K, psm P r c p :=
    Finset.sum_congr rfl fun c hc => by simp [Fcl, Finset.mem_range.1 hc]
  rw [e]; simp [Fcl]

theorem psm_le_Fcl (P : ℂ →L[ℝ] E) {r : ℝ} (hr : 0 < r) (K n : ℕ) (p : St × ℝ × E) :
    psm P r n p ≤ Fcl P r K (min n K) p := by
  rcases lt_or_ge n K with h | h
  · rw [min_eq_left h.le]; simp [Fcl, h]
  · rw [min_eq_right h]
    simp only [Fcl, lt_irrefl, if_false]
    have hn : n ∉ Finset.range K := by simp; omega
    have := sum_psm_le P hr (insert n (Finset.range K)) p
    rw [Finset.sum_insert hn] at this
    linarith

set_option maxHeartbeats 1000000 in
/-- **Codings for a real observation** with cost at most `χ/4 + ε`. -/
theorem exists_coding_one (ℓ : ℂ →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (η : ℝ) (g : St → ℕ → ℝ × ℝ → ℝ), 0 < η ∧ η ≤ 1 / 2 ∧ (∀ k c, Continuous (g k c)) ∧
      ∫ ω, -log (psiD K η g (aOf ω - 1) (obsMap ℓ ω)) ∂mS ≤ chi / 4 + ε := by
  -- the noise level
  obtain ⟨r, hrc, hr⟩ := (((tendsto_order.1 (ccost_tendsto_quarter ℓ hℓ)).2 (chi / 4 + ε / 4)
    (by linarith)).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr
  -- the cutoff
  obtain ⟨K, hK⟩ := (tendsto_tail_cost.eventually (gt_mem_nhds (div_pos hε four_pos))).exists
  -- the mixing weight
  set η := min (1 / 2) (ε / 8)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hηl : -log (1 - η) ≤ ε / 4 := by
    have := neg_log_one_sub_le hη0.le hη2
    have : η ≤ ε / 8 := min_le_right _ _
    linarith
  -- the class probabilities and their cost
  set F := Fcl ℓ r K
  have hlow : ∀ᵐ ω ∂mS, 0 < psm ℓ r (aOf ω - 1) (obsMap ℓ ω) ∧
      psm ℓ r (aOf ω - 1) (obsMap ℓ ω) ≤ F (min (aOf ω - 1) K) (obsMap ℓ ω) := by
    filter_upwards [ae_U01] with ω ⟨_, hy⟩
    exact ⟨psm_pos ℓ hr0 _ hy, psm_le_Fcl ℓ hr0 K _ _⟩
  have hFpos : ∀ᵐ ω ∂mS, 0 < F (min (aOf ω - 1) K) (obsMap ℓ ω) :=
    hlow.mono fun ω h => lt_of_lt_of_le h.1 h.2
  have hFm : Measurable fun ω => -log (F (min (aOf ω - 1) K) (obsMap ℓ ω)) := by
    have h0 : Measurable fun q : ℕ × (St × ℝ × ℝ) => -log (Fcl ℓ r K (min q.1 K) q.2) :=
      measurable_from_prod_countable_right fun n => by
        have := (Real.measurable_log.comp (measurable_Fcl ℓ r K (min n K))).neg
        exact this
    have h1 := h0.comp ((measurable_aOf.sub_const 1).prodMk (measurable_obsMap ℓ))
    exact h1
  have hF1 : ∀ ω, F (min (aOf ω - 1) K) (obsMap ℓ ω) ≤ 1 := fun ω =>
    (Finset.single_le_sum (f := fun c => F c (obsMap ℓ ω)) (fun c _ => Fcl_nonneg ℓ hr0 K c _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _)))).trans (sum_Fcl ℓ r K _).le
  have hF0' : ∀ ω, 0 ≤ -log (F (min (aOf ω - 1) K) (obsMap ℓ ω)) := fun ω =>
    neg_nonneg.2 (log_nonpos (Fcl_nonneg ℓ hr0 K _ _) (hF1 ω))
  have hcmp : ∫⁻ ω, ENNReal.ofReal (-log (F (min (aOf ω - 1) K) (obsMap ℓ ω))) ∂mS ≤
      ENNReal.ofReal (∫ ω, ccost ℓ r ω ∂mS) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_ccost ℓ hr0) (by
      filter_upwards [ae_U01] with ω ⟨_, hy⟩; exact ccost_nonneg ℓ hr0 hy)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_U01, hlow] with ω ⟨hx, hy⟩ ⟨h1, h2⟩
    rw [ofReal_ccost ℓ hx hy hr0]
    have hJ := ofReal_neg_log_psm_le ℓ hr0 (aOf ω - 1) (p := obsMap ℓ ω) hy
    have hJ' : ENNReal.ofReal (-log (psm ℓ r (aOf ω - 1) (obsMap ℓ ω))) ≤
        ∫⁻ ζ, ENNReal.ofReal (gk r ζ * -log (piR ℓ r (aOf ω - 1) ω.1 ω.2.2 (obsV ℓ ω + ζ))) := hJ
    exact le_trans (ENNReal.ofReal_le_ofReal (neg_le_neg (log_le_log h1 h2))) hJ'
  have hcc0 : 0 ≤ ∫ ω, ccost ℓ r ω ∂mS := integral_nonneg_of_ae (by
    filter_upwards [ae_U01] with ω ⟨_, hy⟩; exact ccost_nonneg ℓ hr0 hy)
  obtain ⟨hFi, hFc⟩ := integrable_of_lintegral_le hFm hF0' hcc0 hcmp
  obtain ⟨g, hgc, hcost⟩ := exists_coding_le ℓ (F := F) (fun c => measurable_Fcl ℓ r K c)
    (fun c p => Fcl_nonneg ℓ hr0 K c p) (fun p => (sum_Fcl ℓ r K p).le) hFpos hFi hη0 hη2
    (div_pos hε four_pos)
  refine ⟨K, η, g, hη0, hη2, hgc, ?_⟩
  have hK' : ∫ ω, {ω : Om | K ≤ aOf ω - 1}.indicator (fun ω => 2 * log ((aOf ω : ℝ) + 2)) ω ∂mS < ε / 4 := hK
  linarith

end RiemannCurve
