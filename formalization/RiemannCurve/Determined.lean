import RiemannCurve.Gibbs
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Vanishing coding cost when the digit is determined by the observation

If the digit `a` is almost surely a Borel function of `(s, V)`, then the coding cost at noise
level `r` tends to zero as `r → 0`.  The proof compares the posterior with explicit continuous
sub-probability vectors by the Gibbs inequality. -/
noncomputable section
namespace RiemannCurve
open Real MeasureTheory Module Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Gaussian averages of a bounded continuous function converge as the noise vanishes. -/
theorem tendsto_gauss_avg {φ : E → ℝ} (hφ : Continuous φ) {B : ℝ} (hb : ∀ z, |φ z| ≤ B) (v : E) :
    Tendsto (fun r => ∫ ζ, gk r ζ * φ (v + ζ)) (𝓝[>] 0) (𝓝 (φ v)) := by
  have e : ∀ r : ℝ, 0 < r → ∫ ζ, gk r ζ * φ (v + ζ) = ∫ ζ, gk 1 ζ * φ (v + r • ζ) := by
    intro r hr
    have h := integral_gk_smul_arg (E := E) one_pos (inv_pos.2 hr) (fun u => φ (v + u))
    simp only [inv_inv, one_div] at h
    exact h.symm
  have hgk : Continuous fun ζ : E => gk 1 ζ := by unfold gk; fun_prop
  have hlim : Tendsto (fun r : ℝ => ∫ ζ : E, gk 1 ζ * φ (v + r • ζ)) (𝓝[>] 0) (𝓝 (∫ ζ : E, gk 1 ζ * φ v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ζ => gk 1 ζ * B)
      (Eventually.of_forall fun r => (hgk.mul (hφ.comp (continuous_const.add
        (continuous_const.smul continuous_id)))).aestronglyMeasurable)
      (Eventually.of_forall fun r => Eventually.of_forall fun ζ => ?_)
      ((integrable_gk one_pos).mul_const B) (Eventually.of_forall fun ζ => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gk_pos one_ne_zero ζ)]
      exact mul_le_mul_of_nonneg_left (hb _) (gk_pos one_ne_zero ζ).le
    · have hc : Continuous fun r : ℝ => gk 1 ζ * φ (v + r • ζ) :=
        continuous_const.mul (hφ.comp (continuous_const.add (continuous_id.smul continuous_const)))
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
  rw [integral_mul_const, integral_gk one_pos, one_mul] at hlim
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun r hr => (e r hr).symm)

/-! ### Weights for the digits beyond a cutoff -/

/-- Digits `n + 1` with `n ≥ K` share the tail class, split with weights `1/((n+1)(n+2))`. -/
def vw (K n : ℕ) : ℝ := if n < K then 1 else 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))

theorem vw_pos (K n : ℕ) : 0 < vw K n := by unfold vw; split_ifs <;> positivity

theorem vw_le_one (K n : ℕ) : vw K n ≤ 1 := by
  unfold vw; split_ifs
  · exact le_rfl
  · rw [div_le_one (by positivity)]; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem sum_tail_weights (K N : ℕ) :
    ∑ n ∈ Finset.Ico K N, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 1 := by
  have key : ∀ N, K ≤ N → ∑ n ∈ Finset.Ico K N, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
      1 / ((K : ℝ) + 1) - 1 / ((N : ℝ) + 1) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hKN ih =>
      rw [Finset.sum_Ico_succ_top hKN, ih]
      push_cast
      field_simp
      ring
  by_cases h : K ≤ N
  · rw [key N h]
    have h1 : 1 / ((K : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
    have h2 : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
    linarith
  · rw [Finset.Ico_eq_empty (by omega)]; simp

/-- The digit vector built from class probabilities `q 0, …, q K`. -/
theorem tsum_digit_le (K : ℕ) (q : ℕ → ℝ) (hq0 : ∀ c, 0 ≤ q c)
    (hqs : ∑ c ∈ Finset.range (K + 1), q c ≤ 1) :
    ∑' n, ENNReal.ofReal (q (min n K) * vw K n) ≤ 1 := by
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg (hq0 _) (vw_pos K n).le,
    ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsplit : ∀ n ∈ Finset.range N, q (min n K) * vw K n ≤
      (if n < K then q n else q K * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) := by
    intro n _
    unfold vw
    split_ifs with h
    · rw [min_eq_left h.le, mul_one]
    · rw [min_eq_right (not_lt.1 h)]
  refine (Finset.sum_le_sum hsplit).trans ?_
  rw [Finset.sum_ite]
  have hA : ∑ n ∈ (Finset.range N).filter (fun n => n < K), q n ≤ ∑ c ∈ Finset.range K, q c :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; exact hn.2)
      (fun c _ _ => hq0 c)
  have hB : ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < K),
      q K * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) ≤ q K := by
    rw [← Finset.mul_sum]
    have hsub : (Finset.range N).filter (fun n => ¬ n < K) = Finset.Ico K N := by
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsub]
    exact mul_le_of_le_one_right (hq0 K) (sum_tail_weights K N)
  have hC : ∑ c ∈ Finset.range K, q c + q K ≤ 1 := by
    rw [← Finset.sum_range_succ]; exact hqs
  linarith

theorem neg_log_vw_le (K n : ℕ) :
    -log (vw K n) ≤ (if K ≤ n then 2 * log ((n : ℝ) + 2) else 0) := by
  unfold vw
  split_ifs with h1 h2
  · omega
  · simp
  · rw [one_div, log_inv, neg_neg, log_mul (by positivity) (by positivity)]
    have : log ((n : ℝ) + 1) ≤ log ((n : ℝ) + 2) := log_le_log (by positivity) (by linarith)
    linarith
  · omega

/-! ### Continuous class probabilities -/

/-- Clamped approximants of the class indicators. -/
def hcl (g : St → ℕ → ℝ × E → ℝ) (c : ℕ) (p : St × ℝ × E) : ℝ := max 0 (min 1 (g p.1 c (p.2.1, p.2.2)))

/-- Their total mass. -/
def Ssum (K : ℕ) (g : St → ℕ → ℝ × E → ℝ) (p : St × ℝ × E) : ℝ :=
  ∑ c ∈ Finset.range (K + 1), hcl g c p

/-- Class probabilities: normalized approximants mixed with the uniform law. -/
def psiC (K : ℕ) (η : ℝ) (g : St → ℕ → ℝ × E → ℝ) (c : ℕ) (p : St × ℝ × E) : ℝ :=
  (1 - η) * hcl g c p / max 1 (Ssum K g p) + η / ((K : ℝ) + 1)

/-- Digit probabilities: the tail class is split with the weights `vw`. -/
def psiD (K : ℕ) (η : ℝ) (g : St → ℕ → ℝ × E → ℝ) (n : ℕ) (p : St × ℝ × E) : ℝ :=
  psiC K η g (min n K) p * vw K n

theorem hcl_mem (g : St → ℕ → ℝ × E → ℝ) (c : ℕ) (p : St × ℝ × E) : hcl g c p ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem Ssum_nonneg (K : ℕ) (g : St → ℕ → ℝ × E → ℝ) (p : St × ℝ × E) : 0 ≤ Ssum K g p :=
  Finset.sum_nonneg fun c _ => (hcl_mem g c p).1

theorem psiC_ge {K : ℕ} {η : ℝ} (hη : η ≤ 1) (g : St → ℕ → ℝ × E → ℝ) (c : ℕ) (p : St × ℝ × E) :
    η / ((K : ℝ) + 1) ≤ psiC K η g c p := by
  unfold psiC
  have := (hcl_mem g c p).1
  have h1 : (0 : ℝ) < max 1 (Ssum K g p) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have : 0 ≤ (1 - η) * hcl g c p / max 1 (Ssum K g p) :=
    div_nonneg (mul_nonneg (by linarith) (hcl_mem g c p).1) h1.le
  linarith

theorem sum_psiC_le {K : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1) (g : St → ℕ → ℝ × E → ℝ)
    (p : St × ℝ × E) : ∑ c ∈ Finset.range (K + 1), psiC K η g c p ≤ 1 := by
  unfold psiC
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_div, ← Finset.mul_sum]
  have h1 : (0 : ℝ) < max 1 (Ssum K g p) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h2 : (1 - η) * Ssum K g p / max 1 (Ssum K g p) ≤ 1 - η := by
    rw [div_le_iff₀ h1]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  have h3 : ((K + 1 : ℕ) : ℝ) * (η / ((K : ℝ) + 1)) = η := by push_cast; field_simp
  unfold Ssum at h2 ⊢
  linarith

theorem psiD_pos {K : ℕ} {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1) (g : St → ℕ → ℝ × E → ℝ) (n : ℕ)
    (p : St × ℝ × E) : 0 < psiD K η g n p :=
  mul_pos (lt_of_lt_of_le (by positivity) (psiC_ge hη g _ p)) (vw_pos K n)

theorem tsum_psiD_le {K : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1) (g : St → ℕ → ℝ × E → ℝ)
    (p : St × ℝ × E) : ∑' n, ENNReal.ofReal (psiD K η g n p) ≤ 1 :=
  tsum_digit_le K (fun c => psiC K η g c p)
    (fun c => le_trans (by positivity) (psiC_ge hη g c p)) (sum_psiC_le hη0 hη g p)

theorem psiD_le_one {K : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1) (g : St → ℕ → ℝ × E → ℝ) (n : ℕ)
    (p : St × ℝ × E) : psiD K η g n p ≤ 1 := by
  have h := (ENNReal.le_tsum n).trans (tsum_psiD_le (K := K) hη0 hη g p)
  exact ENNReal.ofReal_le_one.1 h

theorem measurable_hcl (g : St → ℕ → ℝ × E → ℝ) (hg : ∀ k c, Continuous (g k c)) (c : ℕ) :
    Measurable (hcl g c) := by
  refine measurable_from_prod_countable_right fun k => ?_
  exact (continuous_const.max (continuous_const.min ((hg k c).comp continuous_id))).measurable

theorem measurable_psiD (K : ℕ) (η : ℝ) (g : St → ℕ → ℝ × E → ℝ) (hg : ∀ k c, Continuous (g k c))
    (n : ℕ) : Measurable (psiD K η g n) := by
  unfold psiD psiC Ssum
  refine (((measurable_const.mul (measurable_hcl g hg _)).div (measurable_const.max
    (Finset.measurable_sum _ fun c _ => measurable_hcl g hg c))).add measurable_const).mul measurable_const

theorem continuous_psiD (K : ℕ) (η : ℝ) (g : St → ℕ → ℝ × E → ℝ) (hg : ∀ k c, Continuous (g k c))
    (n : ℕ) (k : St) (y : ℝ) : Continuous fun z : E => psiD K η g n (k, y, z) := by
  have hh : ∀ c, Continuous fun z : E => hcl g c (k, y, z) := fun c =>
    continuous_const.max (continuous_const.min ((hg k c).comp (continuous_const.prodMk continuous_id)))
  unfold psiD psiC Ssum
  refine (((continuous_const.mul (hh _)).div (continuous_const.max
    (continuous_finset_sum _ fun c _ => hh c)) fun z => ?_).add continuous_const).mul continuous_const
  exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

/-- The pointwise cost bound for the constructed digit probabilities. -/
theorem neg_log_psiD_le {K : ℕ} {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) (g : St → ℕ → ℝ × E → ℝ)
    (n : ℕ) (p : St × ℝ × E) :
    -log (psiD K η g n p) ≤ log (((K : ℝ) + 1) / η) + (if K ≤ n then 2 * log ((n : ℝ) + 2) else 0) := by
  have hη1 : η ≤ 1 := by linarith
  have hc := psiC_ge (K := K) hη1 g (min n K) p
  have hcp : 0 < η / ((K : ℝ) + 1) := by positivity
  unfold psiD
  rw [log_mul (lt_of_lt_of_le hcp hc).ne' (vw_pos K n).ne', neg_add]
  have h1 : -log (psiC K η g (min n K) p) ≤ log (((K : ℝ) + 1) / η) := by
    rw [neg_le, ← log_inv, inv_div]
    exact log_le_log hcp hc
  have h2 := neg_log_vw_le K n
  linarith

theorem abs_neg_log_psiD_le {K : ℕ} {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (g : St → ℕ → ℝ × E → ℝ) (n : ℕ) (p : St × ℝ × E) :
    |-log (psiD K η g n p)| ≤ log (((K : ℝ) + 1) / η) + 2 * log ((n : ℝ) + 2) := by
  have hη1 : η ≤ 1 := by linarith
  have h0 : 0 ≤ -log (psiD K η g n p) :=
    neg_nonneg.2 (log_nonpos (psiD_pos hη0 hη1 g n p).le (psiD_le_one hη0.le hη1 g n p))
  rw [abs_of_nonneg h0]
  refine (neg_log_psiD_le hη0 hη g n p).trans ?_
  have : 0 ≤ 2 * log ((n : ℝ) + 2) := by
    have : (1 : ℝ) ≤ n + 2 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have := log_nonneg this; linarith
  split_ifs <;> linarith

/-- On points where the approximants are close to the class indicators, the cost is small. -/
theorem neg_log_psiC_good {K : ℕ} {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (g : St → ℕ → ℝ × E → ℝ) {c0 : ℕ} (hc0 : c0 ∈ Finset.range (K + 1)) (p : St × ℝ × E)
    (hD : ∑ c ∈ Finset.range (K + 1), |hcl g c p - (if c = c0 then 1 else 0)| ≤ η) :
    -log (psiC K η g c0 p) ≤ log ((1 + η) / (1 - η) ^ 2) := by
  have hη1 : η < 1 := by linarith
  have hh : 1 - η ≤ hcl g c0 p := by
    have := Finset.single_le_sum (f := fun c => |hcl g c p - (if c = c0 then 1 else 0)|)
      (fun c _ => abs_nonneg _) hc0
    simp only [if_pos rfl] at this
    have h2 := (abs_sub_comm (hcl g c0 p) 1).symm ▸ (this.trans hD)
    linarith [le_abs_self (1 - hcl g c0 p)]
  have hS : Ssum K g p ≤ 1 + η := by
    unfold Ssum
    have : ∀ c ∈ Finset.range (K + 1), hcl g c p ≤ (if c = c0 then 1 else 0) +
        |hcl g c p - (if c = c0 then 1 else 0)| := fun c _ => by
      linarith [le_abs_self (hcl g c p - (if c = c0 then 1 else 0))]
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (K + 1)) c0 (fun _ => (1 : ℝ)),
      if_pos hc0]
    linarith
  have hmax : max 1 (Ssum K g p) ≤ 1 + η := max_le (by linarith) hS
  have hpos : 0 < (1 - η) ^ 2 / (1 + η) := by
    have : 0 < 1 - η := by linarith
    positivity
  have hlow : (1 - η) ^ 2 / (1 + η) ≤ psiC K η g c0 p := by
    unfold psiC
    have hm : (0 : ℝ) < max 1 (Ssum K g p) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h1 : (1 - η) ^ 2 / (1 + η) ≤ (1 - η) * hcl g c0 p / max 1 (Ssum K g p) := by
      rw [div_le_div_iff₀ (by linarith) hm, sq]
      have : 0 ≤ 1 - η := by linarith
      calc (1 - η) * (1 - η) * max 1 (Ssum K g p) ≤ (1 - η) * hcl g c0 p * (1 + η) := by
            have := mul_le_mul hh hmax hm.le (hcl_mem g c0 p).1
            nlinarith
        _ = (1 - η) * hcl g c0 p * (1 + η) := rfl
    have : 0 ≤ η / ((K : ℝ) + 1) := by positivity
    linarith
  rw [neg_le, ← log_inv, inv_div]
  exact log_le_log hpos hlow

/-! ### Passing to zero noise -/

theorem measurable_digit_index_real {G : ℕ → Om × E → ℝ} (hG : ∀ n, Measurable (G n)) :
    Measurable fun q : Om × E => G (aOf q.1 - 1) q := by
  have h : Measurable fun p : ℕ × (Om × E) => G p.1 p.2 :=
    measurable_from_prod_countable_right fun n => hG n
  exact h.comp (((measurable_aOf.comp measurable_fst).sub_const 1).prodMk measurable_id)

theorem log_digit_sub_le (ω : Om) : log (((aOf ω - 1 : ℕ) : ℝ) + 2) ≤ log ((aOf ω : ℝ) + 2) :=
  log_le_log (by positivity) (by have : ((aOf ω - 1 : ℕ) : ℝ) ≤ aOf ω := Nat.cast_le.2 (Nat.sub_le _ _)
                                 linarith)

/-- If a family of digit probabilities is continuous in the observation and has logarithmic
bounds, the coding cost at small noise is at most its cost at zero noise. -/
theorem ccost_eventually_le (P : ℂ →L[ℝ] E) (ψ : ℕ → St × ℝ × E → ℝ) (hψm : ∀ n, Measurable (ψ n))
    (hψ0 : ∀ n p, 0 < ψ n p) (hψs : ∀ p, ∑' n, ENNReal.ofReal (ψ n p) ≤ 1)
    (hψc : ∀ n k y, Continuous fun z : E => ψ n (k, y, z)) {C : ℝ}
    (hψb : ∀ n p, |-log (ψ n p)| ≤ C + 2 * log ((n : ℝ) + 2)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] 0, ∫ ω, ccost P r ω ∂mS ≤ ∫ ω, -log (ψ (aOf ω - 1) (obsMap P ω)) ∂mS + δ := by
  have hψ1 : ∀ n p, ψ n p ≤ 1 := fun n p => ENNReal.ofReal_le_one.1 ((ENNReal.le_tsum n).trans (hψs p))
  have hnn : ∀ n p, 0 ≤ -log (ψ n p) := fun n p => neg_nonneg.2 (log_nonpos (hψ0 n p).le (hψ1 n p))
  set B : Om → ℝ := fun ω => C + 2 * log ((aOf ω : ℝ) + 2)
  have hBi : Integrable B mS := (integrable_const C).add (integrable_log_digit.const_mul 2)
  have hbω : ∀ ω z, |-log (ψ (aOf ω - 1) (ω.1, ω.2.2, z))| ≤ B ω := fun ω z =>
    (hψb _ _).trans (by have := log_digit_sub_le ω; simp only [B]; linarith)
  have hgk : ∀ r, Continuous fun ζ : E => gk r ζ := fun r => by unfold gk; fun_prop
  set inner : ℝ → Om → ℝ := fun r ω => ∫ ζ, gk r ζ * -log (ψ (aOf ω - 1) (ω.1, ω.2.2, obsV P ω + ζ))
  have hGm : ∀ r n, Measurable fun q : Om × E => gk r q.2 * -log (ψ n (q.1.1, q.1.2.2, obsV P q.1 + q.2)) :=
    fun r n => ((hgk r).measurable.comp measurable_snd).mul
      ((Real.measurable_log.comp ((hψm n).comp (measurable_noisy P))).neg)
  have hinm : ∀ r, Measurable (inner r) := fun r =>
    ((measurable_digit_index_real (hGm r)).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hinb : ∀ r, 0 < r → ∀ ω, |inner r ω| ≤ B ω := by
    intro r hr ω
    have hb : ∀ ζ, ‖gk r ζ * -log (ψ (aOf ω - 1) (ω.1, ω.2.2, obsV P ω + ζ))‖ ≤ gk r ζ * B ω := fun ζ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gk_pos hr.ne' ζ)]
      exact mul_le_mul_of_nonneg_left (hbω _ _) (gk_pos hr.ne' ζ).le
    have := norm_integral_le_of_norm_le ((integrable_gk hr).mul_const (B ω)) (Eventually.of_forall hb)
    rwa [integral_mul_const, integral_gk hr, one_mul, Real.norm_eq_abs] at this
  have hinint : ∀ r, 0 < r → ∀ ω, Integrable fun ζ => gk r ζ * -log (ψ (aOf ω - 1) (ω.1, ω.2.2, obsV P ω + ζ)) := by
    intro r hr ω
    refine ((integrable_gk hr).mul_const (B ω)).mono'
      ((hGm r _).comp measurable_prodMk_left).aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gk_pos hr.ne' ζ)]
    exact mul_le_mul_of_nonneg_left (hbω _ _) (gk_pos hr.ne' ζ).le
  -- convergence of the comparison cost
  have hlim : Tendsto (fun r => ∫ ω, inner r ω ∂mS) (𝓝[>] 0)
      (𝓝 (∫ ω, -log (ψ (aOf ω - 1) (obsMap P ω)) ∂mS)) := by
    refine tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun r => (hinm r).aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun r hr => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hinb r hr ω) hBi (Eventually.of_forall fun ω => ?_)
    have hφ : Continuous fun z : E => -log (ψ (aOf ω - 1) (ω.1, ω.2.2, z)) :=
      ((hψc _ _ _).log fun z => (hψ0 _ _).ne').neg
    exact tendsto_gauss_avg hφ (hbω ω) (obsV P ω)
  -- the Gibbs inequality in real form
  have hgibbs : ∀ r, 0 < r → ∫ ω, ccost P r ω ∂mS ≤ ∫ ω, inner r ω ∂mS := by
    intro r hr
    have hcnn : 0 ≤ᵐ[mS] ccost P r := by
      filter_upwards [ae_U01] with ω ⟨_, hy⟩; exact ccost_nonneg P hr hy
    have hinnn : ∀ ω, 0 ≤ inner r ω := fun ω =>
      integral_nonneg fun ζ => mul_nonneg (gk_pos hr.ne' ζ).le (hnn _ _)
    have hinI : Integrable (inner r) mS :=
      hBi.mono' (hinm r).aestronglyMeasurable (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hinb r hr ω)
    have h1 := lintegral_ccost_le P hr ψ hψm hψ0 hψs
    have h2 : ∫⁻ ω, (∫⁻ ζ, ENNReal.ofReal (gk r ζ * -log (ψ (aOf ω - 1) (ω.1, ω.2.2, obsV P ω + ζ)))) ∂mS
        = ENNReal.ofReal (∫ ω, inner r ω ∂mS) := by
      rw [ofReal_integral_eq_lintegral_ofReal hinI (Eventually.of_forall hinnn)]
      refine lintegral_congr fun ω => ?_
      rw [ofReal_integral_eq_lintegral_ofReal (hinint r hr ω) (Eventually.of_forall fun ζ =>
        mul_nonneg (gk_pos hr.ne' ζ).le (hnn _ _))]
    rw [h2] at h1
    rw [integral_eq_lintegral_of_nonneg_ae hcnn (integrable_ccost P hr).aestronglyMeasurable]
    calc (∫⁻ ω, ENNReal.ofReal (ccost P r ω) ∂mS).toReal
        ≤ (ENNReal.ofReal (∫ ω, inner r ω ∂mS)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      _ = ∫ ω, inner r ω ∂mS := ENNReal.toReal_ofReal (integral_nonneg hinnn)
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ)), self_mem_nhdsWithin]
    with r hr hr0
  exact (hgibbs r hr0).trans hr.le

/-! ### Approximating the class indicators -/

/-- The law of `(y, V)` at the finite state `k`. -/
def lawK (P : ℂ →L[ℝ] E) (k : St) : Measure (ℝ × E) := nu.map fun q : ℝ × ℝ => (q.2, obsV P (k, q))

theorem measurable_lawK_map (P : ℂ →L[ℝ] E) (k : St) :
    Measurable fun q : ℝ × ℝ => (q.2, obsV P (k, q)) :=
  measurable_snd.prodMk ((measurable_obsV P).comp measurable_prodMk_left)

instance (P : ℂ →L[ℝ] E) (k : St) : IsFiniteMeasure (lawK P k) := by unfold lawK; infer_instance

theorem lintegral_obsMap (P : ℂ →L[ℝ] E) {F : St × ℝ × E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (obsMap P ω) ∂mS = (Fintype.card St : ℝ≥0∞)⁻¹ * ∑ k, ∫⁻ u, F (k, u) ∂(lawK P k) := by
  have hm : Measurable fun ω : Om => F (obsMap P ω) := hF.comp (measurable_obsMap P)
  rw [lintegral_mS hm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hFk : Measurable fun u : ℝ × E => F (k, u) := hF.comp measurable_prodMk_left
  rw [lawK, lintegral_map hFk (measurable_lawK_map P k)]
  rfl

theorem abs_clamp_sub_le {g i : ℝ} (hi : i = 0 ∨ i = 1) : |max 0 (min 1 g) - i| ≤ |i - g| := by
  rcases hi with rfl | rfl
  · rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) ((min_le_right _ _).trans (le_abs_self _))
  · rw [abs_sub_comm, abs_of_nonneg (by linarith [max_le zero_le_one (min_le_left 1 g)] : (0 : ℝ) ≤ 1 - max 0 (min 1 g))]
    by_cases hg : 1 ≤ g
    · rw [min_eq_left hg, max_eq_right zero_le_one]; simp
    · push Not at hg
      rw [min_eq_right hg.le, abs_of_pos (by linarith : (0 : ℝ) < 1 - g)]
      linarith [le_max_right 0 g]

theorem exists_cont_approx (μ : Measure (ℝ × E)) [IsFiniteMeasure μ] {A : Set (ℝ × E)}
    (hA : MeasurableSet A) {ε' : ℝ} (hε' : 0 < ε') : ∃ g : ℝ × E → ℝ, Continuous g ∧
      ∫⁻ u, ENNReal.ofReal |A.indicator (fun _ => (1 : ℝ)) u - g u| ∂μ ≤ ENNReal.ofReal ε' := by
  obtain ⟨g, hg, -⟩ := MemLp.exists_boundedContinuous_eLpNorm_sub_le (μ := μ) (p := 1)
    ENNReal.one_ne_top (memLp_indicator_const 1 hA (1 : ℝ) (Or.inr (measure_ne_top _ _)))
    (ENNReal.ofReal_pos.2 hε').ne'
  refine ⟨g, g.continuous, ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm] at hg
  simpa only [Pi.sub_apply, Real.enorm_eq_ofReal_abs] using hg

/-- The tail contribution `E[2 log(a+2); a - 1 ≥ K]` vanishes as `K → ∞`. -/
theorem tendsto_tail_cost :
    Tendsto (fun K : ℕ => ∫ ω, {ω : Om | K ≤ aOf ω - 1}.indicator
      (fun ω => 2 * log ((aOf ω : ℝ) + 2)) ω ∂mS) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ ω : Om, (0 : ℝ) ∂mS := by simp
  rw [h0]
  have hm : Measurable fun ω : Om => 2 * log ((aOf ω : ℝ) + 2) :=
    measurable_const.mul (Real.measurable_log.comp
      (((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp measurable_aOf).add measurable_const))
  have hS : ∀ K : ℕ, MeasurableSet {ω : Om | K ≤ aOf ω - 1} := fun K =>
    measurableSet_le measurable_const (measurable_aOf.sub_const 1)
  refine tendsto_integral_of_dominated_convergence (fun ω => 2 * log ((aOf ω : ℝ) + 2))
    (fun K => (hm.indicator (hS K)).aestronglyMeasurable) (integrable_log_digit.const_mul 2)
    (fun K => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
  · have hnn : 0 ≤ 2 * log ((aOf ω : ℝ) + 2) := mul_nonneg zero_le_two (log_digit_nonneg _)
    have hnn' : ∀ x : Om, 0 ≤ 2 * log ((aOf x : ℝ) + 2) := fun x => mul_nonneg zero_le_two (log_digit_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun x _ => hnn' x) _)]
    exact indicator_le_self' (fun x _ => hnn' x) ω
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (aOf ω - 1)] with K hK
    rw [indicator_of_notMem (by simp only [mem_ofPred_eq, not_le]; exact hK)]

theorem tendsto_ell :
    Tendsto (fun η : ℝ => log ((1 + η) / (1 - η) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun η : ℝ => log ((1 + η) / (1 - η) ^ 2)) 0 := by
    refine ContinuousAt.log ?_ (by norm_num)
    exact (continuousAt_const.add continuousAt_id).div ((continuousAt_const.sub continuousAt_id).pow 2)
      (by norm_num)
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using this

/-- The class indicator of a digit function. -/
def indc (K : ℕ) (α : St × ℝ × E → ℕ) (c : ℕ) (p : St × ℝ × E) : ℝ :=
  if c = min (α p - 1) K then 1 else 0

theorem measurable_indc (K : ℕ) {α : St × ℝ × E → ℕ} (hα : Measurable α) (c : ℕ) :
    Measurable (indc K α c) := by
  unfold indc
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_eq_fun measurable_const ((hα.sub_const 1).min measurable_const)

/-- **Existence of good continuous codings** when the digit is a Borel function of `(s, V)`. -/
theorem exists_coding_small (P : ℂ →L[ℝ] E) {α : St × ℝ × E → ℕ} (hαm : Measurable α)
    (hα : ∀ᵐ ω ∂mS, aOf ω = α (obsMap P ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (η : ℝ) (g : St → ℕ → ℝ × E → ℝ), 0 < η ∧ η ≤ 1 / 2 ∧ (∀ k c, Continuous (g k c)) ∧
      ∫ ω, -log (psiD K η g (aOf ω - 1) (obsMap P ω)) ∂mS ≤ ε := by
  -- the cutoff
  obtain ⟨K, hK⟩ := (tendsto_tail_cost.eventually (gt_mem_nhds (div_pos hε three_pos))).exists
  -- the mixing weight
  obtain ⟨η, ⟨hηℓ, hη2⟩, hη0⟩ := ((tendsto_ell.eventually (gt_mem_nhds (div_pos hε three_pos))).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).and
    self_mem_nhdsWithin |>.exists
  have hη0' : 0 < η := hη0
  have hη2' : η ≤ 1 / 2 := hη2.le
  set ℓ := log ((1 + η) / (1 - η) ^ 2)
  set L := log (((K : ℝ) + 1) / η)
  have hL : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ hη0']; linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)])
  have hℓ0 : 0 ≤ ℓ := log_nonneg (by
    rw [le_div_iff₀ (by nlinarith)]; nlinarith)
  set ε' := ε / 3 * η / (((K : ℝ) + 1) * (L + 1))
  have hε' : 0 < ε' := by positivity
  -- the approximants
  set A : St → ℕ → Set (ℝ × E) := fun k c => {u | c = min (α (k, u) - 1) K}
  have hA : ∀ k c, MeasurableSet (A k c) := fun k c =>
    measurableSet_eq_fun measurable_const (((hαm.comp measurable_prodMk_left).sub_const 1).min
      measurable_const)
  have hex : ∀ k c, ∃ g : ℝ × E → ℝ, Continuous g ∧
      ∫⁻ u, ENNReal.ofReal |(A k c).indicator (fun _ => (1 : ℝ)) u - g u| ∂(lawK P k) ≤
        ENNReal.ofReal ε' := fun k c => exists_cont_approx (lawK P k) (hA k c) hε'
  choose g hgc hg using hex
  refine ⟨K, η, g, hη0', hη2', hgc, ?_⟩
  -- the discrepancy
  set D : Om → ℝ := fun ω => ∑ c ∈ Finset.range (K + 1),
    |hcl g c (obsMap P ω) - indc K α c (obsMap P ω)|
  have hDm : Measurable D := Finset.measurable_sum _ fun c _ =>
    (continuous_abs.measurable.comp (((measurable_hcl g hgc c).sub (measurable_indc K hαm c)).comp (measurable_obsMap P)))
  have hterm : ∀ c, ∫⁻ ω, ENNReal.ofReal |hcl g c (obsMap P ω) - indc K α c (obsMap P ω)| ∂mS ≤
      ENNReal.ofReal ε' := by
    intro c
    have hFm : Measurable fun p : St × ℝ × E => ENNReal.ofReal |hcl g c p - indc K α c p| :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((measurable_hcl g hgc c).sub (measurable_indc K hαm c)))
    rw [lintegral_obsMap P hFm]
    have hk : ∀ k, ∫⁻ u, ENNReal.ofReal |hcl g c (k, u) - indc K α c (k, u)| ∂(lawK P k) ≤
        ENNReal.ofReal ε' := by
      intro k
      refine le_trans (lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_) (hg k c)
      have hi : indc K α c (k, u) = (A k c).indicator (fun _ => (1 : ℝ)) u := by
        simp only [indc, A, indicator, mem_ofPred_eq]
      rw [hi]
      have h01 : (A k c).indicator (fun _ => (1 : ℝ)) u = 0 ∨ (A k c).indicator (fun _ => (1 : ℝ)) u = 1 := by
        unfold indicator; split_ifs <;> simp
      exact abs_clamp_sub_le h01
    calc (Fintype.card St : ℝ≥0∞)⁻¹ * ∑ k, ∫⁻ u, ENNReal.ofReal |hcl g c (k, u) - indc K α c (k, u)| ∂(lawK P k)
        ≤ (Fintype.card St : ℝ≥0∞)⁻¹ * ∑ _k : St, ENNReal.ofReal ε' := by gcongr with k; exact hk k
      _ = ENNReal.ofReal ε' := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  have hDl : ∫⁻ ω, ENNReal.ofReal (D ω) ∂mS ≤ ((K : ℝ≥0∞) + 1) * ENNReal.ofReal ε' := by
    have e : ∀ ω, ENNReal.ofReal (D ω) = ∑ c ∈ Finset.range (K + 1),
        ENNReal.ofReal |hcl g c (obsMap P ω) - indc K α c (obsMap P ω)| := fun ω =>
      ENNReal.ofReal_sum_of_nonneg fun c _ => abs_nonneg _
    simp only [e]
    have hmc : ∀ c ∈ Finset.range (K + 1), Measurable fun ω : Om =>
        ENNReal.ofReal |hcl g c (obsMap P ω) - indc K α c (obsMap P ω)| := fun c _ =>
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        (((measurable_hcl g hgc c).sub (measurable_indc K hαm c)).comp (measurable_obsMap P)))
    rw [lintegral_finsetSum _ hmc]
    calc ∑ c ∈ Finset.range (K + 1), ∫⁻ ω, ENNReal.ofReal |hcl g c (obsMap P ω) - indc K α c (obsMap P ω)| ∂mS
        ≤ ∑ _c ∈ Finset.range (K + 1), ENNReal.ofReal ε' := Finset.sum_le_sum fun c _ => hterm c
      _ = ((K : ℝ≥0∞) + 1) * ENNReal.ofReal ε' := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  -- Markov
  set Bad : Set Om := {ω | η ≤ D ω}
  have hBad : MeasurableSet Bad := measurableSet_le measurable_const hDm
  have hBadm : mS.real Bad ≤ ((K : ℝ) + 1) * ε' / η := by
    have h1 := meas_ge_le_lintegral_div (μ := mS) (ENNReal.measurable_ofReal.comp hDm).aemeasurable
      (ENNReal.ofReal_pos.2 hη0').ne' ENNReal.ofReal_ne_top
    have hsub : Bad ⊆ {ω | ENNReal.ofReal η ≤ ENNReal.ofReal (D ω)} := fun ω hω =>
      ENNReal.ofReal_le_ofReal hω
    have h2 : mS Bad ≤ ((K : ℝ≥0∞) + 1) * ENNReal.ofReal ε' / ENNReal.ofReal η :=
      (measure_mono hsub).trans (h1.trans (ENNReal.div_le_div_right hDl _))
    have h3 : ((K : ℝ≥0∞) + 1) * ENNReal.ofReal ε' / ENNReal.ofReal η =
        ENNReal.ofReal (((K : ℝ) + 1) * ε' / η) := by
      rw [ENNReal.ofReal_div_of_pos hη0', ENNReal.ofReal_mul (by positivity)]
      congr 2; rw [ENNReal.ofReal_add (by positivity) zero_le_one]; simp
    rw [h3] at h2
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  -- the pointwise bound
  set tail : Om → ℝ := {ω : Om | K ≤ aOf ω - 1}.indicator (fun ω => 2 * log ((aOf ω : ℝ) + 2))
  have hpt : ∀ᵐ ω ∂mS, -log (psiD K η g (aOf ω - 1) (obsMap P ω)) ≤
      ℓ + L * Bad.indicator (fun _ => (1 : ℝ)) ω + tail ω := by
    filter_upwards [hα] with ω hω
    set n := aOf ω - 1
    set p := obsMap P ω
    have hc0 : min n K ∈ Finset.range (K + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _))
    have hcp : 0 < η / ((K : ℝ) + 1) := by positivity
    have hpc := psiC_ge (K := K) (by linarith : η ≤ 1) g (min n K) p
    unfold psiD
    rw [log_mul (lt_of_lt_of_le hcp hpc).ne' (vw_pos K n).ne', neg_add]
    have hv : -log (vw K n) ≤ tail ω := by
      refine (neg_log_vw_le K n).trans ?_
      simp only [tail, indicator, mem_ofPred_eq]
      split_ifs with h
      · have := log_digit_sub_le ω; linarith
      · exact le_rfl
    have hindnn : 0 ≤ L * Bad.indicator (fun _ => (1 : ℝ)) ω :=
      mul_nonneg hL (indicator_nonneg (fun _ _ => zero_le_one) _)
    by_cases hD : D ω ≤ η
    · have hidx : ∀ c, indc K α c p = if c = min n K then 1 else 0 := fun c => by
        simp only [indc, p, ← hω, n]
      have hgood := neg_log_psiC_good hη0' hη2' g hc0 p (by
        simp only [← hidx]; exact hD)
      linarith
    · have hb : Bad.indicator (fun _ => (1 : ℝ)) ω = 1 :=
        indicator_of_mem (show ω ∈ Bad from (not_le.1 hD).le) _
      have h1 : -log (psiC K η g (min n K) p) ≤ L := by
        rw [neg_le, ← log_inv, inv_div]; exact log_le_log hcp hpc
      rw [hb, mul_one]; linarith
  -- integrate
  have hIpsi : Integrable (fun ω => -log (psiD K η g (aOf ω - 1) (obsMap P ω))) mS := by
    refine ((integrable_const L).add (integrable_log_digit.const_mul 2)).mono'
      ((measurable_digit_index_real (G := fun n q => -log (psiD K η g n (obsMap P q.1)))
        (fun n => (Real.measurable_log.comp ((measurable_psiD K η g hgc n).comp
          ((measurable_obsMap P).comp measurable_fst))).neg)).comp
        (measurable_id.prodMk (measurable_const (a := (0 : E))))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_neg_log_psiD_le hη0' hη2' g _ _).trans ?_
    have := log_digit_sub_le ω
    simp only [Pi.add_apply]; linarith
  have hIbad : Integrable (Bad.indicator fun _ => (1 : ℝ)) mS := (integrable_const 1).indicator hBad
  have hItail : Integrable tail mS := (integrable_log_digit.const_mul 2).indicator
    (measurableSet_le measurable_const (measurable_aOf.sub_const 1))
  have hI1 : Integrable (fun ω : Om => ℓ + L * Bad.indicator (fun _ => (1 : ℝ)) ω) mS :=
    (integrable_const ℓ).add (hIbad.const_mul L)
  have hint : ∫ ω, -log (psiD K η g (aOf ω - 1) (obsMap P ω)) ∂mS ≤
      ∫ ω, (ℓ + L * Bad.indicator (fun _ => (1 : ℝ)) ω + tail ω) ∂mS :=
    integral_mono_ae hIpsi (hI1.add hItail) hpt
  rw [integral_add hI1 hItail,
    integral_add (integrable_const ℓ) (hIbad.const_mul L), integral_const, integral_const_mul,
    integral_indicator_const _ hBad] at hint
  simp only [probReal_univ, smul_eq_mul, one_mul, mul_one] at hint
  have hK' : ∫ ω, tail ω ∂mS < ε / 3 := hK
  have hbadc : L * mS.real Bad ≤ ε / 3 := by
    calc L * mS.real Bad ≤ L * (((K : ℝ) + 1) * ε' / η) := mul_le_mul_of_nonneg_left hBadm hL
      _ = ε / 3 * (L / (L + 1)) := by simp only [ε']; field_simp
      _ ≤ ε / 3 * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by linarith)).2 (by linarith)) (by positivity)
      _ = ε / 3 := mul_one _
  linarith

/-- **Vanishing coding cost**: if the digit is almost surely a Borel function of `(s, V)`, then
`E[coding cost] → 0` as the noise level tends to zero. -/
theorem ccost_tendsto_zero (P : ℂ →L[ℝ] E) {α : St × ℝ × E → ℕ} (hαm : Measurable α)
    (hα : ∀ᵐ ω ∂mS, aOf ω = α (obsMap P ω)) :
    Tendsto (fun r => ∫ ω, ccost P r ω ∂mS) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => eventually_nhdsWithin_of_forall fun r hr => ?_, fun a ha => ?_⟩
  · exact ha.trans_le (integral_nonneg_of_ae (by
      filter_upwards [ae_U01] with ω ⟨_, hy⟩; exact ccost_nonneg P hr hy))
  · obtain ⟨K, η, g, hη0, hη2, hgc, hcost⟩ := exists_coding_small P hαm hα (half_pos ha)
    have hη1 : η ≤ 1 := by linarith
    have hev := ccost_eventually_le P (psiD K η g) (measurable_psiD K η g hgc)
      (fun n p => psiD_pos hη0 hη1 g n p) (fun p => tsum_psiD_le hη0.le hη1 g p)
      (fun n k y => continuous_psiD K η g hgc n k y) (fun n p => abs_neg_log_psiD_le hη0 hη2 g n p)
      (half_pos (half_pos ha))
    filter_upwards [hev] with r hr
    linarith

end RiemannCurve
