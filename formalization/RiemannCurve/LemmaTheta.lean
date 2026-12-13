import RiemannCurve.WeightedPrimitive
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Lemma 2.1 (the theta transformation of the weighted primitives)

For `a ≥ 1`, `y ∈ [0,1]` and `t ∈ [0,1]`,
`F_{i,y}(b_a t) = F_{i,y}(b_a 0) + (a+y)^{-3/2} U_{i,a} F_{j, b_a y}(t)` with `j = τ^a σ i`,
`b_a t = 1/(a+t)` and `U_{i,a} z = -e^{π i (1 - a 1_{i=4})/4} z̄`.
We state the conjugate identity. -/
noncomputable section
namespace RiemannCurve
open Complex Set Metric Filter Topology
open scoped ComplexConjugate Real

/-- The new index `j = τ^a σ(i)`. -/
def jIdx (i : Ix) (a : ℕ) : Ix := Ix.tau^[a] i.sigma

/-- The conjugate of the unimodular factor of `U_{i,a}`. -/
def cphase (i : Ix) (a : ℕ) : ℂ :=
  cexp (-(π * I / 4)) * (if i = .four then cexp (π * I / 4) ^ a else 1)

theorem norm_cphase (i : Ix) (a : ℕ) : ‖cphase i a‖ = 1 := by
  have h1 : ‖cexp (-(π * I / 4))‖ = 1 := by
    rw [norm_exp]; simp
  have h2 : ‖cexp (π * I / 4)‖ = 1 := by
    rw [norm_exp]; simp
  unfold cphase; split_ifs <;> simp [h1, h2, norm_pow]

theorem sigma_eq_two (i : Ix) : i.sigma = .two ↔ i = .four := by cases i <;> simp [Ix.sigma]

/-! ## Two pointwise identities -/

theorem sqrt_neg_I : (-I) ^ (1 / 2 : ℂ) = cexp (-(π * I / 4)) := by
  rw [cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), log_neg_I]; congr 1; ring

theorem arg_neg_I' : arg (-I) = -(π / 2) := by simp

theorem conj_div_nat_add (a : ℕ) (z : ℂ) : conj (1 / ((a : ℂ) + z)) = 1 / ((a : ℂ) + conj z) := by
  rw [map_div₀, map_one, map_add, conj_natCast]

/-- Inversion and translation in the form needed for the derivative identity. -/
theorem conj_theta_zeta (i : Ix) (a : ℕ) {z : ℂ} (hz : 0 < z.im) (hre : 0 < ((a : ℂ) + z).re) :
    conj (theta i (conj (1 / ((a : ℂ) + z))))
      = cphase i a * ((a : ℂ) + z) ^ (1 / 2 : ℂ) * theta (jIdx i a) z := by
  set u : ℂ := -((a : ℂ) + conj z) with hu
  have hu_im : 0 < u.im := by simp [hu, hz]
  have hzeta : conj (1 / ((a : ℂ) + z)) = -1 / u := by
    rw [conj_div_nat_add, hu]; field_simp
  rw [hzeta, theta_inv i hu_im, map_mul, conj_theta]
  have hneg : -conj u = z + a := by simp [hu]; ring
  rw [hneg, theta_add_nat]
  -- the square root
  have hx : (-I * u).arg ≠ π := by
    have : 0 < (-I * u).re := by simp [hu, hz]
    exact ne_of_lt (lt_of_lt_of_le (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl this))).2
      (by linarith [Real.pi_pos]))
  have hhalf : conj (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, conj_ofReal]
  have hc : conj ((-I * u) ^ (1 / 2 : ℂ)) = (conj (-I * u)) ^ (1 / 2 : ℂ) := by
    rw [conj_cpow _ _ hx, hhalf]
  have hcu : conj (-I * u) = -I * ((a : ℂ) + z) := by simp [hu]; ring
  rw [hc, hcu]
  have hA0 : (a : ℂ) + z ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have hsplit : (-I * ((a : ℂ) + z)) ^ (1 / 2 : ℂ) = (-I) ^ (1 / 2 : ℂ) * ((a : ℂ) + z) ^ (1 / 2 : ℂ) := by
    apply mul_cpow_of_arg (neg_ne_zero.mpr I_ne_zero) hA0
    have h := arg_mem_of_re_pos hre
    rw [arg_neg_I']
    constructor <;> linarith [h.1, h.2, Real.pi_pos]
  rw [hsplit, sqrt_neg_I]
  unfold cphase jIdx
  by_cases h4 : i = .four
  · subst h4; simp [Ix.sigma]; ring
  · have : ¬ i.sigma = .two := fun h => h4 ((sigma_eq_two i).mp h)
    simp only [this, if_false, h4]; ring

theorem inv_re_pos {x : ℂ} (hx : 0 < x.re) : 0 < (x⁻¹).re := by
  rw [inv_re]; exact div_pos hx (normSq_pos.mpr (fun h => by simp [h] at hx))

theorem div_cpow_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) (s : ℂ) :
    (x / y) ^ s = x ^ s / y ^ s := by
  have hy' : y.arg ≠ π := ne_of_lt (lt_of_lt_of_le (arg_mem_of_re_pos hy).2 (by linarith [Real.pi_pos]))
  rw [div_eq_mul_inv, mul_cpow_of_re_pos hx (inv_re_pos hy), inv_cpow _ _ hy', div_eq_mul_inv]

/-- The weight identity. -/
theorem weight_identity {a : ℕ} (ha : 1 ≤ a) {y : ℝ} (hy : Par y) {z : ℂ} (hre : 0 ≤ z.re) :
    conj (wt y (conj (1 / ((a : ℂ) + z)))) * ((a : ℂ) + z) ^ (1 / 2 : ℂ) * (1 / ((a : ℂ) + z) ^ 2)
      = ((a + y : ℝ) : ℂ) ^ (-(3 / 2 : ℂ)) * wt (1 / (a + y)) z := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  set A : ℂ := (a : ℂ) + z with hA
  set Y : ℂ := ((a + y : ℝ) : ℂ) with hY
  set W : ℂ := A + y with hW
  have hAre : 0 < A.re := by simp [hA]; linarith
  have hYre : 0 < Y.re := by simp [hY]; linarith [hy.1]
  have hWre : 0 < W.re := by simp [hW, hA]; linarith [hy.1]
  have hA0 : A ≠ 0 := fun h => by rw [h] at hAre; simp at hAre
  have hY0 : Y ≠ 0 := fun h => by rw [h] at hYre; simp at hYre
  -- the conjugated weight
  have hbase : conj (1 + (y : ℂ) * conj (1 / A)) = W / A := by
    rw [map_add, map_one, map_mul, conj_ofReal, conj_conj, hW]; field_simp
  have hbase_re : 0 < (1 + (y : ℂ) * conj (1 / A)).re := by
    have : 0 < (conj (1 / A)).re := by rw [conj_re, one_div]; exact inv_re_pos hAre
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith [hy.1]
  have harg : (1 + (y : ℂ) * conj (1 / A)).arg ≠ π :=
    ne_of_lt (lt_of_lt_of_le (arg_mem_of_re_pos hbase_re).2 (by linarith [Real.pi_pos]))
  have hconj : conj (wt y (conj (1 / A))) = (W / A) ^ (-(3 / 2 : ℂ)) := by
    have h32 : conj (-(3 / 2) : ℂ) = -(3 / 2) := by
      rw [show (-(3 / 2) : ℂ) = ((-(3 / 2) : ℝ) : ℂ) by push_cast; ring, conj_ofReal]
    rw [wt, ← hbase, conj_cpow _ _ harg, h32]
  rw [hconj, div_cpow_of_re_pos hWre hAre]
  -- right side
  have hY0' : (a : ℂ) + (y : ℂ) ≠ 0 := by
    have := hY0; rw [hY] at this; push_cast at this; exact this
  have hrhs : 1 + ((1 / (a + y) : ℝ) : ℂ) * z = W / Y := by
    rw [hW, hA, hY]; push_cast; field_simp; ring
  rw [wt, hrhs, div_cpow_of_re_pos hWre hYre]
  have hA2 : A ^ (1 / 2 : ℂ) / A ^ (-(3 / 2 : ℂ)) = A ^ 2 := by
    rw [← cpow_sub _ _ hA0, show (1 / 2 : ℂ) - -(3 / 2) = (2 : ℕ) by norm_num, cpow_natCast]
  have hYs : Y ^ (-(3 / 2 : ℂ)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff, not_and_or]; exact Or.inl hY0
  have hAs : A ^ (-(3 / 2 : ℂ)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff, not_and_or]; exact Or.inl hA0
  field_simp
  rw [← hA2]; field_simp

/-! ## The region -/

/-- The closed strip `[0,1] × [0, 1/8]`. -/
def strip : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ 0 ≤ z.im ∧ z.im ≤ 1 / 8}

theorem mem_wdisc_of {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) (h2 : |w.im| ≤ 1 / 8) : w ∈ wdisc := by
  rw [wdisc, mem_ball_iff_norm]
  have e : ‖w - 1 / 2‖ ^ 2 = (w.re - 1 / 2) ^ 2 + w.im ^ 2 := by
    rw [← normSq_eq_norm_sq]; simp [normSq_apply]; ring
  have h3 : w.im ^ 2 ≤ (1 / 8) ^ 2 := by nlinarith [sq_abs w.im, abs_nonneg w.im]
  have h4 : (w.re - 1 / 2) ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith
  have : ‖w - 1 / 2‖ ^ 2 < (3 / 4) ^ 2 := by rw [e]; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) this

theorem mem_strip_iff' (s η : ℝ) :
    (s : ℂ) + η * I ∈ strip ↔ 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 / 8 := by
  simp [strip]

theorem strip_sub_wdisc {z : ℂ} (hz : z ∈ strip) : z ∈ wdisc :=
  mem_wdisc_of hz.1 hz.2.1 (by rw [abs_of_nonneg hz.2.2.1]; exact hz.2.2.2)

theorem zeta_re_im {a : ℕ} (ha : 1 ≤ a) {z : ℂ} (hz : z ∈ strip) :
    0 < (conj (1 / ((a : ℂ) + z))).re ∧ (conj (1 / ((a : ℂ) + z))).re ≤ 1 ∧
      0 ≤ (conj (1 / ((a : ℂ) + z))).im ∧ (conj (1 / ((a : ℂ) + z))).im ≤ z.im ∧
      (0 < z.im → 0 < (conj (1 / ((a : ℂ) + z))).im) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  obtain ⟨h0, h1, h2, h3⟩ := hz
  set w : ℂ := (a : ℂ) + z
  have hwre : w.re = a + z.re := by simp [w]
  have hwim : w.im = z.im := by simp [w]
  have hn : normSq w = (a + z.re) ^ 2 + z.im ^ 2 := by rw [normSq_apply, hwre, hwim]; ring
  have hn1 : 1 ≤ normSq w := by rw [hn]; nlinarith
  have hnpos : 0 < normSq w := by linarith
  have hre : (conj (1 / w)).re = (a + z.re) / normSq w := by
    rw [conj_re, one_div, inv_re, hwre]
  have him : (conj (1 / w)).im = z.im / normSq w := by
    rw [conj_im, one_div, inv_im, hwim]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hre]; exact div_pos (by linarith) hnpos
  · rw [hre, div_le_one hnpos, hn]; nlinarith
  · rw [him]; exact div_nonneg h2 hnpos.le
  · rw [him, div_le_iff₀ hnpos]; nlinarith
  · intro hpos; rw [him]; exact div_pos hpos hnpos

theorem zeta_mem {a : ℕ} (ha : 1 ≤ a) {z : ℂ} (hz : z ∈ strip) :
    conj (1 / ((a : ℂ) + z)) ∈ wdisc ∩ closedUHP := by
  obtain ⟨h0, h1, h2, h3, -⟩ := zeta_re_im ha hz
  refine ⟨mem_wdisc_of h0.le h1 ?_, h2⟩
  rw [abs_of_nonneg h2]; exact h3.trans hz.2.2.2

/-! ## The lemma -/

theorem par_inv {a : ℕ} (ha : 1 ≤ a) {y : ℝ} (hy : Par y) : Par (1 / (a + y)) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  refine ⟨by have := hy.1; positivity, ?_⟩
  rw [div_le_one (by linarith [hy.1])]; linarith [hy.1]

theorem lemma_theta (i : Ix) {a : ℕ} (ha : 1 ≤ a) {y : ℝ} (hy : Par y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    conj (wPrim i y (1 / ((a : ℂ) + t))) = conj (wPrim i y (1 / (a : ℂ)))
      - ((a + y : ℝ) : ℂ) ^ (-(3 / 2 : ℂ)) * cphase i a * wPrim (jIdx i a) (1 / (a + y)) t := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  set K : ℂ := ((a + y : ℝ) : ℂ) ^ (-(3 / 2 : ℂ)) with hK
  set y' : ℝ := 1 / (a + y) with hy'def
  have hy' : Par y' := par_inv ha hy
  set j := jIdx i a
  set φ : ℂ → ℂ := fun z => conj (wPrim i y (conj (1 / ((a : ℂ) + z))))
    - conj (wPrim i y (1 / (a : ℂ))) + K * cphase i a * wPrim j y' z with hφ
  -- continuity on the strip
  have hA0 : ∀ z ∈ strip, (a : ℂ) + z ≠ 0 := by
    intro z hz h
    have := congrArg re h; simp at this; linarith [hz.1]
  have cont : ContinuousOn φ strip := by
    have c1 : ContinuousOn (fun z => conj (1 / ((a : ℂ) + z))) strip := by
      refine continuous_conj.comp_continuousOn ?_
      exact continuousOn_const.div (continuousOn_const.add continuousOn_id) hA0
    have c2 : ContinuousOn (fun z => wPrim i y (conj (1 / ((a : ℂ) + z)))) strip :=
      (continuousOn_wPrim i hy).comp c1 (fun z hz => zeta_mem ha hz)
    have c3 : ContinuousOn (wPrim j y') strip :=
      (continuousOn_wPrim j hy').mono (fun z hz => ⟨strip_sub_wdisc hz, hz.2.2.1⟩)
    exact ((continuous_conj.comp_continuousOn c2).sub continuousOn_const).add
      (continuousOn_const.mul c3)
  -- the derivative vanishes inside
  have deriv0 : ∀ z ∈ strip, 0 < z.im → HasDerivAt φ 0 z := by
    intro z hz hpos
    have hAre : 0 < ((a : ℂ) + z).re := by simp; linarith [hz.1]
    set ζ := conj (1 / ((a : ℂ) + z)) with hζ
    have hζmem := zeta_mem ha hz
    have hζim : 0 < ζ.im := (zeta_re_im ha hz).2.2.2.2 hpos
    -- derivative of z ↦ 1/(a+z)
    have hh : HasDerivAt (fun w : ℂ => 1 / ((a : ℂ) + w)) (-1 / ((a : ℂ) + z) ^ 2) z := by
      have h := (hasDerivAt_inv (hA0 z hz)).comp z ((hasDerivAt_id' z).const_add (a : ℂ))
      have e1 : (fun w : ℂ => 1 / ((a : ℂ) + w)) = (fun y : ℂ => y⁻¹) ∘ (fun w => (a : ℂ) + w) := by
        funext w; simp [one_div]
      rw [e1, show (-1 / ((a : ℂ) + z) ^ 2) = -(((a : ℂ) + z) ^ 2)⁻¹ * 1 by ring]
      exact h
    have hG := hasDerivAt_wPrim i hy hζmem.1 hζim
    have hGc : HasDerivAt (conj ∘ wPrim i y ∘ conj) (conj (wt y ζ * theta i ζ))
        (1 / ((a : ℂ) + z)) := by
      have := hG.conj_conj
      rw [conj_conj] at this; exact this
    have h1 := hGc.comp z hh
    have h2 := ((hasDerivAt_wPrim j hy' (strip_sub_wdisc hz) hpos).const_mul (K * cphase i a))
    have hsum := (h1.sub_const (conj (wPrim i y (1 / (a : ℂ))))).add h2
    have hval : conj (wt y ζ * theta i ζ) * (-1 / ((a : ℂ) + z) ^ 2)
        + K * cphase i a * (wt y' z * theta j z) = 0 := by
      rw [map_mul, conj_theta_zeta i a hpos hAre]
      have hw := weight_identity ha hy hz.1
      rw [← hζ] at hw
      calc conj (wt y ζ) * (cphase i a * ((a : ℂ) + z) ^ (1 / 2 : ℂ) * theta (jIdx i a) z)
            * (-1 / ((a : ℂ) + z) ^ 2) + K * cphase i a * (wt y' z * theta j z)
          = -(cphase i a * theta j z) * (conj (wt y ζ) * ((a : ℂ) + z) ^ (1 / 2 : ℂ)
              * (1 / ((a : ℂ) + z) ^ 2)) + K * cphase i a * (wt y' z * theta j z) := by ring
        _ = 0 := by rw [hw]; ring
    rw [hval] at hsum
    exact hsum
  -- the value at 0
  have φ0 : φ 0 = 0 := by
    simp only [hφ, add_zero, wPrim_zero, mul_zero]
    rw [show conj (1 / (a : ℂ)) = 1 / (a : ℂ) by rw [map_div₀, map_one, conj_natCast]]
    ring
  -- propagate along horizontal segments and pass to the boundary
  have horiz : ∀ η : ℝ, 0 < η → η ≤ 1 / 8 → φ (t + η * I) = φ (η * I) := by
    intro η hη hη'
    set g : ℝ → ℂ := fun s => φ (s + η * I)
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) + η * I ∈ strip :=
      fun s hs => (mem_strip_iff' s η).mpr ⟨hs.1, hs.2, hη.le, hη'⟩
    have gd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g 0 s := by
      intro s hs
      have hz := hmem s hs
      have him : 0 < ((s : ℂ) + η * I).im := by simpa using hη
      have := (deriv0 _ hz him).comp (s : ℂ) ((hasDerivAt_id' (s : ℂ)).add_const (η * I))
      simpa using this.comp_ofReal
    have gc : ContinuousOn g (Icc 0 t) := fun s hs =>
      (gd s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt
    have := constant_of_has_deriv_right_zero gc (fun s hs =>
      (gd s ⟨hs.1, hs.2.le.trans ht.2⟩).hasDerivWithinAt) t ⟨ht.1, le_rfl⟩
    simpa [g] using this
  have lim : ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun η : ℝ => φ (s + η * I)) (𝓝[>] 0) (𝓝 (φ s)) := by
    intro s hs
    have hs' : (s : ℂ) ∈ strip := by
      have := (mem_strip_iff' s 0).mpr ⟨hs.1, hs.2, le_rfl, by norm_num⟩; simpa using this
    have hpath : Tendsto (fun η : ℝ => (s : ℂ) + η * I) (𝓝[>] 0) (𝓝[strip] (s : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Continuous (fun η : ℝ => (s : ℂ) + η * I) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with η hη
        exact (mem_strip_iff' s η).mpr ⟨hs.1, hs.2, hη.1.le, hη.2.le⟩
    exact (cont _ hs').tendsto.comp hpath
  have key : φ t = 0 := by
    have h1 := lim t ht
    have h2 := lim 0 ⟨le_rfl, zero_le_one⟩
    have heq : (fun η : ℝ => φ (t + η * I)) =ᶠ[𝓝[>] 0] (fun η : ℝ => φ ((0 : ℝ) + η * I)) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with η hη
      rw [horiz η hη.1 hη.2.le]; simp
    have := tendsto_nhds_unique (h1.congr' heq) h2
    simpa [φ0] using this
  -- unfold
  have hreal : conj (1 / ((a : ℂ) + (t : ℂ))) = 1 / ((a : ℂ) + t) := by
    rw [conj_div_nat_add, conj_ofReal]
  simp only [hφ, hreal] at key
  linear_combination key

end RiemannCurve
