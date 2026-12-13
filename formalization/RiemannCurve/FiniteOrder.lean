import RiemannCurve.NonConstant
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # Finite order of vanishing in the parameter (step of Lemma 3.3)

For a nonzero functional `L` and `x ≠ z` in `[0,1]`, the parameter derivatives of
`y ↦ L(F_{i,y}(z) - F_{i,y}(x))` cannot all vanish at a point `y₀ ∈ [0,1]`.  Otherwise the
"Stieltjes functional" `Λ(g) = ∫_x^z g dφ`, `φ = L∘F_i`, would vanish on all `u^m E`
(`u = t/(1+y₀t)`, `E = (1+y₀t)^{-3/2}`), hence on all `C¹` functions by the Weierstrass theorem,
and `φ` would be constant on `[x,z]`, contrary to Lemma 3.2. -/
noncomputable section
namespace RiemannCurve
open Set Complex intervalIntegral Filter Topology

/-- `Λ(g) = g φ |_x^z - ∫_x^z g' φ`. -/
def Lam (φ g g' : ℝ → ℝ) (x z : ℝ) : ℝ := g z * φ z - g x * φ x - ∫ s in x..z, g' s * φ s

theorem Lam_sum {φ : ℝ → ℝ} {x z : ℝ} (s : Finset ℕ) (c : ℕ → ℝ) (G G' : ℕ → ℝ → ℝ)
    (hint : ∀ m ∈ s, IntervalIntegrable (fun t => G' m t * φ t) MeasureTheory.volume x z) :
    Lam φ (fun t => ∑ m ∈ s, c m * G m t) (fun t => ∑ m ∈ s, c m * G' m t) x z =
      ∑ m ∈ s, c m * Lam φ (G m) (G' m) x z := by
  unfold Lam
  have : (∫ t in x..z, (∑ m ∈ s, c m * G' m t) * φ t) = ∑ m ∈ s, c m * ∫ t in x..z, G' m t * φ t := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [intervalIntegral.integral_finset_sum (fun m hm => (hint m hm).const_mul (c m))]
    simp_rw [intervalIntegral.integral_const_mul]
  rw [this, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => by ring

theorem Lam_swap (φ g g' : ℝ → ℝ) (x z : ℝ) : Lam φ g g' z x = -Lam φ g g' x z := by
  unfold Lam; rw [intervalIntegral.integral_symm]; ring

/-- Continuity of `Λ` in the `C¹` topology on `[x,z]`. -/
theorem Lam_sub_le {φ g g' h h' : ℝ → ℝ} {x z ε M : ℝ} (hxz : x ≤ z)
    (hφ : ContinuousOn φ (Icc x z)) (hg' : ContinuousOn g' (Icc x z))
    (hh' : ContinuousOn h' (Icc x z)) (hM : ∀ t ∈ Icc x z, |φ t| ≤ M)
    (h0 : ∀ t ∈ Icc x z, |g t - h t| ≤ ε) (h1 : ∀ t ∈ Icc x z, |g' t - h' t| ≤ ε) :
    |Lam φ g g' x z - Lam φ h h' x z| ≤ ε * (2 * M + (z - x) * M) := by
  have hxm : x ∈ Icc x z := ⟨le_rfl, hxz⟩
  have hzm : z ∈ Icc x z := ⟨hxz, le_rfl⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hxm)
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h0 x hxm)
  have i1 : IntervalIntegrable (fun s => g' s * φ s) MeasureTheory.volume x z :=
    (hg'.mul hφ).intervalIntegrable_of_Icc hxz
  have i2 : IntervalIntegrable (fun s => h' s * φ s) MeasureTheory.volume x z :=
    (hh'.mul hφ).intervalIntegrable_of_Icc hxz
  have hI : |(∫ s in x..z, g' s * φ s) - ∫ s in x..z, h' s * φ s| ≤ ε * M * (z - x) := by
    rw [← intervalIntegral.integral_sub i1 i2]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := z)
      (f := fun s => g' s * φ s - h' s * φ s) (C := ε * M) (fun s hs => by
        rw [uIoc_of_le hxz] at hs
        have hs' : s ∈ Icc x z := ⟨hs.1.le, hs.2⟩
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
        exact mul_le_mul (h1 s hs') (hM s hs') (abs_nonneg _) hε)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ z - x)] at this
    simpa [Real.norm_eq_abs] using this
  unfold Lam
  have e1 : |g z * φ z - h z * φ z| ≤ ε * M := by
    rw [← sub_mul, abs_mul]; exact mul_le_mul (h0 z hzm) (hM z hzm) (abs_nonneg _) hε
  have e2 : |g x * φ x - h x * φ x| ≤ ε * M := by
    rw [← sub_mul, abs_mul]; exact mul_le_mul (h0 x hxm) (hM x hxm) (abs_nonneg _) hε
  calc |g z * φ z - g x * φ x - (∫ s in x..z, g' s * φ s) -
        (h z * φ z - h x * φ x - ∫ s in x..z, h' s * φ s)|
      = |(g z * φ z - h z * φ z) - (g x * φ x - h x * φ x) -
          ((∫ s in x..z, g' s * φ s) - ∫ s in x..z, h' s * φ s)| := by ring_nf
    _ ≤ |g z * φ z - h z * φ z| + |g x * φ x - h x * φ x| +
          |(∫ s in x..z, g' s * φ s) - ∫ s in x..z, h' s * φ s| := by
        refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ ε * M + ε * M + ε * M * (z - x) := by linarith
    _ = _ := by ring

/-! ### `C¹` approximation by `∑ c_m u^m E` -/

theorem cW_ne_zero : ∀ n, cW n ≠ 0
  | 0 => one_ne_zero
  | n + 1 => mul_ne_zero (cW_ne_zero n) (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)

/-- The inverse of `u`. -/
def tauw (y0 v : ℝ) : ℝ := v / (1 - y0 * v)

theorem one_sub_y_uw {y0 t : ℝ} (hA : 0 < Aw y0 t) : 1 - y0 * uw y0 t = 1 / Aw y0 t := by
  have := hA.ne'; unfold uw; unfold Aw at *; field_simp; ring

theorem tauw_uw {y0 t : ℝ} (hA : 0 < Aw y0 t) : tauw y0 (uw y0 t) = t := by
  have := hA.ne'
  unfold tauw; rw [one_sub_y_uw hA]; unfold uw; field_simp

theorem Aw_ge_one {y0 t : ℝ} (hy : Par y0) (ht : 0 ≤ t) : 1 ≤ Aw y0 t := by
  unfold Aw; nlinarith [hy.1]

theorem Ew_le_one {y0 t : ℝ} (hy : Par y0) (ht : 0 ≤ t) : Ew y0 t ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (Aw_ge_one hy ht) (by norm_num)

theorem Ew_pos {y0 t : ℝ} (hA : 0 < Aw y0 t) : 0 < Ew y0 t := Real.rpow_pos_of_pos hA _

/-- The weight in the `v` variable. -/
def hw (g : ℝ → ℝ) (y0 v : ℝ) : ℝ := g (tauw y0 v) * (1 - y0 * v) ^ (-(3 / 2 : ℝ))

def hw' (g g' : ℝ → ℝ) (y0 v : ℝ) : ℝ :=
  g' (tauw y0 v) * (1 / (1 - y0 * v) ^ 2) * (1 - y0 * v) ^ (-(3 / 2 : ℝ)) +
    g (tauw y0 v) * (3 / 2 * y0 * (1 - y0 * v) ^ (-(3 / 2 : ℝ) - 1))

theorem hasDerivAt_tauw {y0 v : ℝ} (hv : 0 < 1 - y0 * v) :
    HasDerivAt (tauw y0) (1 / (1 - y0 * v) ^ 2) v := by
  have h := (hasDerivAt_id v).div ((hasDerivAt_id v).const_mul y0 |>.const_sub 1) hv.ne'
  refine h.congr_deriv ?_
  simp only [id]; field_simp; ring

theorem hasDerivAt_hw {g g' : ℝ → ℝ} {y0 v : ℝ} (hv : 0 < 1 - y0 * v)
    (hg : HasDerivAt g (g' (tauw y0 v)) (tauw y0 v)) :
    HasDerivAt (hw g y0) (hw' g g' y0 v) v := by
  have h1 := hg.comp v (hasDerivAt_tauw hv)
  have hb : HasDerivAt (fun v => 1 - y0 * v) (-y0) v := by
    simpa using ((hasDerivAt_id v).const_mul y0).const_sub 1
  have h2 := hb.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hv.ne')
  refine (h1.mul h2).congr_deriv ?_
  unfold hw'; simp only [Function.comp_apply]; ring

theorem hw_uw (g : ℝ → ℝ) {y0 t : ℝ} (hA : 0 < Aw y0 t) : hw g y0 (uw y0 t) * Ew y0 t = g t := by
  unfold hw; rw [tauw_uw hA, one_sub_y_uw hA, Ew, mul_assoc]
  rw [one_div, Real.inv_rpow hA.le, ← Real.rpow_neg hA.le, ← Real.rpow_add hA]
  norm_num

/-- Approximation of a `C¹` function on `[a,b]` in `C¹` by combinations of `∂_y^m w_{y₀}`. -/
theorem approx_C1 {y0 a b : ℝ} (hy0 : Par y0) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {g g' : ℝ → ℝ} (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ℕ → ℝ), ∀ t ∈ Icc a b,
      |g t - ∑ m ∈ Finset.range N, c m * Wd m y0 t| ≤ ε ∧
      |g' t - ∑ m ∈ Finset.range N, c m * Vd m y0 t| ≤ ε := by
  set va := uw y0 a
  set vb := uw y0 b
  have hApos : ∀ t, 0 ≤ t → 0 < Aw y0 t := fun t ht => by
    unfold Aw; nlinarith [hy0.1]
  -- `τ` maps `[va, vb]` into `[a,b]`
  have hvpos : ∀ v ∈ Icc va vb, 0 < 1 - y0 * v := by
    intro v hv
    have h1 : 1 - y0 * vb = 1 / Aw y0 b := one_sub_y_uw (hApos b (ha.trans hab))
    have : 0 < 1 / Aw y0 b := by have := hApos b (ha.trans hab); positivity
    nlinarith [hy0.1, hv.2]
  have htau : ∀ v ∈ Icc va vb, tauw y0 v ∈ Icc a b := by
    intro v hv
    have hp := hvpos v hv
    have hAa := hApos a ha
    have hAb := hApos b (ha.trans hab)
    unfold tauw
    have e1 : va = a / Aw y0 a := rfl
    have e2 : vb = b / Aw y0 b := rfl
    have hv1 := hv.1; have hv2 := hv.2
    rw [e1, div_le_iff₀ hAa] at hv1
    rw [e2, le_div_iff₀ hAb] at hv2
    unfold Aw at hv1 hv2
    constructor
    · rw [le_div_iff₀ hp]; nlinarith
    · rw [div_le_iff₀ hp]; nlinarith
  have hvab : ∀ t ∈ Icc a b, uw y0 t ∈ Icc va vb := by
    intro t ht
    have hAt := hApos t (ha.trans ht.1)
    have hAa := hApos a ha
    have hAb := hApos b (ha.trans hab)
    constructor
    · show a / Aw y0 a ≤ t / Aw y0 t
      rw [div_le_div_iff₀ hAa hAt]; unfold Aw; nlinarith [ht.1]
    · show t / Aw y0 t ≤ b / Aw y0 b
      rw [div_le_div_iff₀ hAt hAb]; unfold Aw; nlinarith [ht.2]
  have hgcont : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  -- continuity of `h'`
  have htauc : ContinuousOn (tauw y0) (Icc va vb) := fun v hv =>
    (hasDerivAt_tauw (hvpos v hv)).continuousAt.continuousWithinAt
  have hh'c : ContinuousOn (hw' g g' y0) (Icc va vb) := by
    have c1 : ContinuousOn (fun v => 1 - y0 * v) (Icc va vb) := by fun_prop
    unfold hw'
    refine ContinuousOn.add ?_ ?_
    · refine ((hg'.comp htauc htau).mul ?_).mul ?_
      · exact continuousOn_const.div (c1.pow 2) fun v hv => pow_ne_zero 2 (hvpos v hv).ne'
      · exact c1.rpow_const fun v hv => Or.inl (hvpos v hv).ne'
    · refine (hgcont.comp htauc htau).mul (continuousOn_const.mul ?_)
      exact c1.rpow_const fun v hv => Or.inl (hvpos v hv).ne'
  -- Weierstrass
  set δ := ε / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn va vb (hw' g g' y0) hh'c δ hδ
  set n := Q.natDegree + 1
  set q : ℕ → ℝ := fun j => Q.coeff j
  have hQsum : ∀ v, Q.eval v = ∑ j ∈ Finset.range n, q j * v ^ j := fun v => by
    rw [Polynomial.eval_eq_sum_range]
  set P : ℝ → ℝ := fun v => hw g y0 va + ∑ j ∈ Finset.range n, q j * (v ^ (j + 1) - va ^ (j + 1)) / (j + 1)
  have hP : ∀ v, HasDerivAt P (Q.eval v) v := by
    intro v
    rw [hQsum]
    refine (HasDerivAt.fun_sum (u := Finset.range n)
      (A := fun j v => q j * (v ^ (j + 1) - va ^ (j + 1)) / (j + 1))
      (A' := fun j => q j * v ^ j) fun j _ => ?_).const_add _
    have := (((hasDerivAt_pow (j + 1) v).sub_const (va ^ (j + 1))).const_mul (q j)).div_const
      ((j : ℝ) + 1)
    refine this.congr_deriv ?_
    push_cast; field_simp
  -- `|P - h| ≤ δ` on `[va, vb]`
  have hPh : ∀ v ∈ Icc va vb, |P v - hw g y0 v| ≤ δ := by
    intro v hv
    have hd : ∀ w ∈ Icc va vb, HasDerivWithinAt (fun w => P w - hw g y0 w)
        (Q.eval w - hw' g g' y0 w) (Icc va vb) w := by
      intro w hw
      exact ((hP w).sub (hasDerivAt_hw (hvpos w hw) (hg _ (htau w hw)))).hasDerivWithinAt
    have hb : ∀ w ∈ Icc va vb, ‖Q.eval w - hw' g g' y0 w‖ ≤ δ := fun w hw =>
      (hQ w hw).le
    have := (convex_Icc va vb).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
      ⟨le_rfl, hv.1.trans hv.2⟩ hv
    have hP0 : P va - hw g y0 va = 0 := by simp [P]
    rw [hP0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
    have hvb1 : vb - va ≤ 1 := by
      have : vb ≤ 1 := by
        show b / Aw y0 b ≤ 1
        rw [div_le_one (hApos b (ha.trans hab))]; unfold Aw; nlinarith [hy0.1]
      have : 0 ≤ va := div_nonneg ha (hApos a ha).le
      linarith
    calc |P v - hw g y0 v| ≤ δ * |v - va| := this
      _ ≤ δ * 1 := by
          gcongr; rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.2]
      _ = δ := mul_one δ
  -- the coefficients
  set c : ℕ → ℝ := fun m => if m = 0 then hw g y0 va - ∑ j ∈ Finset.range n, q j * va ^ (j + 1) / (j + 1)
    else q (m - 1) / (m * cW m)
  have hsumW : ∀ t, ∑ m ∈ Finset.range (n + 1), c m * Wd m y0 t = P (uw y0 t) * Ew y0 t := by
    intro t
    rw [Finset.sum_range_succ']
    have h0 : c 0 * Wd 0 y0 t = (hw g y0 va - ∑ j ∈ Finset.range n, q j * va ^ (j + 1) / (j + 1)) *
        Ew y0 t := by
      simp only [c, if_true, Wd]; rw [show cW 0 = 1 from rfl]; ring
    have hj : ∀ j ∈ Finset.range n, c (j + 1) * Wd (j + 1) y0 t =
        q j * uw y0 t ^ (j + 1) / (j + 1) * Ew y0 t := by
      intro j _
      have := cW_ne_zero (j + 1)
      simp only [c, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Wd]
      push_cast; field_simp
    rw [Finset.sum_congr rfl hj, h0]
    simp only [P, add_mul, Finset.sum_mul]
    have hrw2 : ∀ j ∈ Finset.range n, q j * (uw y0 t ^ (j + 1) - va ^ (j + 1)) / (j + 1) * Ew y0 t =
        q j * uw y0 t ^ (j + 1) / (j + 1) * Ew y0 t - q j * va ^ (j + 1) / (j + 1) * Ew y0 t := by
      intro j _; ring
    rw [Finset.sum_congr rfl hrw2, Finset.sum_sub_distrib, sub_mul, Finset.sum_mul]
    ring
  refine ⟨n + 1, c, fun t ht => ?_⟩
  have hAt := hApos t (ha.trans ht.1)
  have hu := hvab t ht
  have hE1 := Ew_le_one hy0 (ha.trans ht.1)
  have hE0 := Ew_pos hAt
  have hA1 := Aw_ge_one hy0 (ha.trans ht.1)
  -- derivative identities
  have hDsum : HasDerivAt (fun t => ∑ m ∈ Finset.range (n + 1), c m * Wd m y0 t)
      (∑ m ∈ Finset.range (n + 1), c m * Vd m y0 t) t :=
    HasDerivAt.fun_sum (u := Finset.range (n + 1)) (A := fun m t => c m * Wd m y0 t)
      (A' := fun m => c m * Vd m y0 t) fun m _ => (hasDerivAt_Wd_t m hAt).const_mul (c m)
  have hDP : HasDerivAt (fun t => P (uw y0 t) * Ew y0 t)
      (Q.eval (uw y0 t) * (1 / Aw y0 t ^ 2) * Ew y0 t +
        P (uw y0 t) * (-(3 / 2) * y0 / Aw y0 t * Ew y0 t)) t :=
    ((hP _).comp t (hasDerivAt_uw_t hAt)).mul (hasDerivAt_Ew_t hAt)
  have hfun : (fun t => ∑ m ∈ Finset.range (n + 1), c m * Wd m y0 t) =
      fun t => P (uw y0 t) * Ew y0 t := funext hsumW
  rw [hfun] at hDsum
  have e1 := hDsum.unique hDP
  -- `g = h∘u · E` near `t`
  have hg2 : HasDerivAt (fun t => hw g y0 (uw y0 t) * Ew y0 t)
      (hw' g g' y0 (uw y0 t) * (1 / Aw y0 t ^ 2) * Ew y0 t +
        hw g y0 (uw y0 t) * (-(3 / 2) * y0 / Aw y0 t * Ew y0 t)) t := by
    have hh := hasDerivAt_hw (g := g) (g' := g') (hvpos _ hu) (by rw [tauw_uw hAt]; exact hg t ht)
    exact (hh.comp t (hasDerivAt_uw_t hAt)).mul (hasDerivAt_Ew_t hAt)
  have hev : (fun t => hw g y0 (uw y0 t) * Ew y0 t) =ᶠ[𝓝 t] g := by
    have : ∀ᶠ s in 𝓝 t, 0 < Aw y0 s :=
      ((show Continuous fun s => Aw y0 s by unfold Aw; fun_prop).continuousAt.eventually
        (lt_mem_nhds hAt))
    exact this.mono fun s hs => hw_uw g hs
  have e2 := (hg2.congr_of_eventuallyEq hev.symm).unique (hg t ht)
  have hPh' := hPh _ hu
  have hQh := (hQ _ hu).le
  constructor
  · rw [hsumW, ← hw_uw g hAt, ← sub_mul, abs_mul, abs_of_pos hE0, abs_sub_comm]
    calc |P (uw y0 t) - hw g y0 (uw y0 t)| * Ew y0 t ≤ δ * 1 :=
          mul_le_mul hPh' hE1 hE0.le hδ.le
      _ ≤ ε := by simp only [δ]; linarith
  · rw [e1, ← e2]
    have k1 : |1 / Aw y0 t ^ 2 * Ew y0 t| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      calc 1 / Aw y0 t ^ 2 * Ew y0 t ≤ 1 * 1 := by
            gcongr
            · rw [div_le_one (by positivity)]; nlinarith
        _ = 1 := by norm_num
    have k2 : |-(3 / 2) * y0 / Aw y0 t * Ew y0 t| ≤ 3 / 2 := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hE0, abs_of_pos (by linarith : 0 < Aw y0 t),
        abs_of_nonneg hy0.1]
      norm_num
      calc 3 / 2 * y0 / Aw y0 t * Ew y0 t ≤ 3 / 2 * 1 / 1 * 1 := by
            gcongr
            · exact hy0.2
        _ = 3 / 2 := by norm_num
    calc |hw' g g' y0 (uw y0 t) * (1 / Aw y0 t ^ 2) * Ew y0 t +
          hw g y0 (uw y0 t) * (-(3 / 2) * y0 / Aw y0 t * Ew y0 t) -
          (Q.eval (uw y0 t) * (1 / Aw y0 t ^ 2) * Ew y0 t +
            P (uw y0 t) * (-(3 / 2) * y0 / Aw y0 t * Ew y0 t))|
        = |(hw' g g' y0 (uw y0 t) - Q.eval (uw y0 t)) * (1 / Aw y0 t ^ 2 * Ew y0 t) +
            (hw g y0 (uw y0 t) - P (uw y0 t)) * (-(3 / 2) * y0 / Aw y0 t * Ew y0 t)| := by ring_nf
      _ ≤ |hw' g g' y0 (uw y0 t) - Q.eval (uw y0 t)| * |1 / Aw y0 t ^ 2 * Ew y0 t| +
            |hw g y0 (uw y0 t) - P (uw y0 t)| * |-(3 / 2) * y0 / Aw y0 t * Ew y0 t| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ δ * 1 + δ * (3 / 2) := by
          gcongr
          · rw [abs_sub_comm]; exact hQh
          · rw [abs_sub_comm]; exact hPh'
      _ ≤ ε := by simp only [δ]; linarith

end RiemannCurve
