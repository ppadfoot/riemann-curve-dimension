import RiemannCurve.Weights
import RiemannCurve.States
import RiemannCurve.CriticalCore

/-! # Lemma 3.2: no nonzero real functional of `F_i` is constant on an interval -/
noncomputable section
namespace RiemannCurve
open Set Complex intervalIntegral
open scoped ComplexConjugate Real

theorem wPrim_param_zero (i : Ix) (z : ℂ) : wPrim i 0 z = thetaPrim i z := by
  have hw : wt 0 z = 1 := by simp [wt]
  have hQ : ∀ μ, termQ 0 μ z = 0 := by
    intro μ
    have hc : corrIntegrand 0 μ = fun _ => 0 := by funext ζ; simp [corrIntegrand, wt']
    simp [termQ, hc, wedgeIntegral]
  simp [wPrim, hw, hQ]

theorem Wd_zero_eq {y x : ℝ} (hA : 0 < Aw y x) : (Wd 0 y x : ℂ) = wt y x := by
  simp only [Wd, cW, pow_zero, one_mul, Ew, wt]
  rw [Complex.ofReal_cpow hA.le]; unfold Aw; push_cast; ring_nf

theorem Vd_zero_eq {y s : ℝ} (hA : 0 < Aw y s) : (Vd 0 y s : ℂ) = wt' y s := by
  have e : Vd 0 y s = -(3 / 2) * Aw y s ^ (-(5 / 2 : ℝ)) * y := by
    simp only [Vd, cW, Nat.cast_zero, zero_mul, zero_div, zero_sub, pow_zero, mul_one, one_mul, Ew]
    rw [show (-(5 / 2) : ℝ) = -(3 / 2) - 1 by norm_num, Real.rpow_sub_one hA.ne']
    field_simp
  rw [e, wt']; push_cast
  rw [Complex.ofReal_cpow hA.le]; unfold Aw; push_cast; ring_nf

theorem Dn_zero_eq (i : Ix) {y x : ℝ} (hy : Par y) (hx : x ∈ Icc (0 : ℝ) 1) :
    Dn 0 i y x = wPrim i y x := by
  have hA : ∀ s ∈ Icc (0 : ℝ) 1, 0 < Aw y s := fun s hs =>
    Aw_pos (mem_Reg_of ⟨by linarith [hy.1], by linarith [hy.2]⟩ hs)
  rw [Dn, wPrim_real i hy hx, Wd_zero_eq (hA x hx)]
  congr 1
  refine integral_congr fun s hs => ?_
  show (Vd 0 y s : ℂ) * thetaPrim i s = wt' y s * thetaPrim i s
  rw [Vd_zero_eq (hA s (uIcc_sub hx hs))]

/-- The orthogonal map of a state as a continuous `ℝ`-linear map. -/
def omapL (k : St) : ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := omap k, map_add' := omap_add k,
      map_smul' := fun c z => by simp only [Complex.real_smul, RingHom.id_apply, omap_real_mul] }

@[simp] theorem omapL_apply (k : St) (z : ℂ) : omapL k z = omap k z := rfl

theorem omap_surj (k : St) (w : ℂ) : ∃ z, omap k z = w := by
  refine ⟨if k.e then conj (opow (-k.r) * w) else opow (-k.r) * w, ?_⟩
  have h : opow k.r * opow (-k.r) = 1 := by rw [← opow_add, add_neg_cancel]; simp [opow]
  unfold omap; split_ifs
  · rw [conj_conj, ← mul_assoc, h, one_mul]
  · rw [← mul_assoc, h, one_mul]

theorem comp_omapL_ne_zero {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) (k : St) : L.comp (omapL k) ≠ 0 := by
  intro h; apply hL; ext w
  obtain ⟨z, rfl⟩ := omap_surj k w
  simpa using congrArg (fun T : ℂ →L[ℝ] ℝ => T z) h

theorem real_mul_apply (L : ℂ →L[ℝ] ℝ) (c : ℝ) (z : ℂ) : L ((c : ℂ) * z) = c * L z := by
  rw [← Complex.real_smul, L.map_smul, smul_eq_mul]

/-- Division by the weight: if a functional of `F_{j,y}` is constant on `[0,1]`, the same
functional of `F_j` vanishes there. -/
theorem fun_zero_of_weighted {L : ℂ →L[ℝ] ℝ} {j : Ix} {y : ℝ} (hy : Par y)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, L (wPrim j y x) = 0) : ∀ x ∈ Icc (0 : ℝ) 1, L (thetaPrim j x) = 0 := by
  set φ : ℝ → ℝ := fun s => L (thetaPrim j s)
  have hφ : Continuous φ := L.continuous.comp (continuous_thetaPrim_real j)
  have hy' : y ∈ Ioo (-1 / 4 : ℝ) (7 / 4) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  set Φ : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, Vd 0 y s * φ s
  set W : ℝ → ℝ := fun x => Wd 0 y x
  have hW : ∀ x ∈ Icc (0 : ℝ) 1, 0 < W x := by
    intro x hx; simp only [W, Wd, cW, pow_zero, one_mul, Ew]
    exact Real.rpow_pos_of_pos (Aw_pos (mem_Reg_of hy' hx)) _
  -- `W φ = Φ` on `[0,1]`
  have hrel : ∀ x ∈ Icc (0 : ℝ) 1, W x * φ x = Φ x := by
    intro x hx
    have e := h x hx
    rw [← Dn_zero_eq j hy hx, Dn, map_sub, real_mul_apply,
      ← ContinuousLinearMap.intervalIntegral_comp_comm] at e
    · have e2 : (∫ s in (0 : ℝ)..x, L ((Vd 0 y s : ℂ) * thetaPrim j s)) = Φ x := by
        refine integral_congr fun s _ => ?_
        simp only [real_mul_apply, φ]
      rw [e2] at e; simp only [W, φ]; linarith
    · exact ((contOn_integrand 0 j hy').mono (uIcc_sub hx)).intervalIntegrable
  -- the integrand is continuous near `[0,1]`
  have hcont : ∀ x ∈ Icc (0 : ℝ) 1, ContinuousAt (fun s => Vd 0 y s * φ s) x := by
    intro x hx
    have hR : (y, x) ∈ Reg := mem_Reg_of hy' hx
    have : ContinuousAt (fun s => Vd 0 y s) x :=
      ((continuousOn_Vd 0).continuousAt (isOpen_Reg.mem_nhds hR)).comp
        (continuous_const.prodMk continuous_id).continuousAt
    exact this.mul hφ.continuousAt
  have hcontOn : ContinuousOn (fun s => Vd 0 y s * φ s) (Icc (-1 / 8 : ℝ) (9 / 8)) := by
    intro s hs
    have hR : (y, s) ∈ Reg := ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, by linarith [hs.1],
      by linarith [hs.2]⟩
    have : ContinuousAt (fun s => Vd 0 y s) s :=
      ((continuousOn_Vd 0).continuousAt (isOpen_Reg.mem_nhds hR)).comp
        (continuous_const.prodMk continuous_id).continuousAt
    exact (this.mul hφ.continuousAt).continuousWithinAt
  have hΦ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt Φ (Vd 0 y x * φ x) x := by
    intro x hx
    refine integral_hasDerivAt_right ?_ ?_ (hcont x hx)
    · exact (hcontOn.mono (by
        rw [uIcc_of_le hx.1]; exact Icc_subset_Icc (by norm_num) (by linarith [hx.2]))).intervalIntegrable
    · exact (hcontOn.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hWd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt W (Vd 0 y x) x := fun x hx =>
    hasDerivAt_Wd_t 0 (Aw_pos (mem_Reg_of hy' hx))
  -- `Φ / W` is constant
  have hg : ∀ x ∈ Icc (0 : ℝ) 1, Φ x / W x = Φ 0 / W 0 := by
    refine constant_of_has_deriv_right_zero ?_ ?_
    · intro x hx
      exact ((hΦ x hx).continuousAt.div (hWd x hx).continuousAt (hW x hx).ne').continuousWithinAt
    · intro x hx
      have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
      have hd := (hΦ x hx').div (hWd x hx') (hW x hx').ne'
      have : (Vd 0 y x * φ x * W x - Φ x * Vd 0 y x) / W x ^ 2 = 0 := by
        rw [← hrel x hx']; ring
      rw [this] at hd
      exact hd.hasDerivWithinAt
  intro x hx
  have h0 : Φ 0 = 0 := by simp [Φ]
  have := hg x hx
  rw [h0, zero_div, div_eq_zero_iff] at this
  rcases this with h1 | h1
  · have := hrel x hx
    rw [h1] at this
    exact (mul_eq_zero.1 this).resolve_left (hW x hx).ne'
  · exact absurd h1 (hW x hx).ne'

/-- A vanishing functional of `F_j` on `[0,1]`. -/
def Zer (j : Ix) (L : ℂ →L[ℝ] ℝ) : Prop := ∀ t ∈ Icc (0 : ℝ) 1, L (thetaPrim j t) = 0

theorem fS_zero_state (j : Ix) (x : ℝ) : fS ⟨j, false, 0⟩ 0 x = thetaPrim j x := by
  simp [fS, omap, opow, wPrim_param_zero]

theorem mem_Icc_inv_add {a : ℕ} (ha : 1 ≤ a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / ((a : ℝ) + t) ∈ Icc (0 : ℝ) 1 := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  refine ⟨by have := ht.1; positivity, ?_⟩
  rw [div_le_one (by linarith [ht.1])]; linarith [ht.1]

theorem par_zero : Par 0 := ⟨le_rfl, zero_le_one⟩

/-- Propagation along one digit. -/
theorem Zer.next {j : Ix} {L : ℂ →L[ℝ] ℝ} (hL : Zer j L) {a : ℕ} (ha : 1 ≤ a) :
    Zer (jIdx j a) (L.comp (omapL (step a ⟨j, false, 0⟩))) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hpos : 0 < ((a : ℝ) + 0) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hy : Par (1 / ((a : ℝ) + 0)) := par_inv ha par_zero
  refine fun_zero_of_weighted (L := L.comp (omapL (step a ⟨j, false, 0⟩))) hy ?_
  intro t ht
  have e := fS_digit ⟨j, false, 0⟩ ha par_zero ht
  rw [fS_zero_state, fS_zero_state] at e
  have h1 := hL _ (mem_Icc_inv_add ha ht)
  have h0 := hL (1 / (a : ℝ)) (by
    have := mem_Icc_inv_add ha (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    simpa using this)
  rw [e, map_add, h0, zero_add, real_mul_apply] at h1
  have := (mul_eq_zero.1 h1).resolve_left hpos.ne'
  simp only [fS] at this
  exact this

theorem Zer.ne_zero_next {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) (a : ℕ) (j : Ix) :
    L.comp (omapL (step a ⟨j, false, 0⟩)) ≠ 0 := comp_omapL_ne_zero hL _

theorem omega_sq : omega ^ 2 = I := by
  rw [omega, ← Complex.exp_nat_mul]; push_cast
  rw [show (2 : ℂ) * (π * I / 4) = (π / 2) * I by ring, Complex.exp_mul_I]
  simp

/-- Two vanishing functionals related by a non-real rotation force `F = 0`. -/
theorem eq_zero_of_two {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) {c F : ℂ} (hc : c.im ≠ 0)
    (h1 : L F = 0) (h2 : L (c * F) = 0) : F = 0 := by
  by_contra hF
  apply hL; ext w
  set v := w / F
  have hw : w = v * F := by simp [v, div_mul_cancel₀ _ hF]
  set tt := v.im / c.im
  set ss := v.re - tt * c.re
  have hv : v = (ss : ℂ) + (tt : ℂ) * c := by
    apply Complex.ext <;> simp [ss, tt] <;> field_simp <;> ring
  rw [hw, hv, add_mul, map_add, real_mul_apply, mul_assoc, real_mul_apply, h1, h2]
  simp

/-- `Re F_4(1) = 1`. -/
theorem re_thetaPrim_four_one : (thetaPrim .four 1).re = 1 := by
  have hs : Summable (fun n : ℤ => sgn .four n * expPrim (mu .four n) 1) :=
    Summable.of_norm_bounded (summable_maj 1) (fun n => norm_term_le_maj .four n (by simp) (by simp))
  rw [thetaPrim, Complex.re_tsum hs]
  have hterm : ∀ n : ℤ, (sgn .four n * expPrim (mu .four n) 1).re = if n = 0 then 1 else 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [sgn, mu, expPrim]
    · rw [if_neg hn]
      have hmu : mu .four n ≠ 0 := fun h => hn (mu_eq_zero .four n h)
      simp only [expPrim, hmu, if_false]
      have hreal : ∃ r : ℝ, cexp (π * I * (mu .four n : ℂ) * 1) = r := by
        refine ⟨Real.cos (π * mu .four n), ?_⟩
        rw [mul_one, show (π : ℂ) * I * (mu .four n : ℂ) = ((π * mu .four n : ℝ) : ℂ) * I by
          push_cast; ring, Complex.exp_mul_I]
        have : Real.sin (π * mu .four n) = 0 := by
          simp only [mu]
          rw [show π * ((n : ℝ) ^ 2) = ((n ^ 2 : ℤ) : ℝ) * π by push_cast; ring]
          exact Real.sin_int_mul_pi _
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, this]; simp
      obtain ⟨r, hr⟩ := hreal
      have hsg : ∃ σ : ℝ, sgn .four n = σ := ⟨(-1) ^ n, by simp [sgn]⟩
      obtain ⟨σ, hσ⟩ := hsg
      rw [hr, hσ]
      have : ((σ : ℂ) * ((r - 1) / (π * I * (mu .four n : ℂ)))) =
          ((σ * (r - 1) / (π * mu .four n) : ℝ) : ℂ) * (-I) := by
        have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
        have hm : (mu .four n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hmu
        push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
      rw [this, Complex.re_ofReal_mul]; simp
  simp_rw [hterm]
  rw [tsum_ite_eq]

theorem thetaPrim_four_one_ne : thetaPrim .four 1 ≠ 0 := by
  intro h; have := re_thetaPrim_four_one; rw [h] at this; simp at this

/-- From index 4 the word `(1,2)` rotates the functional by `ω^{-1}`. -/
theorem Zer.four_false {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) (h : Zer .four L) : False := by
  have h1 := h.next (a := 1) le_rfl
  have hj1 : jIdx .four 1 = .two := rfl
  rw [hj1] at h1
  have h2 := h1.next (a := 2) one_le_two
  have hj2 : jIdx .two 2 = .four := rfl
  rw [hj2] at h2
  set c : ℂ := -opow 3
  have hcomp : ∀ z : ℂ, (L.comp (omapL (step 1 ⟨.four, false, 0⟩))).comp
      (omapL (step 2 ⟨.two, false, 0⟩)) z = L (c * z) := by
    intro z
    simp only [ContinuousLinearMap.comp_apply, omapL_apply, omap, step, uexp]
    simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false, zero_add, map_mul, conj_conj,
      conj_opow]
    congr 1
    have h4 : opow 4 = -1 := by
      rw [show (4 : ZMod 8) = ((4 : ℕ) : ZMod 8) by norm_num, opow_natCast,
        show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, omega_sq, Complex.I_sq]
    rw [if_neg (show Ix.two ≠ Ix.four by decide), sub_zero,
      show (5 : ZMod 8) - ((1 : ℕ) : ZMod 8) = 4 by decide, h4, show -(5 : ZMod 8) = 3 by decide]
    simp only [c]; ring
  have hc : c.im ≠ 0 := by
    intro hc0
    have hsq : c ^ 2 = -I := by
      have e : c ^ 2 = (omega ^ 2) ^ 3 := by
        simp only [c, show (3 : ZMod 8) = ((3 : ℕ) : ZMod 8) by norm_num, opow_natCast]; ring
      rw [e, omega_sq, pow_succ, pow_two, Complex.I_mul_I]; ring
    have : (c ^ 2).im = 0 := by
      rw [pow_two, Complex.mul_im, hc0]; ring
    rw [hsq] at this; simp at this
  have hF : ∀ t ∈ Icc (0 : ℝ) 1, thetaPrim .four t = 0 := by
    intro t ht
    refine eq_zero_of_two hL hc (h t ht) ?_
    rw [← hcomp]; exact h2 t ht
  exact thetaPrim_four_one_ne (by simpa using hF 1 ⟨zero_le_one, le_rfl⟩)

/-- Every index leads to index 4. -/
theorem Zer.false {j : Ix} {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) (h : Zer j L) : False := by
  cases j
  · exact Zer.four_false (Zer.ne_zero_next hL 2 .two) (h.next (a := 2) one_le_two)
  · exact Zer.four_false (Zer.ne_zero_next hL 1 .three) (h.next (a := 1) le_rfl)
  · exact Zer.four_false hL h

theorem exists_cyl_sub {α β : ℝ} (h0 : 0 ≤ α) (hαβ : α < β) (h1 : β ≤ 1) :
    ∃ u, Digits u ∧ Cyl u ⊆ Icc α β := by
  obtain ⟨x, hirr, hx1, hx2⟩ := exists_irrational_btwn hαβ
  have hI : Irr x := ⟨⟨by linarith, by linarith⟩, hirr⟩
  set m := min (x - α) (β - x)
  have hm : 0 < m := lt_min (by linarith) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / m)
  refine ⟨wordOf n x, digits_wordOf n hI, fun y hy => ?_⟩
  have hd := digits_wordOf n hI
  have e1 := dist_le_clen hd zero_le_one hy (mem_cyl_wordOf n hI)
  have e2 := clen_le_inv hd zero_le_one le_rfl
  rw [length_wordOf] at e2
  have e3 : 2 / ((n : ℝ) + 1) < m := by
    rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hm] at hn; nlinarith
  have := abs_le.1 (e1.trans (e2.trans e3.le))
  have hm1 : m ≤ x - α := min_le_left _ _
  have hm2 : m ≤ β - x := min_le_right _ _
  constructor <;> linarith [this.1, this.2]

theorem scaleW_pos {u : List ℕ} (hd : Digits u) : 0 < scaleW u 0 := by
  rw [scaleW_eq hd le_rfl]
  have : (1 : ℝ) ≤ mQ u := by exact_mod_cast mQ_pos hd
  exact Real.rpow_pos_of_pos (by simp only [mul_zero, add_zero]; linarith) _

/-- **Lemma 3.2.** No nonzero real linear functional of `F_i` is constant on a nondegenerate
subinterval of `[0,1]`. -/
theorem lemma_nonconstant (i : Ix) {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) {α β : ℝ} (h0 : 0 ≤ α)
    (hαβ : α < β) (h1 : β ≤ 1) : ¬ ∀ x ∈ Icc α β, L (thetaPrim i x) = L (thetaPrim i α) := by
  intro hc
  obtain ⟨u, hd, hsub⟩ := exists_cyl_sub h0 hαβ h1
  set k : St := kW u ⟨i, false, 0⟩
  have hk : Zer k.i (L.comp (omapL k)) := by
    refine fun_zero_of_weighted (L := L.comp (omapL k)) (parW_par hd par_zero) ?_
    intro t ht
    have e := fS_word u hd ⟨i, false, 0⟩ par_zero ht
    rw [fS_zero_state, fS_zero_state] at e
    have h1 := hc _ (hsub ⟨t, ht, rfl⟩)
    have h2 := hc _ (hsub ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
    rw [e, map_add, real_mul_apply, ← h2] at h1
    have := (mul_eq_zero.1 (by linarith : scaleW u 0 * L (fS k (parW u 0) t) = 0)).resolve_left
      (scaleW_pos hd).ne'
    simpa [fS] using this
  exact Zer.false (comp_omapL_ne_zero hL k) hk

end RiemannCurve
