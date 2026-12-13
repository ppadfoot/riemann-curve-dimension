import RiemannCurve.RealPrim
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Parameter derivatives of the weighted primitives

With `A = 1 + y t`, `u = t / A` and `E = A^{-3/2}` the weight is `w_y(t) = E`, and
`∂_y^n w_y(t) = c_n u^n E` with `c_n = ∏_{j<n} (-3/2 - j)`.  Put
`D_n(i,y,x) = ∫₀ˣ ∂_y^n w_y dF_i := ∂_y^n w_y(x) F_i(x) - ∫₀ˣ ∂_t ∂_y^n w_y(t) F_i(t) dt`.
Then `∂_y D_n = D_{n+1}` and `D_0 = F_{i,y}` on `[0,1]`. -/
noncomputable section
namespace RiemannCurve
open Set Complex MeasureTheory intervalIntegral Filter Topology
open scoped Real

/-- `c_n = ∏_{j<n} (-3/2 - j)`. -/
def cW : ℕ → ℝ
  | 0 => 1
  | n + 1 => cW n * (-(3 / 2) - n)

def Aw (y t : ℝ) : ℝ := 1 + y * t
def uw (y t : ℝ) : ℝ := t / Aw y t
def Ew (y t : ℝ) : ℝ := Aw y t ^ (-(3 / 2 : ℝ))

/-- `∂_y^n w_y(t)`. -/
def Wd (n : ℕ) (y t : ℝ) : ℝ := cW n * uw y t ^ n * Ew y t

/-- `∂_t ∂_y^n w_y(t)`. -/
def Vd (n : ℕ) (y t : ℝ) : ℝ :=
  cW n * ((n : ℝ) * uw y t ^ (n - 1) / Aw y t ^ 2 - 3 / 2 * uw y t ^ n * y / Aw y t) * Ew y t

/-- The region where `A > 0` comfortably. -/
def Reg : Set (ℝ × ℝ) := Ioo (-1 / 2) 2 ×ˢ Ioo (-1 / 4) (5 / 4)

theorem isOpen_Reg : IsOpen Reg := isOpen_Ioo.prod isOpen_Ioo

theorem Aw_pos {y t : ℝ} (h : (y, t) ∈ Reg) : 0 < Aw y t := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  unfold Aw
  rcases le_total 0 t with ht | ht <;> rcases le_total 0 y with hy | hy <;> nlinarith

theorem hasDerivAt_Aw_y {y t : ℝ} : HasDerivAt (fun y => Aw y t) t y := by
  unfold Aw; simpa using ((hasDerivAt_id y).mul_const t).const_add 1

theorem hasDerivAt_Aw_t {y t : ℝ} : HasDerivAt (fun t => Aw y t) y t := by
  unfold Aw; simpa using ((hasDerivAt_id t).const_mul y).const_add 1

theorem hasDerivAt_Ew_y {y t : ℝ} (hA : 0 < Aw y t) :
    HasDerivAt (fun y => Ew y t) (-(3 / 2) * uw y t * Ew y t) y := by
  refine (hasDerivAt_Aw_y.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hA.ne')).congr_deriv ?_
  unfold uw Ew; rw [Real.rpow_sub_one hA.ne']; field_simp

theorem hasDerivAt_uw_y {y t : ℝ} (hA : 0 < Aw y t) :
    HasDerivAt (fun y => uw y t) (-(uw y t ^ 2)) y := by
  refine ((hasDerivAt_const y t).div hasDerivAt_Aw_y hA.ne').congr_deriv ?_
  unfold uw; field_simp; ring

theorem hasDerivAt_Ew_t {y t : ℝ} (hA : 0 < Aw y t) :
    HasDerivAt (fun t => Ew y t) (-(3 / 2) * y / Aw y t * Ew y t) t := by
  refine (hasDerivAt_Aw_t.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hA.ne')).congr_deriv ?_
  unfold Ew; rw [Real.rpow_sub_one hA.ne']; field_simp

theorem hasDerivAt_uw_t {y t : ℝ} (hA : 0 < Aw y t) :
    HasDerivAt (fun t => uw y t) (1 / Aw y t ^ 2) t := by
  refine ((hasDerivAt_id t).div hasDerivAt_Aw_t hA.ne').congr_deriv ?_
  simp only [id]; unfold Aw; field_simp; ring

theorem hasDerivAt_Wd_y (n : ℕ) {y t : ℝ} (hA : 0 < Aw y t) :
    HasDerivAt (fun y => Wd n y t) (Wd (n + 1) y t) y := by
  have h := (((hasDerivAt_uw_y hA).pow n).const_mul (cW n)).mul (hasDerivAt_Ew_y hA)
  refine h.congr_deriv ?_
  simp only [Wd, cW, Pi.pow_apply]
  rcases n with _ | m
  · simp; ring
  · simp only [Nat.add_sub_cancel]; push_cast; ring

theorem hasDerivAt_Wd_t (n : ℕ) {y t : ℝ} (hA : 0 < Aw y t) :
    HasDerivAt (fun t => Wd n y t) (Vd n y t) t := by
  have h := (((hasDerivAt_uw_t hA).pow n).const_mul (cW n)).mul (hasDerivAt_Ew_t hA)
  refine h.congr_deriv ?_
  simp only [Vd, Pi.pow_apply]
  rcases n with _ | m
  · simp; ring
  · simp only [Nat.add_sub_cancel]; push_cast; field_simp; ring

theorem hasDerivAt_Vd_y (n : ℕ) {y t : ℝ} (hA : 0 < Aw y t) :
    HasDerivAt (fun y => Vd n y t) (Vd (n + 1) y t) y := by
  have hu := hasDerivAt_uw_y hA
  have hE := hasDerivAt_Ew_y hA
  have hAy := hasDerivAt_Aw_y (y := y) (t := t)
  have hAne := hA.ne'
  have hA' : 1 + y * t ≠ 0 := hAne
  rcases n with _ | m
  · have h := (((hasDerivAt_id y).const_mul (-(3 / 2 : ℝ))).div hAy hAne).mul hE
    have e : (fun y => Vd 0 y t) = fun y => (-(3 / 2 : ℝ)) * id y / Aw y t * Ew y t := by
      funext y; simp [Vd, cW]; ring
    rw [e]; refine h.congr_deriv ?_
    simp only [Vd, cW, id, uw, Aw, Pi.div_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, div_pow]
    push_cast; field_simp; ring
  · rcases m with _ | k
    · have h1 := ((hasDerivAt_const y (1 : ℝ)).div (hAy.pow 2) (pow_ne_zero 2 hAne))
      have h2 := (((hu.mul (hasDerivAt_id y)).const_mul (3 / 2 : ℝ)).div hAy hAne)
      have h := ((h1.sub h2).const_mul (cW 1)).mul hE
      have e : (fun y => Vd 1 y t) = fun y => cW 1 * (1 / Aw y t ^ 2 -
          3 / 2 * (uw y t * id y) / Aw y t) * Ew y t := by
        funext y; simp only [Vd, Nat.cast_one, Nat.sub_self, pow_zero, id, pow_one]; ring
      rw [e]; refine h.congr_deriv ?_
      simp only [Vd, cW, id, uw, Aw, Pi.div_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, div_pow]
      push_cast; field_simp; ring
    · have h1 := (((hu.pow (k + 1)).const_mul ((k + 2 : ℕ) : ℝ)).div (hAy.pow 2)
        (pow_ne_zero 2 hAne))
      have h2 := ((((hu.pow (k + 2)).mul (hasDerivAt_id y)).const_mul (3 / 2 : ℝ)).div hAy hAne)
      have h := ((h1.sub h2).const_mul (cW (k + 2))).mul hE
      have e : (fun y => Vd (k + 2) y t) = fun y => cW (k + 2) * (((k + 2 : ℕ) : ℝ) *
          uw y t ^ (k + 1) / Aw y t ^ 2 - 3 / 2 * (uw y t ^ (k + 2) * id y) / Aw y t) * Ew y t := by
        funext y; simp only [Vd, id]; rw [show k + 2 - 1 = k + 1 by omega]; ring
      rw [e]; refine h.congr_deriv ?_
      simp only [Vd, cW, id, uw, Aw, Pi.div_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, div_pow]
      rw [show k + 2 + 1 - 1 = k + 2 by omega, show k + 1 - 1 = k by omega]
      push_cast; field_simp; ring

theorem continuousOn_Vd (n : ℕ) : ContinuousOn (fun p : ℝ × ℝ => Vd n p.1 p.2) Reg := by
  intro p hp
  have hA := Aw_pos hp
  have cA : ContinuousAt (fun p : ℝ × ℝ => Aw p.1 p.2) p := by
    unfold Aw; fun_prop
  have cu : ContinuousAt (fun p : ℝ × ℝ => uw p.1 p.2) p := by
    unfold uw; exact continuous_snd.continuousAt.div cA hA.ne'
  have cE : ContinuousAt (fun p : ℝ × ℝ => Ew p.1 p.2) p := by
    unfold Ew; exact cA.rpow_const (Or.inl hA.ne')
  unfold Vd
  refine ContinuousAt.continuousWithinAt ?_
  refine (continuousAt_const.mul ?_).mul cE
  refine ((continuousAt_const.mul (cu.pow _)).div (cA.pow 2) (pow_ne_zero 2 hA.ne')).sub
    (((continuousAt_const.mul (cu.pow _)).mul continuous_fst.continuousAt).div cA hA.ne')

theorem continuousOn_Wd (n : ℕ) : ContinuousOn (fun p : ℝ × ℝ => Wd n p.1 p.2) Reg := by
  intro p hp
  have hA := Aw_pos hp
  have cA : ContinuousAt (fun p : ℝ × ℝ => Aw p.1 p.2) p := by
    unfold Aw; fun_prop
  have cu : ContinuousAt (fun p : ℝ × ℝ => uw p.1 p.2) p := by
    unfold uw; exact continuous_snd.continuousAt.div cA hA.ne'
  have cE : ContinuousAt (fun p : ℝ × ℝ => Ew p.1 p.2) p := by
    unfold Ew; exact cA.rpow_const (Or.inl hA.ne')
  exact ((continuousAt_const.mul (cu.pow _)).mul cE).continuousWithinAt

/-! ### The functionals `D_n` -/

/-- `∂_y^n F_{i,y}(x)` in integration by parts form. -/
def Dn (n : ℕ) (i : Ix) (y x : ℝ) : ℂ :=
  (Wd n y x : ℂ) * thetaPrim i x - ∫ s in (0 : ℝ)..x, (Vd n y s : ℂ) * thetaPrim i s

theorem continuous_thetaPrim_real (i : Ix) : Continuous (fun s : ℝ => thetaPrim i s) :=
  (continuousOn_thetaPrim i).comp_continuous continuous_ofReal (fun s => by simp [closedUHP])

/-- The compact parameter box. -/
def Box : Set (ℝ × ℝ) := Icc (-1 / 4) (7 / 4) ×ˢ Icc 0 1

theorem Box_sub_Reg : Box ⊆ Reg := by
  rintro ⟨y, t⟩ ⟨⟨h1, h2⟩, h3, h4⟩
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem isCompact_Box : IsCompact Box := isCompact_Icc.prod isCompact_Icc

theorem Vd_bound (n : ℕ) : ∃ B, ∀ p ∈ Box, |Vd n p.1 p.2| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Box.exists_bound_of_continuousOn ((continuousOn_Vd n).mono Box_sub_Reg)
  exact ⟨B, fun p hp => by simpa [Real.norm_eq_abs] using hB p hp⟩

theorem Wd_bound (n : ℕ) : ∃ B, ∀ p ∈ Box, |Wd n p.1 p.2| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Box.exists_bound_of_continuousOn ((continuousOn_Wd n).mono Box_sub_Reg)
  exact ⟨B, fun p hp => by simpa [Real.norm_eq_abs] using hB p hp⟩

theorem thetaPrim_bound (i : Ix) : ∃ B, ∀ s ∈ Icc (0 : ℝ) 1, ‖thetaPrim i s‖ ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_thetaPrim_real i).continuousOn (s := Icc (0 : ℝ) 1)
  exact ⟨B, hB⟩

theorem mem_Reg_of {y s : ℝ} (hy : y ∈ Ioo (-1 / 4 : ℝ) (7 / 4)) (hs : s ∈ Icc (0 : ℝ) 1) :
    (y, s) ∈ Reg := Box_sub_Reg ⟨⟨hy.1.le, hy.2.le⟩, hs⟩

theorem contOn_integrand (n : ℕ) (i : Ix) {y : ℝ} (hy : y ∈ Ioo (-1 / 4 : ℝ) (7 / 4)) :
    ContinuousOn (fun s : ℝ => (Vd n y s : ℂ) * thetaPrim i s) (Icc 0 1) :=
  (continuous_ofReal.comp_continuousOn ((continuousOn_Vd n).comp
    (continuous_const.prodMk continuous_id).continuousOn fun s hs => mem_Reg_of hy hs)).mul
    (continuous_thetaPrim_real i).continuousOn

theorem uIoc_sub {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : uIoc 0 x ⊆ Icc 0 1 := by
  rw [uIoc_of_le hx.1]; exact fun s hs => ⟨hs.1.le, hs.2.trans hx.2⟩

theorem uIcc_sub {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : uIcc 0 x ⊆ Icc 0 1 := by
  rw [uIcc_of_le hx.1]; exact fun s hs => ⟨hs.1, hs.2.trans hx.2⟩

/-- `∂_y D_n = D_{n+1}`. -/
theorem hasDerivAt_Dn (n : ℕ) (i : Ix) {y x : ℝ} (hy : y ∈ Ioo (-1 / 4 : ℝ) (7 / 4))
    (hx : x ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun y => Dn n i y x) (Dn (n + 1) i y x) y := by
  have h1 : HasDerivAt (fun y => (Wd n y x : ℂ) * thetaPrim i x)
      ((Wd (n + 1) y x : ℂ) * thetaPrim i x) y :=
    ((hasDerivAt_Wd_y n (Aw_pos (mem_Reg_of hy hx))).ofReal_comp).mul_const _
  obtain ⟨B, hB⟩ := Vd_bound (n + 1)
  obtain ⟨Bθ, hBθ⟩ := thetaPrim_bound i
  have h2 : HasDerivAt (fun y => ∫ s in (0 : ℝ)..x, (Vd n y s : ℂ) * thetaPrim i s)
      (∫ s in (0 : ℝ)..x, (Vd (n + 1) y s : ℂ) * thetaPrim i s) y := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (F := fun y s => (Vd n y s : ℂ) * thetaPrim i s)
      (F' := fun y s => (Vd (n + 1) y s : ℂ) * thetaPrim i s)
      (bound := fun _ => B * Bθ) (Ioo_mem_nhds hy.1 hy.2) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun y' hy' =>
        ((contOn_integrand n i hy').mono (uIoc_sub hx)).aestronglyMeasurable measurableSet_uIoc
    · exact ((contOn_integrand n i hy).mono (uIcc_sub hx)).intervalIntegrable
    · exact ((contOn_integrand (n + 1) i hy).mono (uIoc_sub hx)).aestronglyMeasurable
        measurableSet_uIoc
    · refine Eventually.of_forall fun s hs y' hy' => ?_
      have hs' := uIoc_sub hx hs
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hB (y', s) ⟨⟨hy'.1.le, hy'.2.le⟩, hs'⟩) (hBθ s hs') (norm_nonneg _)
        ((abs_nonneg _).trans (hB (y', s) ⟨⟨hy'.1.le, hy'.2.le⟩, hs'⟩))
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun s hs y' hy' => ?_
      exact ((hasDerivAt_Vd_y n (Aw_pos (mem_Reg_of hy' (uIoc_sub hx hs)))).ofReal_comp).mul_const _
  exact h1.sub h2

end RiemannCurve
