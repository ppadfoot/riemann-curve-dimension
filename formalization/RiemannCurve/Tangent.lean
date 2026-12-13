import RiemannCurve.FiniteOrder2
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Lemma 3.3: coincidences have distinct parameter derivatives (preparation)

For `x ∈ [0,1]` put `D_m(y,z) = L(∂_y^m F_{i,y}(z)) - L(∂_y^m F_{i,y}(x))`.  With
`c = c_{l-1} u^{l-1}` one has the key cancellation
`D_{l-1}(y,z) - c(y,z) D_0(y,z) = -∫_x^z ∂_t c(y,t) D_0(y,t) dt`. -/
noncomputable section
namespace RiemannCurve
open Set Complex intervalIntegral Filter Topology MeasureTheory

/-- Integration by parts for the Stieltjes functional `Λ`. -/
theorem Lam_mul {φ w w' c c' : ℝ → ℝ} {x z : ℝ}
    (hc : ∀ t ∈ Ioo (min x z) (max x z), HasDerivAt c (c' t) t) (hcc : ContinuousOn c (uIcc x z))
    (hc' : ContinuousOn c' (uIcc x z)) (hwc : ContinuousOn w (uIcc x z))
    (hw'c : ContinuousOn w' (uIcc x z)) (hφ : ContinuousOn φ (uIcc x z)) :
    Lam φ (fun t => c t * w t) (fun t => c' t * w t + c t * w' t) x z - c z * Lam φ w w' x z =
      -∫ t in x..z, c' t * Lam φ w w' x t := by
  set I : ℝ → ℝ := fun t => ∫ s in x..t, w' s * φ s
  have hwφ : ContinuousOn (fun s => w' s * φ s) (uIcc x z) := hw'c.mul hφ
  have hIc : ContinuousOn I (uIcc x z) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := x) (b := z)
      (f := fun s => w' s * φ s) (hwφ.integrableOn_compact isCompact_uIcc)
    exact this
  have hI : ∀ t ∈ Ioo (min x z) (max x z), HasDerivAt I (w' t * φ t) t := by
    intro t ht
    have hto : uIcc x z ∈ 𝓝 t := by
      rw [uIcc]; exact Icc_mem_nhds ht.1 ht.2
    refine integral_hasDerivAt_right ?_ ?_ ?_
    · exact (hwφ.mono (uIcc_subset_uIcc_left (Ioo_subset_Icc_self ht))).intervalIntegrable
    · exact (hwφ.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    · exact hwφ.continuousAt hto
  have hint : ∀ {f : ℝ → ℝ}, ContinuousOn f (uIcc x z) → IntervalIntegrable f volume x z :=
    fun h => h.intervalIntegrable
  -- `∫ c' I = c I | - ∫ c w' φ`
  have hJ3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hIc hcc hI hc
    (hint hwφ) (hint hc')
  -- `∫ c' = c z - c x`
  have hJc := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun _ => (1 : ℝ)) (u' := fun _ => 0) continuousOn_const hcc
    (fun t _ => hasDerivAt_const t 1) hc intervalIntegrable_const (hint hc')
  simp only [one_mul, zero_mul] at hJc
  have hIx : I x = 0 := by simp [I]
  unfold Lam
  have e1 : ∫ t in x..z, (c' t * w t + c t * w' t) * φ t =
      (∫ t in x..z, c' t * w t * φ t) + ∫ t in x..z, c t * (w' t * φ t) := by
    rw [← intervalIntegral.integral_add]
    · congr 1; funext t; ring
    · exact hint ((hc'.mul hwc).mul hφ)
    · exact hint (hcc.mul hwφ)
  have e2 : ∫ t in x..z, c' t * (w t * φ t - w x * φ x - I t) =
      (∫ t in x..z, c' t * w t * φ t) - (w x * φ x) * (∫ t in x..z, c' t) -
        ∫ t in x..z, I t * c' t := by
    have i1 : IntervalIntegrable (fun t => c' t * w t * φ t) volume x z := hint ((hc'.mul hwc).mul hφ)
    have i2 : IntervalIntegrable (fun t => w x * φ x * c' t) volume x z :=
      hint (continuousOn_const.mul hc')
    have i3 : IntervalIntegrable (fun t => I t * c' t) volume x z := hint (hIc.mul hc')
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 i2,
      ← intervalIntegral.integral_sub (i1.sub i2) i3]
    congr 1; funext t; ring
  have e3 : ∫ t in x..z, w' t * φ t * c t = ∫ t in x..z, c t * (w' t * φ t) := by
    congr 1; funext t; ring
  rw [e1, e2, hJ3, hJc, hIx, e3]
  simp only [I, intervalIntegral.integral_zero, mul_zero, sub_zero]
  ring

/-! ### The coincidence functions -/

section Coinc
variable (i : Ix) (L : ℂ →L[ℝ] ℝ) (x : ℝ)

/-- `D_m(y,z) = L(D_m(i,y,z)) - L(D_m(i,y,x))`. -/
def dd (m : ℕ) (y z : ℝ) : ℝ := L (Dn m i y z) - L (Dn m i y x)

/-- `c_k u^k`, with its partial derivatives in `t` and `y`. -/
def cc (k : ℕ) (y t : ℝ) : ℝ := cW k * uw y t ^ k
def ct (k : ℕ) (y t : ℝ) : ℝ := cW k * (k * uw y t ^ (k - 1) * (1 / Aw y t ^ 2))
def cy (k : ℕ) (y t : ℝ) : ℝ := cW k * (k * uw y t ^ (k - 1) * (-(uw y t ^ 2)))

variable {i L x}

theorem hasDerivAt_cc_t (k : ℕ) {y t : ℝ} (hA : 0 < Aw y t) :
    HasDerivAt (fun t => cc k y t) (ct k y t) t :=
  ((hasDerivAt_uw_t hA).pow k).const_mul (cW k)

theorem hasDerivAt_cc_y (k : ℕ) {y t : ℝ} (hA : 0 < Aw y t) :
    HasDerivAt (fun y => cc k y t) (cy k y t) y :=
  ((hasDerivAt_uw_y hA).pow k).const_mul (cW k)

theorem Wd_eq_cc (k : ℕ) (y t : ℝ) : Wd k y t = cc k y t * Wd 0 y t := by
  simp only [Wd, cc, pow_zero, mul_one]; rw [show cW 0 = 1 from rfl]; ring

theorem Vd_eq_cc (k : ℕ) {y t : ℝ} (hA : 0 < Aw y t) :
    Vd k y t = ct k y t * Wd 0 y t + cc k y t * Vd 0 y t := by
  have h1 := hasDerivAt_Wd_t k hA
  have h2 := (hasDerivAt_cc_t k hA).mul (hasDerivAt_Wd_t 0 hA)
  have hf : (fun t => Wd k y t) = fun t => cc k y t * Wd 0 y t := funext (Wd_eq_cc k y)
  rw [hf] at h1
  exact h1.unique h2

theorem contOn_t {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) Reg) {y : ℝ}
    (hy : y ∈ Ioo (-1 / 4 : ℝ) (7 / 4)) : ContinuousOn (fun t => f y t) (Icc 0 1) := by
  have h := hf.comp (continuous_const.prodMk continuous_id :
    Continuous fun t : ℝ => (y, t)).continuousOn (fun s hs => mem_Reg_of hy hs)
  simpa only [Function.comp_def] using h

theorem continuousOn_cc (k : ℕ) : ContinuousOn (fun p : ℝ × ℝ => cc k p.1 p.2) Reg := by
  intro p hp
  have hA := Aw_pos hp
  have cA : ContinuousAt (fun p : ℝ × ℝ => Aw p.1 p.2) p := by unfold Aw; fun_prop
  have cu : ContinuousAt (fun p : ℝ × ℝ => uw p.1 p.2) p := by
    unfold uw; exact continuous_snd.continuousAt.div cA hA.ne'
  exact (continuousAt_const.mul (cu.pow k)).continuousWithinAt

theorem continuousOn_ct (k : ℕ) : ContinuousOn (fun p : ℝ × ℝ => ct k p.1 p.2) Reg := by
  intro p hp
  have hA := Aw_pos hp
  have cA : ContinuousAt (fun p : ℝ × ℝ => Aw p.1 p.2) p := by unfold Aw; fun_prop
  have cu : ContinuousAt (fun p : ℝ × ℝ => uw p.1 p.2) p := by
    unfold uw; exact continuous_snd.continuousAt.div cA hA.ne'
  exact (continuousAt_const.mul ((continuousAt_const.mul (cu.pow _)).mul
    (continuousAt_const.div (cA.pow 2) (pow_ne_zero 2 hA.ne')))).continuousWithinAt

theorem continuousOn_cy (k : ℕ) : ContinuousOn (fun p : ℝ × ℝ => cy k p.1 p.2) Reg := by
  intro p hp
  have hA := Aw_pos hp
  have cA : ContinuousAt (fun p : ℝ × ℝ => Aw p.1 p.2) p := by unfold Aw; fun_prop
  have cu : ContinuousAt (fun p : ℝ × ℝ => uw p.1 p.2) p := by
    unfold uw; exact continuous_snd.continuousAt.div cA hA.ne'
  exact (continuousAt_const.mul ((continuousAt_const.mul (cu.pow _)).mul
    (cu.pow 2).neg)).continuousWithinAt

/-- The key cancellation: `D_k - c_k D_0 = -∫_x^z ∂_t c_k D_0`. -/
theorem dd_cancel (k : ℕ) {y z : ℝ} (hy : y ∈ Ioo (-1 / 4 : ℝ) (7 / 4)) (hx : x ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (0 : ℝ) 1) :
    dd i L x k y z - cc k y z * dd i L x 0 y z = -∫ t in x..z, ct k y t * dd i L x 0 y t := by
  have hsub : uIcc x z ⊆ Icc 0 1 := uIcc_subset_Icc hx hz
  set φ : ℝ → ℝ := fun s => L (thetaPrim i s)
  have hφ : Continuous φ := L.continuous.comp (continuous_thetaPrim_real i)
  have hA : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Aw y t := fun t ht => Aw_pos (mem_Reg_of hy ht)
  have key := Lam_mul (φ := φ) (w := Wd 0 y) (w' := Vd 0 y) (c := cc k y) (c' := ct k y) (x := x)
    (z := z) (fun t ht => hasDerivAt_cc_t k (hA t (hsub (Ioo_subset_Icc_self ht))))
    ((contOn_t (continuousOn_cc k) hy).mono hsub) ((contOn_t (continuousOn_ct k) hy).mono hsub)
    ((contOn_t (continuousOn_Wd 0) hy).mono hsub) ((contOn_t (continuousOn_Vd 0) hy).mono hsub)
    hφ.continuousOn
  have e1 : (fun t => cc k y t * Wd 0 y t) = Wd k y := funext fun t => (Wd_eq_cc k y t).symm
  rw [e1] at key
  have e2 : Lam φ (Wd k y) (fun t => ct k y t * Wd 0 y t + cc k y t * Vd 0 y t) x z =
      Lam φ (Wd k y) (Vd k y) x z := by
    unfold Lam; congr 1
    refine integral_congr fun t ht => ?_
    simp only; rw [Vd_eq_cc k (hA t (hsub ht))]
  rw [e2] at key
  unfold dd
  rw [L_Dn_sub L k i hy hx hz, L_Dn_sub L 0 i hy hx hz, key]
  congr 1
  refine integral_congr fun t ht => ?_
  show ct k y t * Lam φ (Wd 0 y) (Vd 0 y) x t = ct k y t * (L (Dn 0 i y t) - L (Dn 0 i y x))
  rw [L_Dn_sub L 0 i hy hx (hsub ht)]

theorem hasDerivAt_LDn (m : ℕ) {y t : ℝ} (hy : y ∈ Ioo (-1 / 4 : ℝ) (7 / 4)) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun y => L (Dn m i y t)) (L (Dn (m + 1) i y t)) y := by
  exact L.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_Dn m i hy ht)

theorem hasDerivAt_dd (m : ℕ) {y z : ℝ} (hy : y ∈ Ioo (-1 / 4 : ℝ) (7 / 4)) (hx : x ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun y => dd i L x m y z) (dd i L x (m + 1) y z) y :=
  (hasDerivAt_LDn m hy hz).sub (hasDerivAt_LDn m hy hx)

end Coinc

/-! ### Joint continuity -/

/-- A globally continuous version of `∂_t ∂_y^m w`. -/
def Vc (m : ℕ) (y s : ℝ) : ℝ := Vd m (max (-1 / 8) (min (13 / 8) y)) (max 0 (min 1 s))

theorem continuous_Vc (m : ℕ) : Continuous (fun p : ℝ × ℝ => Vc m p.1 p.2) := by
  have h := (continuousOn_Vd m).comp_continuous
    (show Continuous fun p : ℝ × ℝ => (max (-1 / 8) (min (13 / 8) p.1), max 0 (min 1 p.2)) by
      fun_prop)
    (fun p => by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      · exact lt_of_le_of_lt (max_le (by norm_num) (min_le_left _ _)) (by norm_num)
      · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      · exact lt_of_le_of_lt (max_le (by norm_num) (min_le_left _ _)) (by norm_num))
  simpa only [Function.comp_def, Vc] using h

theorem Vc_eq (m : ℕ) {y s : ℝ} (hy : y ∈ Icc (-1 / 8 : ℝ) (13 / 8)) (hs : s ∈ Icc (0 : ℝ) 1) :
    Vc m y s = Vd m y s := by
  unfold Vc
  rw [min_eq_right hy.2, max_eq_right hy.1, min_eq_right hs.2, max_eq_right hs.1]

def Ybox : Set ℝ := Icc (-1 / 8) (13 / 8)

theorem Ybox_sub {y : ℝ} (hy : y ∈ Ybox) : y ∈ Ioo (-1 / 4 : ℝ) (7 / 4) :=
  ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem contOn_LDn (L : ℂ →L[ℝ] ℝ) (m : ℕ) (i : Ix) :
    ContinuousOn (fun p : ℝ × ℝ => L (Dn m i p.1 p.2)) (Ybox ×ˢ Icc 0 1) := by
  set φ : ℝ → ℝ := fun s => L (thetaPrim i s)
  have hφ : Continuous φ := L.continuous.comp (continuous_thetaPrim_real i)
  have hI : Continuous fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..p.2, Vc m p.1 s * φ s :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (f := fun y s => Vc m y s * φ s)
      (by
        have : Continuous fun p : ℝ × ℝ => Vc m p.1 p.2 * φ p.2 :=
          (continuous_Vc m).mul (hφ.comp continuous_snd)
        exact this)
  have hW : ContinuousOn (fun p : ℝ × ℝ => Wd m p.1 p.2 * φ p.2) (Ybox ×ˢ Icc 0 1) :=
    ((continuousOn_Wd m).mono fun p hp => mem_Reg_of (Ybox_sub hp.1) hp.2).mul
      (hφ.comp continuous_snd).continuousOn
  refine (hW.sub hI.continuousOn).congr fun p hp => ?_
  show L (Dn m i p.1 p.2) = Wd m p.1 p.2 * φ p.2 - ∫ s in (0 : ℝ)..p.2, Vc m p.1 s * φ s
  rw [L_Dn L m i (Ybox_sub hp.1) hp.2]
  congr 1
  refine integral_congr fun s hs => ?_
  simp only [φ]; rw [Vc_eq m hp.1 (uIcc_sub hp.2 hs)]

theorem contOn_dd (L : ℂ →L[ℝ] ℝ) (m : ℕ) (i : Ix) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun p : ℝ × ℝ => dd i L x m p.1 p.2) (Ybox ×ˢ Icc 0 1) := by
  unfold dd
  refine (contOn_LDn L m i).sub ?_
  have h := (contOn_LDn L m i).comp (continuous_fst.prodMk continuous_const :
    Continuous fun p : ℝ × ℝ => (p.1, x)).continuousOn
    (fun (p : ℝ × ℝ) (hp : p ∈ Ybox ×ˢ Icc (0 : ℝ) 1) => (⟨hp.1, hx⟩ : (p.1, x) ∈ Ybox ×ˢ Icc (0 : ℝ) 1))
  simpa only [Function.comp_def] using h

/-! ### The chart around a coincidence of finite order -/

section Chart
variable (i : Ix) (L : ℂ →L[ℝ] ℝ) (x : ℝ)

/-- `B = D_k - c_k D_0`. -/
def Bf (k : ℕ) (y z : ℝ) : ℝ := dd i L x k y z - cc k y z * dd i L x 0 y z

def Bf' (k : ℕ) (y z : ℝ) : ℝ :=
  dd i L x (k + 1) y z - cy k y z * dd i L x 0 y z - cc k y z * dd i L x 1 y z

/-- Coincidences of order exactly `k+1`. -/
def Cls (k : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ (∀ m ≤ k, dd i L x m p.1 p.2 = 0) ∧
    dd i L x (k + 1) p.1 p.2 ≠ 0}

variable {i L x}

theorem hasDerivAt_Bf (k : ℕ) {y z : ℝ} (hy : y ∈ Ioo (-1 / 4 : ℝ) (7 / 4)) (hx : x ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun y => Bf i L x k y z) (Bf' i L x k y z) y := by
  have hA : 0 < Aw y z := Aw_pos (mem_Reg_of hy hz)
  refine ((hasDerivAt_dd k hy hx hz).sub ((hasDerivAt_cc_y k hA).mul
    (hasDerivAt_dd 0 hy hx hz))).congr_deriv ?_
  unfold Bf'; ring

theorem YI_sub_Reg {p : ℝ × ℝ} (hp : p ∈ Ybox ×ˢ Icc (0 : ℝ) 1) : p ∈ Reg :=
  mem_Reg_of (Ybox_sub hp.1) hp.2

theorem contOn_Bf' (k : ℕ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun p : ℝ × ℝ => Bf' i L x k p.1 p.2) (Ybox ×ˢ Icc 0 1) := by
  unfold Bf'
  exact ((contOn_dd L (k + 1) i hx).sub (((continuousOn_cy k).mono fun p hp => YI_sub_Reg hp).mul
    (contOn_dd L 0 i hx))).sub (((continuousOn_cc k).mono fun p hp => YI_sub_Reg hp).mul
    (contOn_dd L 1 i hx))

theorem Bf_eq (k : ℕ) {y z : ℝ} (hy : y ∈ Ioo (-1 / 4 : ℝ) (7 / 4)) (hx : x ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (0 : ℝ) 1) : Bf i L x k y z = -∫ t in x..z, ct k y t * dd i L x 0 y t :=
  dd_cancel k hy hx hz

theorem contOn_ct_dd (k : ℕ) {y : ℝ} (hy : y ∈ Ybox) (hx : x ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun t => ct k y t * dd i L x 0 y t) (Icc 0 1) := by
  refine (contOn_t (continuousOn_ct k) (Ybox_sub hy)).mul ?_
  have h := (contOn_dd L 0 i hx).comp (continuous_const.prodMk continuous_id :
    Continuous fun t : ℝ => (y, t)).continuousOn
    (fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) => (⟨hy, ht⟩ : (y, t) ∈ Ybox ×ˢ Icc (0 : ℝ) 1))
  simpa only [Function.comp_def] using h

theorem Bf_sub (k : ℕ) {y z z' : ℝ} (hy : y ∈ Ybox) (hx : x ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (0 : ℝ) 1) (hz' : z' ∈ Icc (0 : ℝ) 1) :
    Bf i L x k y z' - Bf i L x k y z = -∫ t in z..z', ct k y t * dd i L x 0 y t := by
  rw [Bf_eq k (Ybox_sub hy) hx hz', Bf_eq k (Ybox_sub hy) hx hz]
  have hc := contOn_ct_dd (i := i) (L := L) k hy hx
  rw [← intervalIntegral.integral_interval_sub_left
    ((hc.mono (uIcc_subset_Icc hx hz')).intervalIntegrable)
    ((hc.mono (uIcc_subset_Icc hx hz)).intervalIntegrable)]
  ring

/-- **The chart.** Near a coincidence of order `k+1 ≥ 2`, the coincidences of that order have a
null set of parameters. -/
theorem chart {k : ℕ} (hk : 1 ≤ k) (hx : x ∈ Icc (0 : ℝ) 1) {p0 : ℝ × ℝ} (hp0 : p0 ∈ Cls i L x k) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p0 ∈ U ∧ volume (Prod.fst '' (Cls i L x k ∩ U)) = 0 := by
  obtain ⟨hy0, hz0, hvan, hne⟩ := hp0
  have hd0 : dd i L x 0 p0.1 p0.2 = 0 := hvan 0 (Nat.zero_le _)
  have hd1 : dd i L x 1 p0.1 p0.2 = 0 := hvan 1 hk
  have hB0 : Bf' i L x k p0.1 p0.2 = dd i L x (k + 1) p0.1 p0.2 := by
    unfold Bf'; rw [hd0, hd1]; ring
  set κ := |Bf' i L x k p0.1 p0.2| / 2
  have hκ : 0 < κ := by have := abs_pos.2 (hB0 ▸ hne); positivity
  have hp0Y : p0 ∈ Ybox ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨by linarith [hy0.1], by linarith [hy0.2]⟩, hz0⟩
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.1 (contOn_Bf' (i := i) (L := L) k hx p0 hp0Y)
    κ hκ
  set ρ := min δ (1 / 8)
  have hρ : 0 < ρ := lt_min hδ (by norm_num)
  -- bound on `∂_t c`
  obtain ⟨Kc, hKc⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((continuousOn_ct k).mono fun p hp => YI_sub_Reg (show p ∈ Ybox ×ˢ Icc (0 : ℝ) 1 from hp))
  set K := |Kc| + 1
  have hK : 0 < K := by positivity
  have hKb : ∀ y ∈ Ybox, ∀ t ∈ Icc (0 : ℝ) 1, |ct k y t| ≤ K := by
    intro y hy t ht
    have := hKc (y, t) ⟨hy, ht⟩
    rw [Real.norm_eq_abs] at this
    simp only [K]; linarith [le_abs_self Kc]
  set U : Set (ℝ × ℝ) := Metric.ball p0 ρ
  refine ⟨U, Metric.isOpen_ball, Metric.mem_ball_self hρ, ?_⟩
  set S := Cls i L x k ∩ U
  have hmemU : ∀ q ∈ U, |q.1 - p0.1| < ρ ∧ |q.2 - p0.2| < ρ := by
    intro q hq
    have := hq; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at this
    exact this
  have hYbox : ∀ y, |y - p0.1| < ρ → y ∈ Ybox := by
    intro y hy
    have : |y - p0.1| < 1 / 8 := hy.trans_le (min_le_right _ _)
    rw [abs_lt] at this
    exact ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
  -- monotonicity in `y`
  have hmvt : ∀ y y' z, z ∈ Icc (0 : ℝ) 1 → |z - p0.2| < ρ → |y - p0.1| < ρ → |y' - p0.1| < ρ →
      κ * |y' - y| ≤ |Bf i L x k y' z - Bf i L x k y z| := by
    intro y y' z hz hzr hyr hy'r
    have hder : ∀ ξ, |ξ - p0.1| < ρ → κ < |Bf' i L x k ξ z| := by
      intro ξ hξ
      have hq : (ξ, z) ∈ Ybox ×ˢ Icc (0 : ℝ) 1 := ⟨hYbox ξ hξ, hz⟩
      have hd : dist (ξ, z) p0 < δ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨hξ.trans_le (min_le_left _ _), hzr.trans_le (min_le_left _ _)⟩
      have := hcont hq hd
      rw [Real.dist_eq] at this
      have h2 := abs_sub_abs_le_abs_sub (Bf' i L x k p0.1 p0.2) (Bf' i L x k ξ z)
      rw [abs_sub_comm] at this
      simp only [κ] at this ⊢
      linarith
    have hbetween : ∀ ξ, ξ ∈ uIcc y y' → |ξ - p0.1| < ρ := by
      intro ξ hξ
      rw [abs_lt] at hyr hy'r ⊢
      rcases le_total y y' with h | h
      · rw [uIcc_of_le h] at hξ; constructor <;> linarith [hξ.1, hξ.2]
      · rw [uIcc_of_ge h] at hξ; constructor <;> linarith [hξ.1, hξ.2]
    rcases lt_trichotomy y y' with h | h | h
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun y => Bf i L x k y z)
        (fun y => Bf' i L x k y z) h
        (fun ξ hξ => (hasDerivAt_Bf k (Ybox_sub (hYbox ξ (hbetween ξ (Icc_subset_uIcc hξ)))) hx
          hz).continuousAt.continuousWithinAt)
        (fun ξ hξ => hasDerivAt_Bf k (Ybox_sub (hYbox ξ (hbetween ξ
          (Icc_subset_uIcc (Ioo_subset_Icc_self hξ))))) hx hz)
      have hpos : 0 < y' - y := by linarith
      have e : Bf i L x k y' z - Bf i L x k y z = Bf' i L x k ξ z * (y' - y) := by
        rw [hslope]; field_simp
      rw [e, abs_mul, abs_of_pos hpos]
      have := hder ξ (hbetween ξ (Icc_subset_uIcc (Ioo_subset_Icc_self hξ)))
      nlinarith
    · subst h; simp
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun y => Bf i L x k y z)
        (fun y => Bf' i L x k y z) h
        (fun ξ hξ => (hasDerivAt_Bf k (Ybox_sub (hYbox ξ (hbetween ξ (Icc_subset_uIcc' hξ)))) hx
          hz).continuousAt.continuousWithinAt)
        (fun ξ hξ => hasDerivAt_Bf k (Ybox_sub (hYbox ξ (hbetween ξ
          (Icc_subset_uIcc' (Ioo_subset_Icc_self hξ))))) hx hz)
      have hpos : 0 < y - y' := by linarith
      have e : Bf i L x k y z - Bf i L x k y' z = Bf' i L x k ξ z * (y - y') := by
        rw [hslope]; field_simp
      rw [abs_sub_comm (Bf i L x k y' z), e, abs_mul, abs_of_pos hpos, abs_sub_comm y' y,
        abs_of_pos hpos]
      have := hder ξ (hbetween ξ (Icc_subset_uIcc' (Ioo_subset_Icc_self hξ)))
      nlinarith
  -- points of `S`
  have hS : ∀ q ∈ S, Bf i L x k q.1 q.2 = 0 ∧ dd i L x 0 q.1 q.2 = 0 := by
    rintro q ⟨⟨_, _, hv, _⟩, _⟩
    refine ⟨?_, hv 0 (Nat.zero_le _)⟩
    unfold Bf; rw [hv k le_rfl, hv 0 (Nat.zero_le _)]; ring
  classical
  set T := Prod.snd '' S
  set Y : ℝ → ℝ := fun z => if h : ∃ y, (y, z) ∈ S then h.choose else 0
  have hYS : ∀ z ∈ T, (Y z, z) ∈ S := by
    rintro z ⟨q, hq, rfl⟩
    have h : ∃ y, (y, q.2) ∈ S := ⟨q.1, hq⟩
    simp only [Y, dif_pos h]
    exact h.choose_spec
  have huniq : ∀ q ∈ S, Y q.2 = q.1 := by
    intro q hq
    have h1 := hYS q.2 ⟨q, hq, rfl⟩
    have hU1 := hmemU _ h1.2
    have hU2 := hmemU _ hq.2
    have := hmvt (Y q.2) q.1 q.2 hq.1.2.1 hU2.2 hU1.1 hU2.1
    rw [(hS q hq).1, (hS _ h1).1, sub_self, abs_zero] at this
    have : |q.1 - Y q.2| = 0 := le_antisymm (by nlinarith [abs_nonneg (q.1 - Y q.2)]) (abs_nonneg _)
    linarith [abs_eq_zero.1 this]
  have hfst : Prod.fst '' S ⊆ Y '' T := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q.2, ⟨q, hq, rfl⟩, huniq q hq⟩
  -- zero derivative
  have hderiv : ∀ z ∈ T, HasDerivWithinAt Y 0 T z := by
    intro z hzT
    have hzS := hYS z hzT
    set y := Y z
    have hyY : y ∈ Ybox := hYbox y (hmemU _ hzS.2).1
    have hz01 : z ∈ Icc (0 : ℝ) 1 := hzS.1.2.1
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    -- continuity of `t ↦ D_0(y,t)` at `z`
    have hc := (contOn_dd L 0 i hx).comp (continuous_const.prodMk continuous_id :
      Continuous fun t : ℝ => (y, t)).continuousOn
      (fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) => (⟨hyY, ht⟩ : (y, t) ∈ Ybox ×ˢ Icc (0 : ℝ) 1))
    obtain ⟨η, hη, hcη⟩ := Metric.continuousWithinAt_iff.1 (hc z hz01) (ε * κ / K) (by positivity)
    have hd0z : dd i L x 0 y z = 0 := (hS _ hzS).2
    filter_upwards [self_mem_nhdsWithin, inter_mem_nhdsWithin T (Metric.ball_mem_nhds z hη)]
      with z' hz'T hz'b
    have hz'S := hYS z' hz'T
    have hz'01 : z' ∈ Icc (0 : ℝ) 1 := hz'S.1.2.1
    have hzz' : |z' - z| < η := by have := hz'b.2; rwa [Metric.mem_ball, Real.dist_eq] at this
    simp only [smul_zero, sub_zero, Real.norm_eq_abs]
    -- the integral estimate
    have hsmall : ∀ t ∈ uIoc z z', |ct k y t * dd i L x 0 y t| ≤ K * (ε * κ / K) := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hz01 hz'01 (uIoc_subset_uIcc ht)
      have htz : |t - z| < η := by
        have h1 := uIoc_subset_uIcc ht
        rw [abs_lt] at hzz' ⊢
        rcases le_total z z' with h | h
        · rw [uIcc_of_le h] at h1; constructor <;> linarith [h1.1, h1.2]
        · rw [uIcc_of_ge h] at h1; constructor <;> linarith [h1.1, h1.2]
      have := hcη ht' (by rwa [Real.dist_eq])
      simp only [Function.comp_def, Real.dist_eq, hd0z, sub_zero] at this
      rw [abs_mul]
      exact mul_le_mul (hKb y hyY t ht') this.le (abs_nonneg _) hK.le
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := z) (b := z')
      (f := fun t => ct k y t * dd i L x 0 y t) (C := K * (ε * κ / K))
      (fun t ht => by rw [Real.norm_eq_abs]; exact hsmall t ht)
    rw [Real.norm_eq_abs] at hint
    have hB := Bf_sub (i := i) (L := L) k hyY hx hz01 hz'01
    have hU' := hmemU _ hz'S.2
    have hUz := hmemU _ hzS.2
    have hm := hmvt y (Y z') z' hz'01 hU'.2 hUz.1 hU'.1
    have e0 : Bf i L x k (Y z') z' - Bf i L x k y z' = -(Bf i L x k y z' - Bf i L x k y z) := by
      rw [(hS _ hz'S).1, (hS _ hzS).1]; ring
    rw [e0, abs_neg, hB, abs_neg] at hm
    have : K * (ε * κ / K) = ε * κ := by field_simp
    rw [this] at hint
    have : κ * |Y z' - y| ≤ κ * (ε * |z' - z|) := by
      calc κ * |Y z' - y| ≤ ε * κ * |z' - z| := hm.trans hint
        _ = κ * (ε * |z' - z|) := by ring
    exact le_of_mul_le_mul_left this hκ
  have hnull : volume (Y '' T) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
      (fun z hz => ?_) (fun z _ => ?_)
    swap
    · rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_zero, LinearMap.det_zero]
      simp
    have := (hderiv z hz).hasFDerivWithinAt
    simpa using this
  exact measure_mono_null hfst hnull

end Chart

/-! ### Lemma 3.3 -/

section Final
variable {i : Ix} {L : ℂ →L[ℝ] ℝ}

/-- For fixed `x`, the parameters with a coincidence of value and derivative form a null set. -/
theorem coinc_null (hL : L ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    volume (Prod.fst '' {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ p.2 ≠ x ∧
      dd i L x 0 p.1 p.2 = 0 ∧ dd i L x 1 p.1 p.2 = 0}) = 0 := by
  classical
  set Co := {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ p.2 ≠ x ∧
      dd i L x 0 p.1 p.2 = 0 ∧ dd i L x 1 p.1 p.2 = 0}
  have hcov : Co ⊆ ⋃ k : ℕ, Cls i L x (k + 1) := by
    rintro p ⟨hy, hz, hne, h0, h1⟩
    have hex : ∃ m, dd i L x m p.1 p.2 ≠ 0 := by
      obtain ⟨m, hm⟩ := finite_order i hL hx hz (Ne.symm hne) hy
      exact ⟨m, sub_ne_zero.2 hm⟩
    set l := Nat.find hex
    have hl := Nat.find_spec hex
    have hmin : ∀ m < l, dd i L x m p.1 p.2 = 0 := fun m hm => by
      by_contra h; exact Nat.find_min hex hm h
    have hl0 : l ≠ 0 := by
      intro h; apply hl; rw [show Nat.find hex = 0 from h]; exact h0
    have hl1 : l ≠ 1 := by
      intro h; apply hl; rw [show Nat.find hex = 1 from h]; exact h1
    have hl2 : 2 ≤ l := by omega
    refine mem_iUnion.2 ⟨l - 2, hy, hz, fun m hm => hmin m (by omega), ?_⟩
    rw [show l - 2 + 1 + 1 = l by omega]; exact hl
  have hk : ∀ k : ℕ, volume (Prod.fst '' Cls i L x (k + 1)) = 0 := by
    intro k
    choose U hUo hpU hUnull using fun (p : Cls i L x (k + 1)) => chart (Nat.le_add_left 1 k) hx p.2
    obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
    have hsub : Prod.fst '' Cls i L x (k + 1) ⊆ ⋃ p ∈ T, Prod.fst '' (Cls i L x (k + 1) ∩ U p) := by
      rintro _ ⟨q, hq, rfl⟩
      have : q ∈ ⋃ p, U p := mem_iUnion.2 ⟨⟨q, hq⟩, hpU ⟨q, hq⟩⟩
      rw [← hTU] at this
      obtain ⟨p, hpT, hqp⟩ := mem_iUnion₂.1 this
      exact mem_iUnion₂.2 ⟨p, hpT, q, ⟨hq, hqp⟩, rfl⟩
    exact measure_mono_null hsub ((measure_biUnion_null_iff hTc).2 fun p _ => hUnull p)
  refine measure_mono_null (image_mono hcov) ?_
  rw [image_iUnion]
  exact measure_iUnion_null hk

theorem contOn_F (m : ℕ) :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ => L (Dn m i q.1.2 q.2) - L (Dn m i q.1.2 q.1.1))
      ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc 0 1) := by
  have hY : ∀ y ∈ Icc (0 : ℝ) 1, y ∈ Ybox := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ContinuousOn.sub ?_ ?_
  · have h := (contOn_LDn L m i).comp (show Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.2) by
      fun_prop).continuousOn
      (fun (q : (ℝ × ℝ) × ℝ) (hq : q ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) =>
        (⟨hY _ hq.1.2, hq.2⟩ : (q.1.2, q.2) ∈ Ybox ×ˢ Icc (0 : ℝ) 1))
    simpa only [Function.comp_def] using h
  · have h := (contOn_LDn L m i).comp (show Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.1.1) by
      fun_prop).continuousOn
      (fun (q : (ℝ × ℝ) × ℝ) (hq : q ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) =>
        (⟨hY _ hq.1.2, hq.1.1⟩ : (q.1.2, q.1.1) ∈ Ybox ×ˢ Icc (0 : ℝ) 1))
    simpa only [Function.comp_def] using h

/-- **Lemma 3.3.** For almost every `(x,y) ∈ [0,1]²` no `z ≠ x` in `[0,1]` has the same value
and the same parameter derivative of `L ∘ F_{i,y}`. -/
theorem lemma_tangent (i : Ix) {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) :
    volume {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      ∃ z ∈ Icc (0 : ℝ) 1, z ≠ p.1 ∧ L (Dn 0 i p.2 z) = L (Dn 0 i p.2 p.1) ∧
        L (Dn 1 i p.2 z) = L (Dn 1 i p.2 p.1)} = 0 := by
  set Bad := {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      ∃ z ∈ Icc (0 : ℝ) 1, z ≠ p.1 ∧ L (Dn 0 i p.2 z) = L (Dn 0 i p.2 p.1) ∧
        L (Dn 1 i p.2 z) = L (Dn 1 i p.2 p.1)}
  set D3 : Set ((ℝ × ℝ) × ℝ) := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc 0 1
  set K : ℕ → Set ((ℝ × ℝ) × ℝ) := fun n => {q | q ∈ D3 ∧ 1 / ((n : ℝ) + 1) ≤ |q.2 - q.1.1| ∧
    L (Dn 0 i q.1.2 q.2) - L (Dn 0 i q.1.2 q.1.1) = 0 ∧
    L (Dn 1 i q.1.2 q.2) - L (Dn 1 i q.1.2 q.1.1) = 0}
  have hD3 : IsCompact D3 := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hKc : ∀ n, IsCompact (K n) := by
    intro n
    refine hD3.of_isClosed_subset ?_ (fun q hq => hq.1)
    have h1 := (contOn_F (i := i) (L := L) 0).preimage_isClosed_of_isClosed hD3.isClosed
      (isClosed_singleton (x := (0 : ℝ)))
    have h2 := (contOn_F (i := i) (L := L) 1).preimage_isClosed_of_isClosed hD3.isClosed
      (isClosed_singleton (x := (0 : ℝ)))
    have h3 : IsClosed {q : (ℝ × ℝ) × ℝ | 1 / ((n : ℝ) + 1) ≤ |q.2 - q.1.1|} :=
      isClosed_le continuous_const (by fun_prop)
    convert (h1.inter h2).inter h3 using 1
    ext q
    simp only [K, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
    tauto
  have hBad : Bad = ⋃ n, Prod.fst '' K n := by
    ext p
    simp only [Bad, K, mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨hx, hy, z, hz, hne, h0, h1⟩
      have hpos : 0 < |z - p.1| := abs_pos.2 (sub_ne_zero.2 hne)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact ⟨n, (p, z), ⟨⟨⟨hx, hy⟩, hz⟩, hn.le, by rw [h0, sub_self], by rw [h1, sub_self]⟩, rfl⟩
    · rintro ⟨n, q, ⟨⟨⟨hx, hy⟩, hz⟩, hn, h0, h1⟩, rfl⟩
      refine ⟨hx, hy, q.2, hz, fun h => ?_, sub_eq_zero.1 h0, sub_eq_zero.1 h1⟩
      rw [h, sub_self, abs_zero] at hn
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hmeas : MeasurableSet Bad := by
    rw [hBad]
    exact MeasurableSet.iUnion fun n => ((hKc n).image continuous_fst).isClosed.measurableSet
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hmeas]
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Pi.zero_apply]
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · refine measure_mono_null ?_ (coinc_null (i := i) hL hx)
    rintro y ⟨-, hy, z, hz, hne, h0, h1⟩
    exact ⟨(y, z), ⟨hy, hz, hne, by simp [dd, h0], by simp [dd, h1]⟩, rfl⟩
  · have : Prod.mk x ⁻¹' Bad = ∅ := by
      ext y; simp only [mem_preimage, mem_empty_iff_false, iff_false]
      exact fun h => hx h.1
    rw [this, measure_empty]

end Final

end RiemannCurve
