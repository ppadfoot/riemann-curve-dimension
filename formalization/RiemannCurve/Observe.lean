import RiemannCurve.Ergodic
import RiemannCurve.Tangent
import RiemannCurve.CondTools

/-! # Observations on the natural extension

On `Ω = St × ℝ²` with `ω = (k, x, y)` we consider the observation `V = P f_s(x)` and its
parameter derivative `G = P ∂_y f_s(x)` for a real linear map `P`, and prove the identities
`V = c + e^{-L} V∘S` and `G = A + λ G∘S` (derivative of (2.6)) almost everywhere. -/
noncomputable section
namespace RiemannCurve
open Set MeasureTheory Filter Topology Complex
open scoped ENNReal

abbrev Om := St × (ℝ × ℝ)

def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clamp01_mem (t : ℝ) : clamp01 t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp01_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp01 t = t := by
  unfold clamp01; rw [min_eq_right ht.2, max_eq_right ht.1]

theorem continuous_clamp01 : Continuous clamp01 := by unfold clamp01; fun_prop

theorem continuous_Dnc (n : ℕ) (i : Ix) :
    Continuous fun p : ℝ × ℝ => Dn n i (clamp01 p.1) (clamp01 p.2) := by
  have hmap : ∀ p : ℝ × ℝ, (clamp01 p.1, clamp01 p.2) ∈ Ybox ×ˢ Icc (0 : ℝ) 1 := fun p =>
    ⟨⟨by linarith [(clamp01_mem p.1).1], by linarith [(clamp01_mem p.1).2]⟩, clamp01_mem p.2⟩
  have hc : Continuous fun p : ℝ × ℝ => (clamp01 p.1, clamp01 p.2) :=
    (continuous_clamp01.comp continuous_fst).prodMk (continuous_clamp01.comp continuous_snd)
  have hre := (contOn_LDn Complex.reCLM n i).comp_continuous hc hmap
  have him := (contOn_LDn Complex.imCLM n i).comp_continuous hc hmap
  have e : (fun p : ℝ × ℝ => Dn n i (clamp01 p.1) (clamp01 p.2)) = fun p =>
      ((Complex.reCLM (Dn n i (clamp01 p.1) (clamp01 p.2)) : ℝ) : ℂ) +
        ((Complex.imCLM (Dn n i (clamp01 p.1) (clamp01 p.2)) : ℝ) : ℂ) * Complex.I := by
    funext p; simp [Complex.re_add_im]
  rw [e]
  exact (continuous_ofReal.comp hre).add ((continuous_ofReal.comp him).mul continuous_const)

/-- Clamped parameter derivatives `∂_y^n f_{(k,y)}(x)`. -/
def Fy (n : ℕ) (k : St) (y x : ℝ) : ℂ := omap k (Dn n k.i (clamp01 y) (clamp01 x))

theorem continuous_Fy (n : ℕ) (k : St) : Continuous fun p : ℝ × ℝ => Fy n k p.1 p.2 :=
  (omapL k).continuous.comp (continuous_Dnc n k.i)

theorem Fy_bound (n : ℕ) : ∃ B, ∀ k y x, ‖Fy n k y x‖ ≤ B := by
  have h : ∀ i : Ix, ∃ B, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ‖Dn n i (clamp01 p.1) (clamp01 p.2)‖ ≤ B := fun i =>
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (continuous_Dnc n i).continuousOn
  choose B hB using h
  refine ⟨∑ i, |B i|, fun k y x => ?_⟩
  have hx := hB k.i (clamp01 y, clamp01 x) ⟨clamp01_mem y, clamp01_mem x⟩
  simp only [clamp01_of_mem (clamp01_mem y), clamp01_of_mem (clamp01_mem x)] at hx
  rw [Fy, norm_omap]
  exact hx.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ k.i)))

theorem measurable_Fy3 (n : ℕ) : Measurable fun q : St × (ℝ × ℝ) => Fy n q.1 q.2.1 q.2.2 :=
  measurable_from_prod_countable_right fun k => (continuous_Fy n k).measurable

/-! ### The Gauss map on `(0,1)` -/

theorem gdig_pos' {x : ℝ} (hx : x ∈ U01) : 1 ≤ gdig x := by
  unfold gdig
  rw [Nat.one_le_floor_iff, le_div_iff₀ hx.1, one_mul]; exact hx.2.le

theorem gauss_mem' {x : ℝ} (hx : x ∈ U01) : gauss x ∈ Ico (0 : ℝ) 1 := by
  unfold gauss gdig
  have h1 := Nat.floor_le (show 0 ≤ 1 / x by have := hx.1; positivity)
  have h2 := Nat.lt_floor_add_one (1 / x)
  constructor <;> linarith

theorem gauss_inv' {x : ℝ} (hx : x ∈ U01) : 1 / ((gdig x : ℝ) + gauss x) = x := by
  unfold gauss; rw [add_sub_cancel, one_div_one_div]

theorem yb_mem {a : ℕ} (ha : 1 ≤ a) {y : ℝ} (hy : y ∈ U01) : 1 / ((a : ℝ) + y) ∈ U01 := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hpos : 0 < (a : ℝ) + y := by linarith [hy.1]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hpos]; linarith [hy.1]

theorem floor_inv_yb {a : ℕ} {y : ℝ} (hy : y ∈ U01) : ⌊1 / (1 / ((a : ℝ) + y))⌋₊ = a := by
  rw [one_div_one_div, Nat.floor_eq_iff (by linarith [hy.1])]
  constructor <;> linarith [hy.1, hy.2]

/-! ### The identities (2.6) and its parameter derivative -/

theorem Fy0_eq_fS {k : St} {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    Fy 0 k y z = fS k y z := by
  rw [Fy, clamp01_of_mem hy, clamp01_of_mem hz, fS, Dn_zero_eq k.i ⟨hy.1, hy.2⟩ hz]

theorem V_rel (k : St) {a : ℕ} (ha : 1 ≤ a) {y t : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Fy 0 k y (1 / (a + t)) = Fy 0 k y (1 / a) +
      ((((a : ℝ) + y) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * Fy 0 (step a k) (1 / (a + y)) t := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h1 : 1 / ((a : ℝ) + t) ∈ Icc (0 : ℝ) 1 := ⟨by have := ht.1; positivity,
    by rw [div_le_one (by linarith [ht.1])]; linarith [ht.1]⟩
  have h2 : 1 / (a : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one (by linarith)]; exact ha'⟩
  have h3 : 1 / ((a : ℝ) + y) ∈ Icc (0 : ℝ) 1 := ⟨by have := hy.1; positivity,
    by rw [div_le_one (by linarith [hy.1])]; linarith [hy.1]⟩
  rw [Fy0_eq_fS hy h1, Fy0_eq_fS hy h2, Fy0_eq_fS h3 ht]
  exact fS_digit k ha ⟨hy.1, hy.2⟩ ht

/-- Coefficients of the differentiated identity. -/
def c1 (a : ℕ) (y : ℝ) : ℝ := -(3 / 2) * ((a : ℝ) + y) ^ (-(3 / 2 : ℝ) - 1)
def lam (a : ℕ) (y : ℝ) : ℝ := -(((a : ℝ) + y) ^ (-(3 / 2 : ℝ)) * (((a : ℝ) + y) ^ 2)⁻¹)

theorem lam_ne_zero {a : ℕ} {y : ℝ} (h : 0 < (a : ℝ) + y) : lam a y ≠ 0 := by
  unfold lam
  have h1 := Real.rpow_pos_of_pos h (-(3 / 2 : ℝ))
  have h2 : 0 < ((a : ℝ) + y) ^ 2 := by positivity
  exact neg_ne_zero.2 (mul_pos h1 (inv_pos.2 h2)).ne'

theorem hasDerivAt_omapDn (k : St) (n : ℕ) {y z : ℝ} (hy : y ∈ Ioo (-1 / 4 : ℝ) (7 / 4))
    (hz : z ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun y => omap k (Dn n k.i y z)) (omap k (Dn (n + 1) k.i y z)) y :=
  (omapL k).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_Dn n k.i hy hz)

theorem G_rel (k : St) {a : ℕ} (ha : 1 ≤ a) {y t : ℝ} (hy : y ∈ U01) (ht : t ∈ Icc (0 : ℝ) 1) :
    Fy 1 k y (1 / (a + t)) = Fy 1 k y (1 / a) +
      ((c1 a y : ℝ) : ℂ) * Fy 0 (step a k) (1 / (a + y)) t +
      ((lam a y : ℝ) : ℂ) * Fy 1 (step a k) (1 / (a + y)) t := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have h1 : 1 / ((a : ℝ) + t) ∈ Icc (0 : ℝ) 1 := ⟨by have := ht.1; positivity,
    by rw [div_le_one (by linarith [ht.1])]; linarith [ht.1]⟩
  have h2 : 1 / (a : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one (by linarith)]; exact ha'⟩
  have h3 : 1 / ((a : ℝ) + y) ∈ Icc (0 : ℝ) 1 := ⟨by have := hy.1; positivity,
    by rw [div_le_one (by linarith [hy.1])]; linarith [hy.1]⟩
  have hY : ∀ y' ∈ Icc (0 : ℝ) 1, y' ∈ Ioo (-1 / 4 : ℝ) (7 / 4) := fun y' h =>
    ⟨by linarith [h.1], by linarith [h.2]⟩
  have hapos : 0 < (a : ℝ) + y := by linarith [hy.1]
  -- the two sides of (2.6) as functions of the parameter
  set φ : ℝ → ℂ := fun y => omap k (Dn 0 k.i y (1 / (a + t)))
  set ψ : ℝ → ℂ := fun y => omap k (Dn 0 k.i y (1 / a)) +
    ((((a : ℝ) + y) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * omap (step a k) (Dn 0 (step a k).i ((a + y)⁻¹) t)
  have heq : φ =ᶠ[𝓝 y] ψ := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with y' hy'
    have hy'I : y' ∈ Icc (0 : ℝ) 1 := ⟨hy'.1.le, hy'.2.le⟩
    have e := V_rel k ha hy'I ht
    have h3' : 1 / ((a : ℝ) + y') ∈ Icc (0 : ℝ) 1 := ⟨by have := hy'.1; positivity,
      by rw [div_le_one (by linarith [hy'.1])]; linarith [hy'.1]⟩
    simp only [Fy, clamp01_of_mem hy'I, clamp01_of_mem h1, clamp01_of_mem h2,
      clamp01_of_mem h3', clamp01_of_mem ht] at e
    simp only [φ, ψ, ← one_div]; exact e
  have hφ : HasDerivAt φ (omap k (Dn 1 k.i y (1 / (a + t)))) y := hasDerivAt_omapDn k 0 (hY y hyI) h1
  have hinv := ((hasDerivAt_id' y).const_add (a : ℝ)).inv hapos.ne'
  have hD := hasDerivAt_omapDn (step a k) 0 (z := t) (y := ((a : ℝ) + y)⁻¹)
    (hY _ (by rw [← one_div]; exact h3)) ht
  have hcomp := hD.scomp y hinv
  have hpow := (((hasDerivAt_id' y).const_add (a : ℝ)).rpow_const (p := -(3 / 2 : ℝ))
    (Or.inl hapos.ne')).ofReal_comp
  have hψ := (hasDerivAt_omapDn k 0 (hY y hyI) h2 (z := 1 / a)).add (hpow.mul hcomp)
  have huniq := hφ.unique (hψ.congr_of_eventuallyEq heq)
  have e1 : Fy 1 k y (1 / (a + t)) = omap k (Dn 1 k.i y (1 / (a + t))) := by
    rw [Fy, clamp01_of_mem hyI, clamp01_of_mem h1]
  have e2 : Fy 1 k y (1 / a) = omap k (Dn 1 k.i y (1 / a)) := by
    rw [Fy, clamp01_of_mem hyI, clamp01_of_mem h2]
  have e3 : ∀ n, Fy n (step a k) (1 / (a + y)) t = omap (step a k) (Dn n (step a k).i ((a + y)⁻¹) t) := by
    intro n; rw [Fy, clamp01_of_mem h3, clamp01_of_mem ht, one_div]
  rw [e1, e2, e3 0, e3 1, huniq]
  simp only [real_smul, lam, c1, Function.comp_apply, Pi.inv_apply, ofReal_neg, ofReal_mul, ofReal_inv,
    ofReal_pow, ofReal_div, ofReal_one, one_mul]
  ring

/-! ### Observations -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

def obsV (P : ℂ →L[ℝ] E) (ω : Om) : E := P (Fy 0 ω.1 ω.2.2 ω.2.1)
def obsG (P : ℂ →L[ℝ] E) (ω : Om) : E := P (Fy 1 ω.1 ω.2.2 ω.2.1)
def obsMap (P : ℂ →L[ℝ] E) (ω : Om) : St × ℝ × E := (ω.1, ω.2.2, obsV P ω)
/-- The σ-algebra generated by `s = (k, y)` and `V`. -/
def sigV (P : ℂ →L[ℝ] E) : MeasurableSpace Om := MeasurableSpace.comap (obsMap P) inferInstance

theorem measurable_FyΩ (n : ℕ) : Measurable fun ω : Om => Fy n ω.1 ω.2.2 ω.2.1 :=
  (measurable_Fy3 n).comp (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))

theorem measurable_obsV (P : ℂ →L[ℝ] E) : Measurable (obsV P) :=
  P.continuous.measurable.comp (measurable_FyΩ 0)

theorem measurable_obsG (P : ℂ →L[ℝ] E) : Measurable (obsG P) :=
  P.continuous.measurable.comp (measurable_FyΩ 1)

theorem measurable_obsMap (P : ℂ →L[ℝ] E) : Measurable (obsMap P) :=
  measurable_fst.prodMk (measurable_snd.snd.prodMk (measurable_obsV P))

theorem sigV_le (P : ℂ →L[ℝ] E) : sigV P ≤ (inferInstance : MeasurableSpace Om) :=
  (measurable_obsMap P).comap_le

theorem obsV_bound (P : ℂ →L[ℝ] E) : ∃ B, ∀ ω, ‖obsV P ω‖ ≤ B := by
  obtain ⟨B, hB⟩ := Fy_bound 0
  exact ⟨‖P‖ * B, fun ω => (P.le_opNorm _).trans (by gcongr; exact hB _ _ _)⟩

theorem obsG_bound (P : ℂ →L[ℝ] E) : ∃ B, ∀ ω, ‖obsG P ω‖ ≤ B := by
  obtain ⟨B, hB⟩ := Fy_bound 1
  exact ⟨‖P‖ * B, fun ω => (P.le_opNorm _).trans (by gcongr; exact hB _ _ _)⟩

/-- The digit `a(ω) = ⌊1/x⌋`. -/
def aOf (ω : Om) : ℕ := gdig ω.2.1

theorem measurable_aOf : Measurable aOf := measurable_gdig.comp measurable_snd.fst

/-- The translation term `P c(s,a)`. -/
def cTerm (P : ℂ →L[ℝ] E) (ω : Om) : E := P (Fy 0 ω.1 ω.2.2 (1 / aOf ω))
def aTerm (P : ℂ →L[ℝ] E) (ω : Om) : E := P (Fy 1 ω.1 ω.2.2 (1 / aOf ω))

theorem obsV_rel (P : ℂ →L[ℝ] E) : ∀ᵐ ω ∂mS, obsV P ω = cTerm P ω +
    (((aOf ω : ℝ) + ω.2.2) ^ (-(3 / 2 : ℝ))) • obsV P (Smap ω) := by
  filter_upwards [ae_U01] with ω ⟨hx, hy⟩
  have ha := gdig_pos' hx
  have ht := gauss_mem' hx
  have e := V_rel ω.1 ha ⟨hy.1.le, hy.2.le⟩ ⟨ht.1, ht.2.le⟩
  rw [gauss_inv' hx] at e
  simp only [obsV, cTerm, aOf, Smap, SmapG]
  rw [e, map_add, ← real_smul, map_smul]

theorem obsG_rel (P : ℂ →L[ℝ] E) : ∀ᵐ ω ∂mS, obsG P ω = aTerm P ω +
    c1 (aOf ω) ω.2.2 • obsV P (Smap ω) + lam (aOf ω) ω.2.2 • obsG P (Smap ω) := by
  filter_upwards [ae_U01] with ω ⟨hx, hy⟩
  have ha := gdig_pos' hx
  have ht := gauss_mem' hx
  have e := G_rel ω.1 ha hy ⟨ht.1, ht.2.le⟩
  rw [gauss_inv' hx] at e
  simp only [obsG, obsV, aTerm, aOf, Smap, SmapG]
  rw [e, map_add, map_add, ← real_smul, ← real_smul, map_smul, map_smul]

end RiemannCurve
