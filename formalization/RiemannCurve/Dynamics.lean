import RiemannCurve.States
import RiemannCurve.Gauss
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.Floor

/-! # The natural extension with finite states (§3)

On `Ω = St × ℝ²` with the measure `m = unif(St) ⊗ 𝟙_{(0,1)²} dx dy / (log 2 (1+xy)²)` the map
`S(k,x,y) = (P_a k, Tx, b_a y)`, `a = ⌊1/x⌋`, preserves `m`. -/
noncomputable section
namespace RiemannCurve
open Set MeasureTheory Filter Topology
open scoped ENNReal

instance : MeasurableSpace St := ⊤
instance : DiscreteMeasurableSpace St := ⟨fun _ => trivial⟩
instance : MeasurableSingletonClass St := ⟨fun _ => trivial⟩

/-- The open unit interval. -/
def U01 : Set ℝ := Ioo 0 1

/-- The density `1 / (log 2 (1+xy)²)`. -/
def dens (x y : ℝ) : ℝ := 1 / (Real.log 2 * (1 + x * y) ^ 2)

theorem dens_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 < dens x y := by
  unfold dens; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity

/-- The digit pieces `I_{a+1} = (1/(a+2), 1/(a+1))`. -/
def Ia (a : ℕ) : Set ℝ := Ioo (1 / ((a : ℝ) + 2)) (1 / ((a : ℝ) + 1))

/-- `b_{a+1}(t) = 1/(a+1+t)`. -/
def bb (a : ℕ) (t : ℝ) : ℝ := 1 / ((a : ℝ) + 1 + t)

theorem bb_mem {a : ℕ} {t : ℝ} (ht : t ∈ U01) : bb a t ∈ Ia a := by
  have h0 : (0 : ℝ) ≤ a := a.cast_nonneg
  obtain ⟨h1, h2⟩ := ht
  unfold bb Ia
  constructor
  · apply one_div_lt_one_div_of_lt (by positivity); linarith
  · apply one_div_lt_one_div_of_lt (by positivity); linarith

theorem image_bb (a : ℕ) : bb a '' U01 = Ia a := by
  ext x; constructor
  · rintro ⟨t, ht, rfl⟩; exact bb_mem ht
  · intro hx
    have h0 : (0 : ℝ) ≤ a := a.cast_nonneg
    have hxpos : 0 < x := lt_trans (by positivity) hx.1
    refine ⟨1 / x - (a + 1), ⟨?_, ?_⟩, ?_⟩
    · have := hx.2; rw [lt_div_iff₀ (by positivity)] at this
      rw [sub_pos, lt_div_iff₀ hxpos]; linarith
    · have := hx.1; rw [div_lt_iff₀ (by positivity)] at this
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hxpos]; nlinarith
    · unfold bb; field_simp; ring

theorem gdig_bb {a : ℕ} {t : ℝ} (ht : t ∈ U01) : gdig (bb a t) = a + 1 := by
  unfold gdig bb
  rw [one_div_one_div, Nat.floor_eq_iff (by have := ht.1; positivity)]
  push_cast; constructor <;> linarith [ht.1, ht.2]

theorem gauss_bb {a : ℕ} {t : ℝ} (ht : t ∈ U01) : gauss (bb a t) = t := by
  unfold gauss; rw [gdig_bb ht]; unfold bb; rw [one_div_one_div]; push_cast; ring

theorem hasDerivAt_bb (a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (bb a) (-(1 / ((a : ℝ) + 1 + t) ^ 2)) t := by
  have h0 : (0 : ℝ) ≤ a := a.cast_nonneg
  have hne : (a : ℝ) + 1 + t ≠ 0 := by positivity
  have h := ((hasDerivAt_id t).const_add ((a : ℝ) + 1)).inv hne
  have e : bb a = fun x => ((a : ℝ) + 1 + id x)⁻¹ := by funext s; simp [bb]
  rw [e]; refine h.congr_deriv ?_
  simp only [id]; field_simp

theorem measurableSet_U01 : MeasurableSet U01 := measurableSet_Ioo

theorem measurableSet_Ia (a : ℕ) : MeasurableSet (Ia a) := measurableSet_Ioo

/-- Change of variables `x = b_{a+1}(t)`. -/
theorem lintegral_Ia (a : ℕ) (H : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ia a, H x = ∫⁻ t in U01, ENNReal.ofReal (1 / ((a : ℝ) + 1 + t) ^ 2) * H (bb a t) := by
  rw [← image_bb]
  have hinj : InjOn (bb a) U01 := by
    intro s hs t ht h
    have h0 : (0 : ℝ) ≤ a := a.cast_nonneg
    unfold bb at h
    have := hs.1; have := ht.1
    rw [div_eq_div_iff (by positivity) (by positivity)] at h; linarith
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (s := U01) measurableSet_U01
    (fun t ht => (hasDerivAt_bb a ht.1.le).hasDerivWithinAt) hinj H]
  refine setLIntegral_congr_fun measurableSet_U01 fun t ht => ?_
  rw [abs_neg, abs_of_nonneg (by positivity)]

theorem Ia_disjoint : Pairwise (Function.onFun Disjoint Ia) := by
  intro a b hab
  rcases lt_or_gt_of_ne hab with h | h
  · refine Set.disjoint_left.2 fun x hxa hxb => ?_
    have h1 := hxa.1; have h2 := hxb.2
    have : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
      linarith
    linarith
  · refine Set.disjoint_left.2 fun x hxa hxb => ?_
    have h1 := hxb.1; have h2 := hxa.2
    have : 1 / ((a : ℝ) + 1) ≤ 1 / ((b : ℝ) + 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
      linarith
    linarith

theorem U01_ae_iUnion : (U01 : Set ℝ) =ᵐ[volume] ⋃ a, Ia a := by
  have hsub : (⋃ a, Ia a) ⊆ U01 := by
    refine iUnion_subset fun a x hx => ⟨lt_trans (by positivity) hx.1, ?_⟩
    have := hx.2
    have : 1 / ((a : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(a.cast_nonneg : (0 : ℝ) ≤ a)]
    linarith
  have hdiff : U01 \ ⋃ a, Ia a ⊆ range (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    rintro x ⟨hx, hnot⟩
    have hxpos := hx.1
    set n := ⌊1 / x⌋₊
    have hn1 : (n : ℝ) ≤ 1 / x := Nat.floor_le (by positivity)
    have hn2 : 1 / x < n + 1 := Nat.lt_floor_add_one _
    have h1x : 1 < 1 / x := by rw [lt_div_iff₀ hxpos]; linarith [hx.2]
    have hn : 1 ≤ n := Nat.le_floor (by push_cast; linarith)
    by_cases heq : (n : ℝ) = 1 / x
    · refine ⟨n - 1, ?_⟩
      show 1 / (((n - 1 : ℕ) : ℝ) + 1) = x
      have : ((n - 1 : ℕ) : ℝ) + 1 = n := by push_cast [Nat.cast_sub hn]; ring
      rw [this, heq, one_div_one_div]
    · exfalso; apply hnot
      refine mem_iUnion.2 ⟨n - 1, ?_, ?_⟩
      · have : ((n - 1 : ℕ) : ℝ) + 2 = n + 1 := by push_cast [Nat.cast_sub hn]; ring
        rw [this, div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hxpos] at hn2; linarith
      · have : ((n - 1 : ℕ) : ℝ) + 1 = n := by push_cast [Nat.cast_sub hn]; ring
        rw [this, lt_div_iff₀ (by positivity)]
        have hlt : (n : ℝ) < 1 / x := lt_of_le_of_ne hn1 heq
        rw [lt_div_iff₀ hxpos] at hlt; linarith
  have hnull : volume (U01 \ ⋃ a, Ia a) = 0 :=
    measure_mono_null hdiff ((countable_range _).measure_zero _)
  refine (ae_eq_set.2 ⟨hnull, ?_⟩)
  rw [sdiff_eq_empty.2 hsub, measure_empty]

/-- Splitting `(0,1)` into digit pieces. -/
theorem lintegral_U01_split (H : ℝ → ℝ≥0∞) :
    ∫⁻ x in U01, H x = ∑' a : ℕ, ∫⁻ x in Ia a, H x := by
  rw [setLIntegral_congr U01_ae_iUnion, lintegral_iUnion measurableSet_Ia Ia_disjoint]

/-- The key density identity of the natural extension. -/
theorem dens_bb (a : ℕ) {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) :
    1 / ((a : ℝ) + 1 + t) ^ 2 * dens (bb a t) y = 1 / ((a : ℝ) + 1 + y) ^ 2 * dens t (bb a y) := by
  have h0 : (0 : ℝ) ≤ a := a.cast_nonneg
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold dens bb
  field_simp
  ring

/-! ### The measure and the map -/

theorem measurable_dens : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (dens q.1 q.2)) := by
  unfold dens; fun_prop

/-- The invariant measure on `(x,y)`. -/
def nu : Measure (ℝ × ℝ) :=
  (volume.restrict (U01 ×ˢ U01)).withDensity (fun q => ENNReal.ofReal (dens q.1 q.2))

theorem lintegral_nu {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ q, h q ∂nu = ∫⁻ x in U01, ∫⁻ y in U01, ENNReal.ofReal (dens x y) * h (x, y) := by
  rw [nu, lintegral_withDensity_eq_lintegral_mul _ measurable_dens hh, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ (measurable_dens.mul hh).aemeasurable]
  rfl

instance : SFinite nu := by unfold nu; infer_instance

/-- The uniform probability on states. -/
def unifSt : Measure St := (Fintype.card St : ℝ≥0∞)⁻¹ • Measure.count

/-- The stationary measure `m` on `Ω = St × ℝ²`. -/
def mS : Measure (St × (ℝ × ℝ)) := unifSt.prod nu

theorem lintegral_mS {g : St × (ℝ × ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g ω ∂mS = (Fintype.card St : ℝ≥0∞)⁻¹ * ∑ k, ∫⁻ q, g (k, q) ∂nu := by
  rw [mS, lintegral_prod _ hg.aemeasurable, unifSt, lintegral_smul_measure, lintegral_count,
    tsum_fintype]
  rfl

/-- The natural extension with a general family of state maps. -/
def SmapG (φ : ℕ → St → St) (ω : St × (ℝ × ℝ)) : St × (ℝ × ℝ) :=
  (φ (gdig ω.2.1) ω.1, (gauss ω.2.1, 1 / ((gdig ω.2.1 : ℝ) + ω.2.2)))

/-- The natural extension `S(k,x,y) = (P_a k, Tx, b_a y)`. -/
abbrev Smap : St × (ℝ × ℝ) → St × (ℝ × ℝ) := SmapG step

theorem measurable_gdig : Measurable gdig := by
  unfold gdig; exact Nat.measurable_floor.comp (by fun_prop)

theorem measurable_gauss : Measurable gauss := by
  unfold gauss
  exact (by fun_prop : Measurable fun x : ℝ => 1 / x).sub
    ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp measurable_gdig)

theorem measurable_SmapG (φ : ℕ → St → St) : Measurable (SmapG φ) := by
  have h1 : Measurable fun ω : St × (ℝ × ℝ) => φ (gdig ω.2.1) ω.1 := by
    have : Measurable fun p : ℕ × St => φ p.1 p.2 := measurable_of_countable _
    exact this.comp ((measurable_gdig.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst)
  have h2 : Measurable fun ω : St × (ℝ × ℝ) => gauss ω.2.1 :=
    measurable_gauss.comp (measurable_fst.comp measurable_snd)
  have h3 : Measurable fun ω : St × (ℝ × ℝ) => 1 / ((gdig ω.2.1 : ℝ) + ω.2.2) := by
    have hg : Measurable fun ω : St × (ℝ × ℝ) => (gdig ω.2.1 : ℝ) :=
      (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp
        (measurable_gdig.comp (measurable_fst.comp measurable_snd))
    exact measurable_const.div (hg.add (measurable_snd.comp measurable_snd))
  exact h1.prodMk (h2.prodMk h3)

theorem measurable_Smap : Measurable Smap := measurable_SmapG step

theorem tau_injective : Function.Injective Ix.tau := by
  intro a b h; cases a <;> cases b <;> simp_all [Ix.tau]

theorem sigma_injective : Function.Injective Ix.sigma := by
  intro a b h; cases a <;> cases b <;> simp_all [Ix.sigma]

theorem step_injective (a : ℕ) : Function.Injective (step a) := by
  intro k k' h
  have hi : k.i = k'.i := by
    have : jIdx k.i a = jIdx k'.i a := congrArg St.i h
    exact sigma_injective (tau_injective.iterate a this)
  have he : k.e = k'.e := by
    have : (!k.e) = !k'.e := congrArg St.e h
    simpa using this
  have hr := congrArg St.r h
  simp only [step, hi, he] at hr
  ext
  · exact hi
  · exact he
  · simpa using hr

def stepEquiv (a : ℕ) : St ≃ St := Equiv.ofBijective (step a) (step_injective a).bijective_of_finite

/-! ### Invariance of `m` -/

theorem gdig_of_mem_Ia {a : ℕ} {x : ℝ} (hx : x ∈ Ia a) : gdig x = a + 1 := by
  rw [← image_bb] at hx; obtain ⟨t, ht, rfl⟩ := hx; exact gdig_bb ht

theorem SmapG_of_mem_Ia (φ : ℕ → St → St) (k : St) {a : ℕ} {x y : ℝ} (hx : x ∈ Ia a) :
    SmapG φ (k, (x, y)) = (φ (a + 1) k, (gauss x, bb a y)) := by
  simp only [SmapG, gdig_of_mem_Ia hx, bb]; push_cast; ring_nf

theorem back_k {g : St × (ℝ × ℝ) → ℝ≥0∞} (hg : Measurable g) (k : St) :
    ∫⁻ q, g (k, q) ∂nu = ∑' a : ℕ, ∫⁻ t in U01, ∫⁻ y in Ia a,
      ENNReal.ofReal (dens t y) * g (k, (t, y)) := by
  rw [lintegral_nu (h := fun q => g (k, q)) (hg.comp measurable_prodMk_left), ← lintegral_tsum]
  · refine setLIntegral_congr_fun measurableSet_U01 fun t _ => ?_
    exact lintegral_U01_split _
  · intro a
    have : Measurable fun t : ℝ => ∫⁻ y in Ia a, ENNReal.ofReal (dens t y) * g (k, (t, y)) :=
      Measurable.lintegral_prod_right' (ν := volume.restrict (Ia a))
        (f := fun q : ℝ × ℝ => ENNReal.ofReal (dens q.1 q.2) * g (k, q))
        (measurable_dens.mul (hg.comp measurable_prodMk_left))
    exact this.aemeasurable

theorem key_k (φ : ℕ → St → St) {g : St × (ℝ × ℝ) → ℝ≥0∞} (hg : Measurable g) (k : St) :
    ∫⁻ q, g (SmapG φ (k, q)) ∂nu = ∑' a : ℕ, ∫⁻ t in U01, ∫⁻ y in Ia a,
      ENNReal.ofReal (dens t y) * g (φ (a + 1) k, (t, y)) := by
  have hgS : Measurable fun q : ℝ × ℝ => g (SmapG φ (k, q)) :=
    hg.comp ((measurable_SmapG φ).comp measurable_prodMk_left)
  rw [lintegral_nu (h := fun q => g (SmapG φ (k, q))) hgS, lintegral_U01_split]
  congr 1; funext a
  -- on the piece `I_{a+1}`
  have e1 : ∫⁻ x in Ia a, ∫⁻ y in U01, ENNReal.ofReal (dens x y) * g (SmapG φ (k, (x, y))) =
      ∫⁻ x in Ia a, ∫⁻ y in U01, ENNReal.ofReal (dens x y) * g (φ (a + 1) k, (gauss x, bb a y)) := by
    refine setLIntegral_congr_fun (measurableSet_Ia a) fun x hx => ?_
    simp only [SmapG_of_mem_Ia φ k hx]
  rw [e1, lintegral_Ia]
  refine setLIntegral_congr_fun measurableSet_U01 fun t ht => ?_
  simp only [gauss_bb ht]
  rw [← lintegral_const_mul _ (by
    exact (measurable_dens.comp (measurable_const.prodMk measurable_id)).mul
      (hg.comp (measurable_const.prodMk (measurable_const.prodMk
        (by unfold bb; fun_prop : Measurable (bb a))))))]
  have e2 : ∀ y ∈ U01, ENNReal.ofReal (1 / ((a : ℝ) + 1 + t) ^ 2) *
      (ENNReal.ofReal (dens (bb a t) y) * g (φ (a + 1) k, (t, bb a y))) =
      ENNReal.ofReal (1 / ((a : ℝ) + 1 + y) ^ 2) *
        (ENNReal.ofReal (dens t (bb a y)) * g (φ (a + 1) k, (t, bb a y))) := by
    intro y hy
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), dens_bb a ht.1.le hy.1.le]
  rw [setLIntegral_congr_fun measurableSet_U01 e2]
  rw [lintegral_Ia a (fun y => ENNReal.ofReal (dens t y) * g (φ (a + 1) k, (t, y)))]

/-- **Invariance.** For bijective state maps, `S` preserves `m`. -/
theorem lintegral_SmapG (φ : ℕ → St → St) (hφ : ∀ a, Function.Bijective (φ (a + 1)))
    {g : St × (ℝ × ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (SmapG φ ω) ∂mS = ∫⁻ ω, g ω ∂mS := by
  rw [lintegral_mS (g := fun ω => g (SmapG φ ω)) (hg.comp (measurable_SmapG φ)), lintegral_mS hg]
  congr 1
  simp_rw [key_k φ hg, back_k hg]
  set F : ℕ → St → ℝ≥0∞ := fun a k => ∫⁻ t in U01, ∫⁻ y in Ia a,
    ENNReal.ofReal (dens t y) * g (k, (t, y))
  show ∑ k, ∑' a, F a (φ (a + 1) k) = ∑ k, ∑' a, F a k
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
    ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  congr 1; funext a
  exact Equiv.sum_comp (Equiv.ofBijective _ (hφ a)) (F a)

theorem measurePreserving_SmapG (φ : ℕ → St → St) (hφ : ∀ a, Function.Bijective (φ (a + 1))) :
    MeasurePreserving (SmapG φ) mS mS := by
  refine ⟨measurable_SmapG φ, ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_SmapG φ) hA, ← lintegral_indicator_one hA,
    ← lintegral_indicator_one (measurable_SmapG φ hA)]
  have := lintegral_SmapG φ hφ (g := A.indicator 1) (measurable_one.indicator hA)
  have e : ∀ ω, (SmapG φ ⁻¹' A).indicator (1 : St × (ℝ × ℝ) → ℝ≥0∞) ω =
      A.indicator 1 (SmapG φ ω) :=
    fun ω => by by_cases h : SmapG φ ω ∈ A <;> simp [h]
  rw [lintegral_congr fun ω => e ω]; exact this

theorem measurePreserving_Smap : MeasurePreserving Smap mS mS :=
  measurePreserving_SmapG step fun a => (step_injective (a + 1)).bijective_of_finite

end RiemannCurve
