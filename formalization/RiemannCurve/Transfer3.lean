import RiemannCurve.Transfer2

/-! # The transfer, part 3: codings, the coding tree and the mass of cylinders

A *coding* is a family of positive sub-probability vectors `π_n(s, z)` of digits with a uniform
bound on the oscillation of `log π_n` and a common modulus of continuity on bounded sets.  The
products of the coding probabilities along the words of a tree sum to at most one, which bounds
the length of any set of points whose words have large products. -/
noncomputable section
namespace RiemannCurve
open MeasureTheory Set Metric Filter Real Finset
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A coding of the digits. -/
structure Coding (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] where
  pr : ℕ → St × ℝ × E → ℝ
  meas : ∀ n, Measurable (pr n)
  pos : ∀ n p, 0 < pr n p
  sum : ∀ p, ∑' n, ENNReal.ofReal (pr n p) ≤ 1
  osc : ∃ C, ∀ n p p', |log (pr n p) - log (pr n p')| ≤ C
  modulus : ∀ R ε : ℝ, 0 < ε → ∃ δ > 0, ∀ n k y z z', y ∈ Icc (0 : ℝ) 1 → ‖z‖ ≤ R → ‖z'‖ ≤ R →
    ‖z - z'‖ < δ → |log (pr n (k, y, z)) - log (pr n (k, y, z'))| < ε
  ymod : ∀ R ε : ℝ, 0 < ε → ∃ δ > 0, ∀ n k y y' z z', y ∈ Icc (0 : ℝ) 1 → y' ∈ Icc (0 : ℝ) 1 →
    ‖z‖ ≤ R → ‖z'‖ ≤ R → |y - y'| < δ → ‖z - z'‖ < δ →
      |log (pr n (k, y, z)) - log (pr n (k, y', z'))| < ε
  bound : ∃ C, ∀ n p, |-log (pr n p)| ≤ C + 2 * log ((n : ℝ) + 2)

theorem continuous_psiC (K : ℕ) (η : ℝ) (g : St → ℕ → ℝ × E → ℝ) (hg : ∀ k c, Continuous (g k c))
    (c : ℕ) (k : St) : Continuous fun q : ℝ × E => psiC K η g c (k, q.1, q.2) := by
  have hh : ∀ c, Continuous fun q : ℝ × E => hcl g c (k, q.1, q.2) := fun c =>
    continuous_const.max (continuous_const.min ((hg k c).comp (continuous_fst.prodMk continuous_snd)))
  unfold psiC Ssum
  refine ((continuous_const.mul (hh _)).div (continuous_const.max
    (continuous_finset_sum _ fun c _ => hh c)) fun q => ?_).add continuous_const
  exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

theorem psiC_le_one {K : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1) (g : St → ℕ → ℝ × E → ℝ) (c : ℕ)
    (p : St × ℝ × E) : psiC K η g c p ≤ 1 := by
  unfold psiC
  have h1 : (0 : ℝ) < max 1 (Ssum K g p) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h2 : (1 - η) * hcl g c p / max 1 (Ssum K g p) ≤ 1 - η := by
    rw [div_le_iff₀ h1]
    exact mul_le_mul (le_refl _) ((hcl_mem g c p).2.trans (le_max_left _ _)) (hcl_mem g c p).1 (by linarith)
  have h3 : η / ((K : ℝ) + 1) ≤ η := div_le_self hη0 (by have := (K.cast_nonneg : (0 : ℝ) ≤ K); linarith)
  linarith

theorem log_psiD_sub (K : ℕ) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1) (g : St → ℕ → ℝ × E → ℝ) (n : ℕ)
    (p p' : St × ℝ × E) :
    log (psiD K η g n p) - log (psiD K η g n p') =
      log (psiC K η g (min n K) p) - log (psiC K η g (min n K) p') := by
  have hm : 0 < η / ((K : ℝ) + 1) := by positivity
  have h1 := lt_of_lt_of_le hm (psiC_ge (K := K) hη g (min n K) p)
  have h2 := lt_of_lt_of_le hm (psiC_ge (K := K) hη g (min n K) p')
  unfold psiD
  rw [log_mul h1.ne' (vw_pos K n).ne', log_mul h2.ne' (vw_pos K n).ne']; ring

/-- **The codings `psiD` are codings.** -/
def codingD (K : ℕ) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) (g : St → ℕ → ℝ × E → ℝ)
    (hg : ∀ k c, Continuous (g k c)) : Coding E where
  pr := psiD K η g
  meas := measurable_psiD K η g hg
  pos := psiD_pos hη0 (by linarith) g
  sum := tsum_psiD_le hη0.le (by linarith) g
  osc := by
    refine ⟨log (((K : ℝ) + 1) / η), fun n p p' => ?_⟩
    have hη1 : η ≤ 1 := by linarith
    have hm : 0 < η / ((K : ℝ) + 1) := by positivity
    rw [log_psiD_sub K hη0 hη1]
    have a1 := psiC_ge (K := K) hη1 g (min n K) p
    have a2 := psiC_ge (K := K) hη1 g (min n K) p'
    have b1 := psiC_le_one (K := K) hη0.le hη1 g (min n K) p
    have b2 := psiC_le_one (K := K) hη0.le hη1 g (min n K) p'
    have hl : log (((K : ℝ) + 1) / η) = -log (η / ((K : ℝ) + 1)) := by
      rw [← log_inv, inv_div]
    rw [hl, abs_le]
    have c1 := log_le_log hm a1
    have c2 := log_le_log hm a2
    have d1 := log_nonpos (lt_of_lt_of_le hm a1).le b1
    have d2 := log_nonpos (lt_of_lt_of_le hm a2).le b2
    constructor <;> linarith
  modulus := by
    intro R ε hε
    obtain ⟨δ, hδ, h⟩ := (show ∃ δ > 0, ∀ n k y y' z z', y ∈ Icc (0 : ℝ) 1 → y' ∈ Icc (0 : ℝ) 1 →
        ‖z‖ ≤ R → ‖z'‖ ≤ R → |y - y'| < δ → ‖z - z'‖ < δ →
          |log (psiD K η g n (k, y, z)) - log (psiD K η g n (k, y', z'))| < ε from by
      have hη1 : η ≤ 1 := by linarith
      have hm : 0 < η / ((K : ℝ) + 1) := by positivity
      have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) R) :=
        isCompact_Icc.prod (isCompact_closedBall _ _)
      have hu : ∀ kc : St × Fin (K + 1), ∃ δ > 0, ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) R,
          ∀ b ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) R, dist a b < δ →
            dist (log (psiC K η g kc.2 (kc.1, a.1, a.2))) (log (psiC K η g kc.2 (kc.1, b.1, b.2))) < ε := by
        intro kc
        have hc : Continuous fun q : ℝ × E => log (psiC K η g kc.2 (kc.1, q.1, q.2)) :=
          (continuous_psiC K η g hg kc.2 kc.1).log fun q =>
            (lt_of_lt_of_le hm (psiC_ge (K := K) hη1 g _ _)).ne'
        exact Metric.uniformContinuousOn_iff.1 (hcomp.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
      choose δ hδ hδu using hu
      refine ⟨Finset.univ.inf' Finset.univ_nonempty δ, (Finset.lt_inf'_iff _).2 fun kc _ => hδ kc,
        fun n k y y' z z' hy hy' hz hz' hyy hzz => ?_⟩
      have hc : min n K < K + 1 := Nat.lt_succ_of_le (min_le_right _ _)
      set kc : St × Fin (K + 1) := (k, ⟨min n K, hc⟩)
      have hle : Finset.univ.inf' Finset.univ_nonempty δ ≤ δ kc := Finset.inf'_le _ (Finset.mem_univ _)
      rw [log_psiD_sub K hη0 hη1]
      have := hδu kc (y, z) ⟨hy, mem_closedBall_zero_iff.2 hz⟩ (y', z') ⟨hy', mem_closedBall_zero_iff.2 hz'⟩
        (by
          rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
          exact max_lt (hyy.trans_le hle) (hzz.trans_le hle))
      rwa [Real.dist_eq] at this)
    exact ⟨δ, hδ, fun n k y z z' hy hz hz' hzz => h n k y y z z' hy hy hz hz' (by simpa using hδ) hzz⟩
  ymod := by
    intro R ε hε
    have hη1 : η ≤ 1 := by linarith
    have hm : 0 < η / ((K : ℝ) + 1) := by positivity
    have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) R) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    have hu : ∀ kc : St × Fin (K + 1), ∃ δ > 0, ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) R,
        ∀ b ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) R, dist a b < δ →
          dist (log (psiC K η g kc.2 (kc.1, a.1, a.2))) (log (psiC K η g kc.2 (kc.1, b.1, b.2))) < ε := by
      intro kc
      have hc : Continuous fun q : ℝ × E => log (psiC K η g kc.2 (kc.1, q.1, q.2)) :=
        (continuous_psiC K η g hg kc.2 kc.1).log fun q =>
          (lt_of_lt_of_le hm (psiC_ge (K := K) hη1 g _ _)).ne'
      exact Metric.uniformContinuousOn_iff.1 (hcomp.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
    choose δ hδ hδu using hu
    refine ⟨Finset.univ.inf' Finset.univ_nonempty δ, (Finset.lt_inf'_iff _).2 fun kc _ => hδ kc,
      fun n k y y' z z' hy hy' hz hz' hyy hzz => ?_⟩
    have hc : min n K < K + 1 := Nat.lt_succ_of_le (min_le_right _ _)
    set kc : St × Fin (K + 1) := (k, ⟨min n K, hc⟩)
    have hle : Finset.univ.inf' Finset.univ_nonempty δ ≤ δ kc := Finset.inf'_le _ (Finset.mem_univ _)
    rw [log_psiD_sub K hη0 hη1]
    have := hδu kc (y, z) ⟨hy, mem_closedBall_zero_iff.2 hz⟩ (y', z') ⟨hy', mem_closedBall_zero_iff.2 hz'⟩
      (by
        rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
        exact max_lt (hyy.trans_le hle) (hzz.trans_le hle))
    rwa [Real.dist_eq] at this
  bound := ⟨log (((K : ℝ) + 1) / η), abs_neg_log_psiD_le hη0 hη g⟩

/-! ### The coding cost along orbits -/

/-- The coding cost of the digit at `ω`. -/
def Gπ (C : Coding E) (P : ℂ →L[ℝ] E) (ω : Om) : ℝ := -log (C.pr (aOf ω - 1) (obsMap P ω))

theorem measurable_Gπ (C : Coding E) (P : ℂ →L[ℝ] E) : Measurable (Gπ C P) := by
  have h0 : Measurable fun q : ℕ × (St × ℝ × E) => -log (C.pr q.1 q.2) :=
    measurable_from_prod_countable_right fun n => by
      have := (Real.measurable_log.comp (C.meas n)).neg
      exact this
  have h1 := h0.comp ((measurable_aOf.sub_const 1).prodMk (measurable_obsMap P))
  exact h1

theorem integrable_Gπ (C : Coding E) (P : ℂ →L[ℝ] E) : Integrable (Gπ C P) mS := by
  obtain ⟨B, hB⟩ := C.bound
  refine ((integrable_const B).add (integrable_log_digit.const_mul 2)).mono'
    (measurable_Gπ C P).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  refine (hB _ _).trans ?_
  have := log_digit_sub_le ω
  simp only [Pi.add_apply]; linarith

/-- The observation is Lipschitz in the parameter `y`. -/
theorem norm_obsV_sub_le (P : ℂ →L[ℝ] E) (k : St) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {y y' : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    ‖obsV P (k, (x, y)) - obsV P (k, (x, y'))‖ ≤ BG P 1 * |y - y'| := by
  set φ : ℝ → E := fun y => P (omap k (Dn 0 k.i y x))
  have hφ : ∀ y ∈ Icc (0 : ℝ) 1, φ y = obsV P (k, (x, y)) := fun y hy => by
    simp only [φ, obsV]
    rw [Fy0_eq_fS hy hx, fS, Dn_zero_eq k.i ⟨hy.1, hy.2⟩ hx]
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (P (omap k (Dn 1 k.i t x))) (Icc 0 1) t := fun t ht =>
    ((P.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_omapDn k 0 (by
      constructor <;> linarith [ht.1, ht.2]) hx))).hasDerivWithinAt
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖P (omap k (Dn 1 k.i t x))‖ ≤ BG P 1 := fun t ht => by
    have e : omap k (Dn 1 k.i t x) = Fy 1 k t x := by
      rw [Fy, clamp01_of_mem ht, clamp01_of_mem hx]
    rw [e]; exact norm_fG_le P 1 k t x
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hy' hy
  rw [hφ y hy, hφ y' hy', Real.norm_eq_abs] at h
  exact h

theorem Gπ_reg (C : Coding E) (P : ℂ →L[ℝ] E) :
    ∀ ε > 0, ∃ δ > 0, ∀ k x y y', Irr x → y ∈ Icc (0 : ℝ) 1 → y' ∈ Icc (0 : ℝ) 1 →
      |y - y'| < δ → |Gπ C P (k, (x, y)) - Gπ C P (k, (x, y'))| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := C.ymod (Rb P) ε hε
  have hB := BG_nonneg P 1
  refine ⟨δ / (1 + BG P 1), by positivity, fun k x y y' hx hy hy' hyy => ?_⟩
  have hδ' : δ / (1 + BG P 1) ≤ δ := div_le_self hδ.le (by linarith)
  have hV := norm_obsV_sub_le P k ⟨hx.1.1.le, hx.1.2.le⟩ hy hy'
  have hz : ‖obsV P (k, (x, y)) - obsV P (k, (x, y'))‖ < δ := by
    refine hV.trans_lt ?_
    calc BG P 1 * |y - y'| ≤ BG P 1 * (δ / (1 + BG P 1)) := mul_le_mul_of_nonneg_left hyy.le hB
      _ < δ := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  have := h (gdig x - 1) k y y' _ _ hy hy' (norm_obsV_le' P _) (norm_obsV_le' P _) (hyy.trans_le hδ') hz
  simp only [Gπ, aOf, obsMap]
  rw [abs_sub_comm, neg_sub_neg]
  exact this

/-- **Coding costs along the orbit from `y = 0`.** -/
theorem ae_coding_avg (C : Coding E) (P : ℂ →L[ℝ] E) (k : St) :
    ∀ᵐ x ∂(volume.restrict U01),
      Tendsto (fun n => birkhoffAverage ℝ Smap (Gπ C P) n (k, (x, 0))) atTop
        (𝓝 (∫ ω, Gπ C P ω ∂mS)) :=
  ae_avg_zero (integrable_Gπ C P) (measurable_Gπ C P) (Gπ_reg C P) k

/-! ### The coding tree -/

/-- Words of length `n` with digits at least one. -/
def Wrd (n : ℕ) : Set (List ℕ) := {u | u.length = n ∧ Digits u}

theorem mem_Wrd {n : ℕ} {u : List ℕ} : u ∈ Wrd n ↔ u.length = n ∧ Digits u := Iff.rfl

/-- The product of node probabilities along `w` from the node `v`. -/
def Pw (ρ : List ℕ → ℕ → ℝ) (v w : List ℕ) : ℝ :=
  ∏ j ∈ range w.length, ρ (v ++ w.take j) (w.getD j 0)

theorem Pw_append (ρ : List ℕ → ℕ → ℝ) (v w : List ℕ) (a : ℕ) :
    Pw ρ v (w ++ [a]) = Pw ρ v w * ρ (v ++ w) a := by
  unfold Pw
  rw [List.length_append, List.length_singleton, prod_range_succ]
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    have hj' : j < w.length := mem_range.1 hj
    rw [List.take_append_of_le_length hj'.le, List.getD_append _ _ _ _ hj']
  · rw [List.take_append_of_le_length le_rfl, List.take_length, List.getD_append_right _ _ _ _ le_rfl,
      Nat.sub_self]; rfl

theorem Pw_nonneg {ρ : List ℕ → ℕ → ℝ} (hρ : ∀ w a, 0 ≤ ρ w a) (v w : List ℕ) : 0 ≤ Pw ρ v w :=
  prod_nonneg fun _ _ => hρ _ _

theorem digits_append_iff {u : List ℕ} {a : ℕ} : Digits (u ++ [a]) ↔ Digits u ∧ 1 ≤ a := by
  simp only [Digits, List.mem_append, List.mem_singleton]
  constructor
  · intro h; exact ⟨fun b hb => h b (Or.inl hb), h a (Or.inr rfl)⟩
  · rintro ⟨h1, h2⟩ b (hb | rfl); exacts [h1 b hb, h2]

/-- **The tree sum**: the products along the words of length `n` sum to at most one. -/
theorem tree_sum {ρ : List ℕ → ℕ → ℝ} (hρ0 : ∀ w a, 0 ≤ ρ w a)
    (hρ1 : ∀ w, ∑' a, ENNReal.ofReal (ρ w (a + 1)) ≤ 1) (v : List ℕ) :
    ∀ n, ∑' w, (Wrd n).indicator (fun w => ENNReal.ofReal (Pw ρ v w)) w ≤ 1
  | 0 => by
    have : ∀ w : List ℕ, (Wrd 0).indicator (fun w => ENNReal.ofReal (Pw ρ v w)) w =
        if w = [] then 1 else 0 := fun w => by
      by_cases hw : w = []
      · subst hw; simp [Wrd, Digits, Pw]
      · rw [if_neg hw, indicator_of_notMem]; simp only [Wrd, mem_setOf_eq, List.length_eq_zero_iff]
        exact fun h => hw h.1
    simp only [this, tsum_ite_eq, le_refl]
  | n + 1 => by
    have hinj : Function.Injective fun p : List ℕ × ℕ => p.1 ++ [p.2] := by
      intro p q h
      simp only at h
      have := List.append_inj' h rfl
      exact Prod.ext this.1 (List.singleton_inj.1 this.2)
    have hsupp : Function.support ((Wrd (n + 1)).indicator fun w => ENNReal.ofReal (Pw ρ v w)) ⊆
        range fun p : List ℕ × ℕ => p.1 ++ [p.2] := by
      intro w hw
      have hw' : w ∈ Wrd (n + 1) := by
        by_contra h; exact hw (indicator_of_notMem h _)
      have hne : w ≠ [] := by intro h; rw [h] at hw'; simp [Wrd] at hw'
      exact ⟨(w.dropLast, w.getLast hne), List.dropLast_append_getLast hne⟩
    rw [← hinj.tsum_eq hsupp, ENNReal.tsum_prod (f := fun u a =>
      (Wrd (n + 1)).indicator (fun w => ENNReal.ofReal (Pw ρ v w)) (u ++ [a]))]
    calc ∑' u, ∑' a, (Wrd (n + 1)).indicator (fun w => ENNReal.ofReal (Pw ρ v w)) (u ++ [a])
        ≤ ∑' u, (Wrd n).indicator (fun w => ENNReal.ofReal (Pw ρ v w)) u := by
          refine ENNReal.tsum_le_tsum fun u => ?_
          by_cases hu : u ∈ Wrd n
          · rw [indicator_of_mem hu]
            have e : ∀ a, (Wrd (n + 1)).indicator (fun w => ENNReal.ofReal (Pw ρ v w)) (u ++ [a]) =
                ENNReal.ofReal (Pw ρ v u) * (if 1 ≤ a then ENNReal.ofReal (ρ (v ++ u) a) else 0) := fun a => by
              by_cases ha : 1 ≤ a
              · rw [if_pos ha, indicator_of_mem, Pw_append, ENNReal.ofReal_mul (Pw_nonneg hρ0 _ _)]
                exact mem_Wrd.2 ⟨by rw [List.length_append, (mem_Wrd.1 hu).1]; rfl,
                  digits_append_iff.2 ⟨(mem_Wrd.1 hu).2, ha⟩⟩
              · rw [if_neg ha, mul_zero, indicator_of_notMem]
                exact fun h => ha (digits_append_iff.1 (mem_Wrd.1 h).2).2
            simp only [e]
            rw [ENNReal.tsum_mul_left]
            refine mul_le_of_le_one_right' ?_
            rw [tsum_eq_zero_add' ENNReal.summable]
            have h1 : ∀ a : ℕ, (if 1 ≤ a + 1 then ENNReal.ofReal (ρ (v ++ u) (a + 1)) else 0) =
                ENNReal.ofReal (ρ (v ++ u) (a + 1)) := fun a => if_pos (by omega)
            simp only [h1, show ¬ (1 ≤ (0 : ℕ)) from by omega, if_false, zero_add]
            exact hρ1 (v ++ u)
          · rw [indicator_of_notMem hu]
            refine le_of_eq (ENNReal.tsum_eq_zero.2 fun a => indicator_of_notMem ?_ _)
            intro h
            exact hu (mem_Wrd.2 ⟨by have := (mem_Wrd.1 h).1; rw [List.length_append, List.length_singleton] at this; omega,
              (digits_append_iff.1 (mem_Wrd.1 h).2).1⟩)
      _ ≤ 1 := tree_sum hρ0 hρ1 v n

/-- The word of a point determines the digits. -/
theorem getD_wordOf : ∀ (n j : ℕ) (x : ℝ), j < n → (wordOf n x).getD j 0 = gdig (gauss^[j] x)
  | n + 1, 0, x, _ => rfl
  | n + 1, j + 1, x, h => by
    rw [wordOf, List.getD_cons_succ, getD_wordOf n j (gauss x) (by omega), Function.iterate_succ_apply]

theorem volume_cyl_le {u : List ℕ} (hd : Digits u) :
    volume (Cyl u) ≤ ENNReal.ofReal (1 / (mQ u : ℝ) ^ 2) := by
  rw [cyl_eq hd, Real.volume_interval, length_image hd zero_le_one]
  refine ENNReal.ofReal_le_ofReal ?_
  exact clen_le hd zero_le_one

/-- **The mass of points with large products.** -/
theorem mass_from_prefix {ρ : List ℕ → ℕ → ℝ} (hρ0 : ∀ w a, 0 ≤ ρ w a)
    (hρ1 : ∀ w, ∑' a, ENNReal.ofReal (ρ w (a + 1)) ≤ 1) (v : List ℕ) (m n : ℕ) {T M : ℝ}
    (hT : 0 < T) (S : Set ℝ)
    (hS : ∀ x ∈ S, Irr x ∧ wordOf m x = v ∧ T ≤ (mQ (wordOf (m + n) x) : ℝ) ^ 2 ∧
      exp (-M) ≤ Pw ρ v ((wordOf (m + n) x).drop m)) :
    volume S ≤ ENNReal.ofReal (exp M / T) := by
  classical
  set B : List ℕ → Set ℝ := fun w =>
    if w ∈ Wrd n ∧ Digits (v ++ w) ∧ T ≤ (mQ (v ++ w) : ℝ) ^ 2 ∧ exp (-M) ≤ Pw ρ v w then Cyl (v ++ w) else ∅
  have hsub : S ⊆ ⋃ w, B w := by
    intro x hx
    obtain ⟨hirr, hv, hT', hP⟩ := hS x hx
    set w := (wordOf (m + n) x).drop m
    have hu : wordOf (m + n) x = v ++ w := by
      rw [← hv, wordOf_take (m + n) m x (by omega), List.take_append_drop]
    have hd := digits_wordOf (m + n) hirr
    refine mem_iUnion.2 ⟨w, ?_⟩
    have hw : w ∈ Wrd n := by
      refine mem_Wrd.2 ⟨by simp [w, length_wordOf], fun a ha => hd a (List.mem_of_mem_drop ha)⟩
    simp only [B]
    rw [hu] at hd hT'
    rw [if_pos ⟨hw, hd, hT', hP⟩, ← hu]
    exact mem_cyl_wordOf _ hirr
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  have hterm : ∀ w, volume (B w) ≤ ENNReal.ofReal (exp M / T) *
      (Wrd n).indicator (fun w => ENNReal.ofReal (Pw ρ v w)) w := by
    intro w
    simp only [B]
    split_ifs with h
    · rw [indicator_of_mem h.1, ← ENNReal.ofReal_mul (by positivity)]
      refine (volume_cyl_le h.2.1).trans (ENNReal.ofReal_le_ofReal ?_)
      have hq : 0 < (mQ (v ++ w) : ℝ) ^ 2 := by
        have := mQ_pos h.2.1; positivity
      rw [div_le_iff₀ hq]
      have hP := h.2.2.2
      have h1 : 1 ≤ exp M * Pw ρ v w := by
        have := mul_le_mul_of_nonneg_left hP (exp_pos M).le
        rwa [← exp_add, add_neg_cancel, exp_zero] at this
      calc 1 ≤ exp M * Pw ρ v w := h1
        _ = exp M / T * Pw ρ v w * T := by field_simp
        _ ≤ exp M / T * Pw ρ v w * (mQ (v ++ w) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left h.2.2.1 (by have := Pw_nonneg hρ0 v w; positivity)
    · simp
  calc ∑' w, volume (B w) ≤ ∑' w, ENNReal.ofReal (exp M / T) *
        (Wrd n).indicator (fun w => ENNReal.ofReal (Pw ρ v w)) w := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (exp M / T) * ∑' w, (Wrd n).indicator (fun w => ENNReal.ofReal (Pw ρ v w)) w :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (exp M / T) * 1 := by gcongr; exact tree_sum hρ0 hρ1 v n
    _ = _ := mul_one _

end RiemannCurve
