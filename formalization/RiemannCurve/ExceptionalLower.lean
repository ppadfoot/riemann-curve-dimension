import RiemannCurve.ExceptionalUpper
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # The exceptional set: the lower bound `dim E ≥ 1/3`

The image of Lebesgue measure on `[0,1)` under `s ↦ X(s)/2` gives mass at most `3 · 3^{-F(n)}`
to every ball of radius `3^{-n}/2`, where `F(n)` counts the free digits below `n`, and
`F(n) ≥ (1/3 - ε) n` eventually. -/
noncomputable section
namespace RiemannCurve
open Set Metric MeasureTheory Filter Topology
open scoped ENNReal NNReal
open Classical

/-! ## Free digits are read off `⌊3^N s⌋` -/

/-- `⌊3^N s⌋₊`. -/
def Wn (N : ℕ) (s : ℝ) : ℕ := ⌊(3 : ℝ) ^ N * s⌋₊

theorem Wn_div (s : ℝ) {a b : ℕ} (hab : a ≤ b) : Wn a s = Wn b s / 3 ^ (b - a) := by
  unfold Wn
  rw [← Nat.floor_div_natCast]
  congr 1
  push_cast
  rw [show b = a + (b - a) by omega, pow_add]
  field_simp
  congr 2; omega

theorem Wn_succ (s : ℝ) (N : ℕ) : Wn (N + 1) s = 3 * Wn N s + Wn (N + 1) s % 3 := by
  rw [Wn_div s (Nat.le_succ N), show N + 1 - N = 1 by omega, pow_one]
  exact (Nat.div_add_mod _ 3).symm

theorem tdig_eq (i : ℕ) (s : ℝ) : tdig i s = Wn (i + 1) s % 3 := rfl

theorem Wn_zero {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : Wn 0 s = 0 := by
  unfold Wn; rw [pow_zero, one_mul]; exact Nat.floor_eq_zero.mpr hs.2

theorem Fc_succ (n : ℕ) : Fc (n + 1) = Fc n + if Forced n then 0 else 1 := by
  unfold Fc
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : Forced n
  · simp [h]
  · rw [if_pos h, if_neg h, Finset.card_insert_of_notMem (by simp)]

theorem Fc_le (n : ℕ) : Fc n ≤ n :=
  (Finset.card_filter_le _ _).trans (Finset.card_range n).le

/-- The prefix numerator determines `⌊3^{F(n)} s⌋` for `s ∈ [0, 1)`. -/
theorem Wn_of_P : ∀ (n : ℕ) {s s' : ℝ}, s ∈ Ico (0 : ℝ) 1 → s' ∈ Ico (0 : ℝ) 1 →
    P s n = P s' n → Wn (Fc n) s = Wn (Fc n) s'
  | 0, s, s', hs, hs', _ => by simp [Fc, Wn_zero hs, Wn_zero hs']
  | n + 1, s, s', hs, hs', h => by
    rw [P_succ, P_succ] at h
    have hd := dig_le_two s n
    have hd' := dig_le_two s' n
    have hP : P s n = P s' n := by omega
    have hdig : dig s n = dig s' n := by omega
    have ih := Wn_of_P n hs hs' hP
    rw [Fc_succ]
    by_cases hf : Forced n
    · simp only [hf, if_true, add_zero]; exact ih
    · simp only [hf, if_false]
      have e1 : dig s n = Wn (Fc n + 1) s % 3 := by
        unfold dig nextD
        rw [if_neg (fun hst => hf (by obtain ⟨j, hj⟩ := hst; exact ⟨j, by omega, by
          have := four_le_kk j; omega⟩)), if_neg hf]
        rfl
      have e2 : dig s' n = Wn (Fc n + 1) s' % 3 := by
        unfold dig nextD
        rw [if_neg (fun hst => hf (by obtain ⟨j, hj⟩ := hst; exact ⟨j, by omega, by
          have := four_le_kk j; omega⟩)), if_neg hf]
        rfl
      rw [Wn_succ s, Wn_succ s', ih, ← e1, ← e2, hdig]

/-! ## Measurability -/

/-- The digits up to `n` depend only on the first `n + 1` ternary digits of `s`. -/
theorem pre_of_tdig : ∀ (n : ℕ) {s s' : ℝ}, (∀ i ≤ n, tdig i s = tdig i s') → pre s n = pre s' n
  | 0, _, _, _ => rfl
  | n + 1, s, s', h => by
    have ih := pre_of_tdig n (fun i hi => h i (by omega))
    rw [pre, pre, ih]
    congr 2
    unfold nextD
    rw [h (Fc n) ((Fc_le n).trans (by omega))]

theorem measurable_tdig (i : ℕ) : Measurable (tdig i) := by
  unfold tdig
  exact (measurable_from_top (f := fun k : ℕ => k % 3)).comp
    (Nat.measurable_floor.comp (measurable_const_mul _))

theorem measurable_dig (n : ℕ) : Measurable (fun s => dig s n) := by
  set T : ℝ → (Fin (n + 1) → ℕ) := fun s i => tdig i s with hT
  have hTm : Measurable T := measurable_pi_lambda _ (fun i => measurable_tdig i)
  have hfac : ∀ s s', T s = T s' → dig s n = dig s' n := by
    intro s s' h
    have h' : ∀ i ≤ n, tdig i s = tdig i s' := fun i hi => congrFun h ⟨i, by omega⟩
    unfold dig nextD
    rw [pre_of_tdig n h', h' (Fc n) (Fc_le n)]
  set G : (Fin (n + 1) → ℕ) → ℕ := fun v => if h : ∃ s, T s = v then dig (Classical.choose h) n else 0
  have hG : (fun s => dig s n) = G ∘ T := by
    funext s
    have h : ∃ s', T s' = T s := ⟨s, rfl⟩
    simp only [Function.comp, G, dif_pos h]
    exact (hfac _ _ (Classical.choose_spec h)).symm
  rw [hG]
  exact (measurable_of_countable G).comp hTm

theorem measurable_partial (k : ℕ) :
    Measurable (fun s => ∑ n ∈ Finset.range k, (dig s n : ℝ) * (1 / 3 : ℝ) ^ (n + 1)) :=
  Finset.measurable_sum _ (fun n _ =>
    ((measurable_from_top (f := fun m : ℕ => (m : ℝ))).comp (measurable_dig n)).mul_const _)

theorem measurable_Xs : Measurable Xs := by
  refine measurable_of_tendsto_metrizable measurable_partial (tendsto_pi_nhds.mpr (fun s => ?_))
  have hs : Summable (fun n : ℕ => (dig s n : ℝ) * (1 / 3 : ℝ) ^ (n + 1)) := by
    simpa using summable_digits s 0
  exact hs.hasSum.tendsto_sum_nat

theorem measurable_psi : Measurable psi := measurable_Xs.div_const 2

/-! ## Ball bounds -/

/-- The natural measure on the exceptional set. -/
def nuE : Measure ℝ := (volume.restrict (Ico (0 : ℝ) 1)).map psi

instance : IsFiniteMeasure nuE := by
  unfold nuE
  have : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  infer_instance

theorem volume_level_set (N c : ℕ) :
    volume {s ∈ Ico (0 : ℝ) 1 | Wn N s = c} ≤ ENNReal.ofReal ((1 / 3 : ℝ) ^ N) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ N := by positivity
  have hsub : {s ∈ Ico (0 : ℝ) 1 | Wn N s = c} ⊆ Ico ((c : ℝ) / 3 ^ N) ((c + 1) / 3 ^ N) := by
    rintro s ⟨hs, hW⟩
    have := (Nat.floor_eq_iff (by have := hs.1; positivity)).mp hW
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ h3]; linarith [this.1]
    · rw [lt_div_iff₀ h3]; linarith [this.2]
  refine (measure_mono hsub).trans (le_of_eq ?_)
  rw [Real.volume_Ico]
  congr 1
  rw [one_div_pow]; field_simp; ring

theorem volume_prefix_set (n : ℕ) (w : ℤ) :
    volume {s ∈ Ico (0 : ℝ) 1 | (P s n : ℤ) = w} ≤ ENNReal.ofReal ((1 / 3 : ℝ) ^ Fc n) := by
  by_cases hne : ∃ s0 ∈ Ico (0 : ℝ) 1, (P s0 n : ℤ) = w
  · obtain ⟨s0, hs0, hw⟩ := hne
    refine (measure_mono ?_).trans (volume_level_set (Fc n) (Wn (Fc n) s0))
    rintro s ⟨hs, hP⟩
    refine ⟨hs, Wn_of_P n hs hs0 ?_⟩
    have : (P s n : ℤ) = P s0 n := by rw [hP, hw]
    exact_mod_cast this
  · push Not at hne
    have : {s ∈ Ico (0 : ℝ) 1 | (P s n : ℤ) = w} = ∅ := by
      ext s; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]; exact hne s
    rw [this, measure_empty]; exact bot_le

theorem nuE_ball_le (x : ℝ) (n : ℕ) {r : ℝ} (hrn : 2 * r ≤ (1 / 3 : ℝ) ^ n) :
    nuE (ball x r) ≤ ENNReal.ofReal (3 * (1 / 3 : ℝ) ^ Fc n) := by
  rw [nuE, Measure.map_apply measurable_psi measurableSet_ball,
    Measure.restrict_apply (measurable_psi measurableSet_ball)]
  set m : ℤ := ⌊(3 : ℝ) ^ n * (2 * x)⌋ with hm
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hsub : psi ⁻¹' ball x r ∩ Ico 0 1 ⊆
      ⋃ w ∈ ({m - 1, m, m + 1} : Finset ℤ), {s ∈ Ico (0 : ℝ) 1 | (P s n : ℤ) = w} := by
    rintro s ⟨hb, hs⟩
    rw [mem_preimage, mem_ball, Real.dist_eq] at hb
    have hX := Xs_mem s n
    have hlt : |Xs s - 2 * x| < (1 / 3 : ℝ) ^ n := by
      unfold psi at hb
      have : |Xs s - 2 * x| = 2 * |Xs s / 2 - x| := by
        rw [show Xs s - 2 * x = 2 * (Xs s / 2 - x) by ring, abs_mul, abs_two]
      rw [this]; linarith
    rw [abs_lt] at hlt
    have hpow : (3 : ℝ) ^ n * (1 / 3 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hP1 : (P s n : ℝ) ≤ (3 : ℝ) ^ n * Xs s := by
      have := hX.1; rw [div_le_iff₀ h3] at this; linarith
    have hP2 : (3 : ℝ) ^ n * Xs s ≤ P s n + 1 := by
      have := hX.2
      have e : (3 : ℝ) ^ n * ((P s n : ℝ) / 3 ^ n + (1 / 3 : ℝ) ^ n) = P s n + 1 := by
        field_simp; rw [one_div_pow]; field_simp
      nlinarith
    have hA1 : (3 : ℝ) ^ n * (2 * x) - 2 < P s n := by nlinarith
    have hA2 : (P s n : ℝ) < (3 : ℝ) ^ n * (2 * x) + 1 := by nlinarith
    have hm1 := Int.floor_le ((3 : ℝ) ^ n * (2 * x))
    have hm2 := Int.lt_floor_add_one ((3 : ℝ) ^ n * (2 * x))
    have hlo : m - 1 ≤ (P s n : ℤ) := by
      have : ((m : ℝ) - 2) < P s n := by rw [← hm] at hm1; linarith
      have : (m - 2 : ℤ) < (P s n : ℤ) := by exact_mod_cast this
      omega
    have hhi : (P s n : ℤ) ≤ m + 1 := by
      have : (P s n : ℝ) < m + 2 := by rw [← hm] at hm2; linarith
      have : (P s n : ℤ) < m + 2 := by exact_mod_cast this
      omega
    refine mem_iUnion₂.mpr ⟨(P s n : ℤ), ?_, hs, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  refine (measure_mono hsub).trans ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ w ∈ ({m - 1, m, m + 1} : Finset ℤ), volume {s ∈ Ico (0 : ℝ) 1 | (P s n : ℤ) = w}
      ≤ ∑ _w ∈ ({m - 1, m, m + 1} : Finset ℤ), ENNReal.ofReal ((1 / 3 : ℝ) ^ Fc n) :=
        Finset.sum_le_sum (fun w _ => volume_prefix_set n w)
    _ ≤ 3 * ENNReal.ofReal ((1 / 3 : ℝ) ^ Fc n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast Finset.card_le_three
    _ = ENNReal.ofReal (3 * (1 / 3 : ℝ) ^ Fc n) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; simp

/-! ## Density of free digits -/

theorem kk_ge_pow (j : ℕ) : 4 ^ (j + 1) ≤ kk j := by
  induction j with
  | zero => simp [kk]
  | succ j ih =>
    simp only [kk]
    calc 4 ^ (j + 1 + 1) ≤ 4 ^ (j + 1) * 4 ^ (j + 1) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ kk j * kk j := Nat.mul_le_mul ih ih
      _ = kk j ^ 2 := (sq _).symm

/-- Forced digits before the block `J`. -/
def Aforced (J : ℕ) : ℕ := ∑ j ∈ Finset.range J, (2 * kk j + 1)

theorem Aforced_le {J : ℕ} (hJ : 1 ≤ J) : Aforced J ≤ 3 * J * kk (J - 1) := by
  unfold Aforced
  calc ∑ j ∈ Finset.range J, (2 * kk j + 1) ≤ ∑ _j ∈ Finset.range J, 3 * kk (J - 1) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        have := kk_strictMono.monotone (show j ≤ J - 1 by omega)
        have := four_le_kk j
        omega
    _ = 3 * J * kk (J - 1) := by simp; ring

theorem forced_card_le (n J : ℕ) (hJ : n < kk (J + 1)) :
    ((Finset.range n).filter Forced).card ≤ Aforced J + min (2 * kk J + 1) (n + 1 - kk J) := by
  set B : Finset ℕ := (Finset.range n).filter (fun m => kk J ≤ m + 1 ∧ m + 1 ≤ 3 * kk J)
  have hsub : (Finset.range n).filter Forced ⊆
      (Finset.range J).biUnion (fun j => Finset.Icc (kk j - 1) (3 * kk j - 1)) ∪ B := by
    intro m hm
    obtain ⟨hmn, j, hj1, hj2⟩ := Finset.mem_filter.mp hm
    rw [Finset.mem_range] at hmn
    have hjJ : j < J + 1 := kk_strictMono.lt_iff_lt.mp (by omega)
    rcases Nat.lt_or_ge j J with h | h
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr h, ?_⟩)
      rw [Finset.mem_Icc]; omega
    · have : j = J := by omega
      subst this
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmn, hj1, hj2⟩)
  have h1 : ((Finset.range J).biUnion (fun j => Finset.Icc (kk j - 1) (3 * kk j - 1))).card ≤ Aforced J := by
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun j _ => ?_))
    rw [Nat.card_Icc]; have := four_le_kk j; omega
  have h2 : B.card ≤ 2 * kk J + 1 := by
    refine (Finset.card_le_card (fun m hm => ?_)).trans (show (Finset.Icc (kk J - 1) (3 * kk J - 1)).card ≤ _ by
      rw [Nat.card_Icc]; have := four_le_kk J; omega)
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hm
    rw [Finset.mem_Icc]; omega
  have h3 : B.card ≤ n + 1 - kk J := by
    refine (Finset.card_le_card (fun m hm => ?_)).trans (show (Finset.Ico (kk J - 1) n).card ≤ _ by
      rw [Nat.card_Ico]; omega)
    obtain ⟨hmn, h1, -⟩ := Finset.mem_filter.mp hm
    rw [Finset.mem_range] at hmn
    rw [Finset.mem_Ico]; omega
  calc ((Finset.range n).filter Forced).card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ Aforced J + min (2 * kk J + 1) (n + 1 - kk J) := add_le_add h1 (le_min h2 h3)

theorem Fc_add_forced (n : ℕ) : Fc n + ((Finset.range n).filter Forced).card = n := by
  unfold Fc
  rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.card_range]

theorem Fc_lower {n J : ℕ} (hJ1 : kk J ≤ n) (hJ2 : n < kk (J + 1)) :
    (n : ℝ) / 3 - Aforced J - 2 ≤ Fc n := by
  have hF := forced_card_le n J hJ2
  have hsum := Fc_add_forced n
  rcases le_or_gt (n + 1) (3 * kk J) with h | h
  · have hmin : min (2 * kk J + 1) (n + 1 - kk J) ≤ n + 1 - kk J := min_le_right _ _
    have hFc : kk J ≤ Fc n + 1 + Aforced J := by omega
    have : ((n : ℝ) + 1) / 3 ≤ kk J := by
      rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : n + 1 ≤ kk J * 3)
    have : (kk J : ℝ) ≤ Fc n + 1 + Aforced J := by exact_mod_cast hFc
    linarith
  · have hmin : min (2 * kk J + 1) (n + 1 - kk J) ≤ 2 * kk J + 1 := min_le_left _ _
    have hFc : n ≤ Fc n + Aforced J + 2 * kk J + 1 := by omega
    have h' : (3 : ℝ) * kk J < n + 1 := by exact_mod_cast h
    have : (n : ℝ) ≤ Fc n + Aforced J + 2 * kk J + 1 := by exact_mod_cast hFc
    linarith

theorem density_free {ε : ℝ} (hε : 0 < ε) : ∃ N0 : ℕ, ∀ n ≥ N0, (1 / 3 - ε) * n ≤ Fc n := by
  obtain ⟨J1, hJ1⟩ := pow_unbounded_of_one_lt (6 / ε) (by norm_num : (1 : ℝ) < 2)
  set J0 := J1 + 1
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / ε)
  refine ⟨max (kk J0) M, fun n hn => ?_⟩
  have hnk : kk J0 ≤ n := le_of_max_le_left hn
  have hnM : M ≤ n := le_of_max_le_right hn
  set J := Nat.findGreatest (fun j => kk j ≤ n) n with hJdef
  have hJ0n : J0 ≤ n := by have := le_kk J0; omega
  have hJge : J0 ≤ J := Nat.le_findGreatest hJ0n hnk
  have hJk : kk J ≤ n := Nat.findGreatest_spec (P := fun j => kk j ≤ n) hJ0n hnk
  have hJk' : n < kk (J + 1) := by
    by_cases h : J + 1 ≤ n
    · exact not_le.mp (Nat.findGreatest_is_greatest (P := fun j => kk j ≤ n) (Nat.lt_succ_self J) h)
    · have := le_kk (J + 1); omega
  have hlow := Fc_lower hJk hJk'
  -- `Aforced J ≤ (ε / 2) n`
  have hJ1' : 1 ≤ J := by omega
  have hkkJ : kk J = kk (J - 1) ^ 2 := by
    have : J = (J - 1) + 1 := by omega
    conv_lhs => rw [this]
    rfl
  have h4 : ((J : ℝ)) * 2 ^ J ≤ 4 ^ J := by
    have h2J : (J : ℝ) ≤ 2 ^ J := by exact_mod_cast (Nat.lt_two_pow_self).le
    calc (J : ℝ) * 2 ^ J ≤ 2 ^ J * 2 ^ J := mul_le_mul_of_nonneg_right h2J (by positivity)
      _ = 4 ^ J := by rw [← mul_pow]; norm_num
  have h6 : 6 / ε ≤ (2 : ℝ) ^ J := by
    refine hJ1.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hkkJ1 : (4 : ℝ) ^ J ≤ kk (J - 1) := by
    have := kk_ge_pow (J - 1)
    rw [show J - 1 + 1 = J by omega] at this
    exact_mod_cast this
  have hA : (Aforced J : ℝ) ≤ ε / 2 * n := by
    have hA1 : (Aforced J : ℝ) ≤ 3 * J * kk (J - 1) := by exact_mod_cast Aforced_le hJ1'
    have hk0 : (0 : ℝ) ≤ kk (J - 1) := by positivity
    have : (3 : ℝ) * J * kk (J - 1) ≤ ε / 2 * kk J := by
      rw [hkkJ]; push_cast
      have h6' : 6 * (J : ℝ) ≤ ε * kk (J - 1) := by
        have : 6 / ε * J ≤ (2 : ℝ) ^ J * J := mul_le_mul_of_nonneg_right h6 (by positivity)
        have e : 6 / ε * J * ε = 6 * J := by field_simp
        nlinarith
      nlinarith
    have hkn : (kk J : ℝ) ≤ n := by exact_mod_cast hJk
    nlinarith
  have hn4 : 4 / ε ≤ n := by
    have : (M : ℝ) ≤ n := by exact_mod_cast hnM
    linarith
  have h2 : 2 ≤ ε / 2 * n := by
    rw [div_le_iff₀ hε] at hn4; nlinarith
  nlinarith

/-! ## Small balls and the lower bound -/

theorem smallBalls_nuE : SmallBalls nuE (1 / 3) := by
  intro s hs0 hs
  set ε : ℝ := (1 / 3 - s) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  set t : ℝ := 1 / 3 - ε with ht
  have hst : s < t := by rw [ht, hε]; linarith
  have ht0 : 0 < t := by linarith
  obtain ⟨N0, hN0⟩ := density_free hεpos
  refine Eventually.of_forall (fun x => ?_)
  -- the constants
  set K : ℝ := 3 * 6 ^ t with hK
  have hK0 : 0 < K := by positivity
  have hlim : Tendsto (fun r : ℝ => K * r ^ (t - s)) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuous_rpow_const (by linarith : 0 ≤ t - s)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Real.zero_rpow (by linarith : t - s ≠ 0)] using this.const_mul K
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * (3 ^ N0 + 1)) by positivity),
    hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hKr
  have hr0 : 0 < r := hr.1
  set M : ℕ := ⌊1 / (2 * r)⌋₊ with hMdef
  have hM1 : (3 : ℝ) ^ N0 + 1 ≤ 1 / (2 * r) := by
    have := hr.2
    rw [lt_div_iff₀ (by positivity)] at this
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hMge : 3 ^ N0 ≤ M := by
    have : ((3 ^ N0 : ℕ) : ℝ) ≤ 1 / (2 * r) := by push_cast; linarith
    exact Nat.le_floor this
  have hM0 : M ≠ 0 := by have := Nat.one_le_pow N0 3 (by norm_num); omega
  set n : ℕ := Nat.log 3 M with hndef
  have hnN0 : N0 ≤ n := Nat.le_log_of_pow_le (by norm_num) hMge
  have hpow1 : (3 : ℝ) ^ n ≤ 1 / (2 * r) := by
    have h1 : 3 ^ n ≤ M := Nat.pow_log_le_self 3 hM0
    have h2 : (M : ℝ) ≤ 1 / (2 * r) := Nat.floor_le (by positivity)
    have : ((3 ^ n : ℕ) : ℝ) ≤ M := by exact_mod_cast h1
    push_cast at this; linarith
  have hpow2 : 1 / (2 * r) < (3 : ℝ) ^ (n + 1) := by
    have h1 : M < 3 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
    have h2 : 1 / (2 * r) < M + 1 := Nat.lt_floor_add_one _
    have : ((M : ℕ) : ℝ) + 1 ≤ ((3 ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this; linarith
  have h2r : 2 * r ≤ (1 / 3 : ℝ) ^ n := by
    rw [one_div_pow, le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hpow1; linarith
  have h3n : (1 / 3 : ℝ) ^ n ≤ 6 * r := by
    rw [one_div_pow, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hpow2
    rw [pow_succ] at hpow2; nlinarith
  have hball := nuE_ball_le x n h2r
  have hFc := hN0 n hnN0
  have hfin : nuE (ball x r) ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin] at hball
  have hb := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hball
  calc (nuE (ball x r)).toReal ≤ 3 * (1 / 3 : ℝ) ^ Fc n := hb
    _ ≤ 3 * ((1 / 3 : ℝ) ^ n) ^ t := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by rw [ht]; nlinarith)
    _ ≤ 3 * (6 * r) ^ t := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.rpow_le_rpow (by positivity) h3n ht0.le
    _ = K * r ^ (t - s) * r ^ s := by
        rw [hK, Real.mul_rpow (by norm_num) hr0.le, mul_assoc, ← Real.rpow_add hr0]; ring_nf
    _ ≤ 1 * r ^ s := mul_le_mul_of_nonneg_right hKr.le (by positivity)
    _ = r ^ s := one_mul _

theorem nuE_Eset : nuE Eset ≠ 0 := by
  have hE : MeasurableSet Eset := isClosed_closure.measurableSet
  rw [nuE, Measure.map_apply measurable_psi hE, Measure.restrict_apply (measurable_psi hE)]
  have : psi ⁻¹' Eset ∩ Ico 0 1 = Ico 0 1 := by
    refine inter_eq_right.mpr (fun s hs => subset_closure ⟨s, hs, rfl⟩)
  rw [this, Real.volume_Ico]; norm_num

theorem dimH_Eset_ge : ENNReal.ofReal (1 / 3) ≤ dimH Eset :=
  smallBalls_nuE.le_dimH nuE_Eset

end RiemannCurve
