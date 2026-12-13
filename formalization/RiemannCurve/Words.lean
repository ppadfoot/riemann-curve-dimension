import RiemannCurve.Cylinder
import Mathlib.Data.ZMod.Basic

/-! # Words for rationals and the parity labelling (proof of Lemma 9.1)

Every reduced `p/q ∈ (0,1)` is `b_u(0)` for words `u` of both parities, and when `p, q` are
odd the index reached from `3` along `u` is `4`. -/
noncomputable section
namespace RiemannCurve

theorem tau_tau (i : Ix) : i.tau.tau = i := by cases i <;> rfl

theorem tau_iterate (i : Ix) (a : ℕ) : Ix.tau^[a] i = if a % 2 = 0 then i else i.tau := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · have : (a + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (a + 1) % 2 = 0 := by omega
      simp [h, this, tau_tau]

/-- The labelling of nonzero vectors of `(ℤ/2)²`. -/
def lab (v : ZMod 2 × ZMod 2) : Ix :=
  if v = (1, 1) then .three else if v = (0, 1) then .four else .two

/-- `M_a⁻¹` modulo `2`. -/
def minv (a : ℕ) (v : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 := ((a : ZMod 2) * v.1 + v.2, v.1)

theorem natCast_zmod_two (a : ℕ) : (a : ZMod 2) = if a % 2 = 0 then 0 else 1 := by
  rw [← ZMod.natCast_mod a 2]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

theorem lab_table : ∀ (x y b : ZMod 2), ¬(x = 0 ∧ y = 0) →
    lab (b * x + y, x) = if b = 0 then (lab (x, y)).sigma else (lab (x, y)).sigma.tau := by
  decide

theorem lab_minv (a : ℕ) {v : ZMod 2 × ZMod 2} (hv : v ≠ 0) : lab (minv a v) = jIdx (lab v) a := by
  obtain ⟨x, y⟩ := v
  have hv' : ¬ (x = 0 ∧ y = 0) := by
    rintro ⟨h1, h2⟩; apply hv; rw [h1, h2]; rfl
  unfold jIdx minv
  rw [tau_iterate, lab_table x y _ hv', natCast_zmod_two]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

def minvW : List ℕ → ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2
  | [], v => v
  | a :: u, v => minvW u (minv a v)

theorem minv_ne_zero (a : ℕ) {v : ZMod 2 × ZMod 2} (hv : v ≠ 0) : minv a v ≠ 0 := by
  intro h
  apply hv
  simp only [minv, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
  ext
  · exact h.2
  · have := h.1; rw [h.2, mul_zero, zero_add] at this; exact this

theorem idxW_lab : ∀ (u : List ℕ) {v : ZMod 2 × ZMod 2}, v ≠ 0 → idxW u (lab v) = lab (minvW u v)
  | [], _, _ => rfl
  | a :: u, v, hv => by
    simp only [idxW, minvW]
    rw [← lab_minv a hv]
    exact idxW_lab u (minv_ne_zero a hv)

theorem minvW_RQ : ∀ u : List ℕ, minvW u ((mR u : ZMod 2), (mQ u : ZMod 2)) = (0, 1)
  | [] => by simp [minvW, mR, mQ]
  | a :: u => by
    simp only [minvW, mR, mQ]
    have : minv a ((mQ u : ZMod 2), ((a * mQ u + mR u : ℕ) : ZMod 2))
        = ((mR u : ZMod 2), (mQ u : ZMod 2)) := by
      simp only [minv, Nat.cast_add, Nat.cast_mul, Prod.mk.injEq, and_true]
      have h2 : (a : ZMod 2) * mQ u + (a * mQ u) = 0 := by
        rw [← two_mul]; exact mul_eq_zero_of_left (by decide) _
      linear_combination h2
    rw [this, minvW_RQ u]

theorem odd_cast {n : ℕ} (h : Odd n) : (n : ZMod 2) = 1 := by
  rw [natCast_zmod_two, if_neg (by rw [Nat.odd_iff] at h; omega)]

/-- From `3`, the index after a word for `p/q` with `p, q` odd is `4`. -/
theorem idxW_three {u : List ℕ} (hp : Odd (mR u)) (hq : Odd (mQ u)) : idxW u .three = .four := by
  have h1 : lab (1, 1) = .three := by simp [lab]
  have hv : ((1, 1) : ZMod 2 × ZMod 2) ≠ 0 := by decide
  rw [← h1, idxW_lab u hv, show ((1, 1) : ZMod 2 × ZMod 2) = ((mR u : ZMod 2), (mQ u : ZMod 2)) by
    rw [odd_cast hp, odd_cast hq], minvW_RQ]
  simp [lab]

/-- Words of either parity for a reduced fraction. -/
theorem exists_word : ∀ (p : ℕ) (q : ℕ), 0 < p → p < q → Nat.Coprime p q → ∀ e : Bool,
    ∃ u : List ℕ, Digits u ∧ u ≠ [] ∧ (Even u.length ↔ e = true) ∧ mR u = p ∧ mQ u = q := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro q hp hpq hcop e
  by_cases h1 : p = 1
  · subst h1
    cases e
    · refine ⟨[q], ?_, by simp, by simp, by simp [mR, mQ], by simp [mR, mQ]⟩
      intro a ha; simp at ha; omega
    · refine ⟨[q - 1, 1], ?_, by simp, by simp, by simp [mR, mQ], ?_⟩
      · intro a ha; simp at ha; omega
      · simp [mR, mQ]; omega
  · have hp2 : 2 ≤ p := by omega
    set a := q / p
    set r := q % p
    have hr0 : r ≠ 0 := by
      intro h0
      have hdvd : p ∣ q := Nat.dvd_of_mod_eq_zero h0
      have := Nat.Coprime.eq_one_of_dvd hcop hdvd
      omega
    have hrp : r < p := Nat.mod_lt q hp
    have hcop' : Nat.Coprime r p := by
      unfold Nat.Coprime; rw [← Nat.gcd_rec]; exact hcop
    obtain ⟨u, hd, hne, hpar, hR, hQ⟩ := ih r hrp p (Nat.pos_of_ne_zero hr0) hrp hcop' (!e)
    have ha : 1 ≤ a := Nat.one_le_div_iff hp |>.mpr hpq.le
    refine ⟨a :: u, ?_, List.cons_ne_nil _ _, ?_, by simp [mR, hQ], ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with h | h
      · rw [h]; exact ha
      · exact hd b h
    · rw [List.length_cons, Nat.even_add_one, hpar]; cases e <;> simp
    · simp only [mQ, hQ, hR]; exact Nat.div_add_mod' q p ▸ by ring

end RiemannCurve
