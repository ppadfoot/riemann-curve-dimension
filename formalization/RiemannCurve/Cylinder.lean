import RiemannCurve.LemmaTheta

/-! # Cylinders (eq. (2.4))

For a word `u = a₁ … aₙ` of positive digits, `b_u = b_{a₁} ∘ ⋯ ∘ b_{aₙ}`, and iterating
Lemma 2.1 gives `‖F_{i,y}(b_u t) - F_{i,y}(b_u 0)‖ = s_u(y) ‖F_{i_u, y_u}(t)‖`
with `s_u(0) = q_u^{-3/2}`. -/
noncomputable section
namespace RiemannCurve
open Complex Set
open scoped ComplexConjugate Real

/-- All digits are positive. -/
def Digits (u : List ℕ) : Prop := ∀ a ∈ u, 1 ≤ a

def bword : List ℕ → ℝ → ℝ
  | [], t => t
  | a :: u, t => 1 / (a + bword u t)

def idxW : List ℕ → Ix → Ix
  | [], i => i
  | a :: u, i => idxW u (jIdx i a)

def parW : List ℕ → ℝ → ℝ
  | [], y => y
  | a :: u, y => parW u (1 / (a + y))

def scaleW : List ℕ → ℝ → ℝ
  | [], _ => 1
  | a :: u, y => (a + y) ^ (-(3 / 2 : ℝ)) * scaleW u (1 / (a + y))

theorem digits_tail {a : ℕ} {u : List ℕ} (h : Digits (a :: u)) : Digits u :=
  fun b hb => h b (List.mem_cons_of_mem a hb)

theorem digits_head {a : ℕ} {u : List ℕ} (h : Digits (a :: u)) : 1 ≤ a :=
  h a List.mem_cons_self

theorem bword_mem : ∀ {u : List ℕ}, Digits u → ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → bword u t ∈ Icc (0 : ℝ) 1
  | [], _, _, ht => ht
  | a :: u, h, t, ht => by
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast digits_head h
    have hb := bword_mem (digits_tail h) ht
    simp only [bword]
    refine ⟨by have := hb.1; positivity, ?_⟩
    rw [div_le_one (by linarith [hb.1])]; linarith [hb.1]

theorem parW_par : ∀ {u : List ℕ}, Digits u → ∀ {y : ℝ}, Par y → Par (parW u y)
  | [], _, _, hy => hy
  | _ :: _, h, _, hy => parW_par (digits_tail h) (par_inv (digits_head h) hy)

theorem norm_K {a : ℕ} (ha : 1 ≤ a) {y : ℝ} (hy : Par y) :
    ‖((a + y : ℝ) : ℂ) ^ (-(3 / 2 : ℂ))‖ = (a + y) ^ (-(3 / 2 : ℝ)) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hy.1])]; simp

/-- Iterated Lemma 2.1 in norm. -/
theorem cylinder_norm : ∀ (u : List ℕ), Digits u → ∀ (i : Ix) {y : ℝ}, Par y →
    ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
    ‖wPrim i y (bword u t) - wPrim i y (bword u 0)‖ = scaleW u y * ‖wPrim (idxW u i) (parW u y) t‖
  | [], _, i, y, _, t, _ => by simp [bword, scaleW, idxW, parW, wPrim_zero]
  | a :: u, h, i, y, hy, t, ht => by
    have ha := digits_head h
    have hu := digits_tail h
    have hT := bword_mem hu ht
    have hT0 := bword_mem hu (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
    have e1 := lemma_theta i ha hy hT
    have e0 := lemma_theta i ha hy hT0
    have ih := cylinder_norm u hu (jIdx i a) (par_inv ha hy) ht
    have cast : ∀ s : ℝ, ((bword (a :: u) s : ℝ) : ℂ) = 1 / ((a : ℂ) + (bword u s : ℝ)) := by
      intro s; simp [bword]
    rw [cast, cast]
    have hdiff : conj (wPrim i y (1 / ((a : ℂ) + (bword u t : ℝ))))
        - conj (wPrim i y (1 / ((a : ℂ) + (bword u 0 : ℝ))))
        = -(((a + y : ℝ) : ℂ) ^ (-(3 / 2 : ℂ)) * cphase i a) *
          (wPrim (jIdx i a) (1 / (a + y)) (bword u t) - wPrim (jIdx i a) (1 / (a + y)) (bword u 0)) := by
      rw [e1, e0]; ring
    have hn : ‖wPrim i y (1 / ((a : ℂ) + (bword u t : ℝ))) - wPrim i y (1 / ((a : ℂ) + (bword u 0 : ℝ)))‖
        = ‖conj (wPrim i y (1 / ((a : ℂ) + (bword u t : ℝ))))
          - conj (wPrim i y (1 / ((a : ℂ) + (bword u 0 : ℝ))))‖ := by
      rw [← map_sub, RCLike.norm_conj]
    rw [hn, hdiff, norm_mul, norm_neg, norm_mul, norm_cphase, mul_one, norm_K ha hy, ih]
    simp only [scaleW, idxW, parW]; ring

/-! ## Matrix entries -/

-- Entries of `M_u = M_{a₁} ⋯ M_{aₙ}`, `M_a = [[0,1],[1,a]]`, as `[[mA, mR],[mB, mQ]]`.
mutual
def mA : List ℕ → ℕ
  | [] => 1
  | _ :: u => mB u
def mB : List ℕ → ℕ
  | [] => 0
  | a :: u => a * mB u + mA u
end

mutual
def mR : List ℕ → ℕ
  | [] => 0
  | _ :: u => mQ u
def mQ : List ℕ → ℕ
  | [] => 1
  | a :: u => a * mQ u + mR u
end

theorem mQ_pos : ∀ {u : List ℕ}, Digits u → 1 ≤ mQ u
  | [], _ => le_rfl
  | a :: u, h => by
    simp only [mQ]
    have := mQ_pos (digits_tail h)
    have ha := digits_head h
    nlinarith

theorem bword_eq : ∀ {u : List ℕ}, Digits u → ∀ {t : ℝ}, 0 ≤ t →
    bword u t = (mA u * t + mR u) / (mB u * t + mQ u)
  | [], _, t, _ => by simp [bword, mA, mB, mR, mQ]
  | a :: u, h, t, ht => by
    have ih := bword_eq (digits_tail h) ht
    have hq : (1 : ℝ) ≤ mQ u := by exact_mod_cast mQ_pos (digits_tail h)
    have hden : 0 < (mB u : ℝ) * t + mQ u := by positivity
    simp only [bword, mA, mB, mR, mQ, ih]
    push_cast
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast digits_head h
    have hnum : 0 ≤ (mA u : ℝ) * t + mR u := by positivity
    field_simp
    ring

theorem det_eq : ∀ u : List ℕ,
    (mA u : ℤ) * mQ u - (mR u : ℤ) * mB u = (-1) ^ u.length
  | [] => by simp [mA, mB, mR, mQ]
  | a :: u => by
    have ih := det_eq u
    simp only [mA, mB, mR, mQ, List.length_cons, pow_succ]
    push_cast
    linear_combination (-1 : ℤ) * ih

theorem scaleW_eq : ∀ {u : List ℕ}, Digits u → ∀ {y : ℝ}, 0 ≤ y →
    scaleW u y = ((mQ u : ℝ) + mR u * y) ^ (-(3 / 2 : ℝ))
  | [], _, y, _ => by simp [scaleW, mQ, mR]
  | a :: u, h, y, hy => by
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast digits_head h
    have hpos : 0 < (a : ℝ) + y := by linarith
    have ih := scaleW_eq (digits_tail h) (show 0 ≤ 1 / ((a : ℝ) + y) by positivity)
    have hq : (1 : ℝ) ≤ mQ u := by exact_mod_cast mQ_pos (digits_tail h)
    simp only [scaleW, mQ, mR, ih]
    push_cast
    rw [← Real.mul_rpow hpos.le (by positivity)]
    congr 1
    field_simp
    ring

theorem bword_zero {u : List ℕ} (h : Digits u) : bword u 0 = (mR u : ℝ) / mQ u := by
  rw [bword_eq h le_rfl]; simp

theorem mB_le_mQ : ∀ {u : List ℕ}, Digits u → u ≠ [] → mB u ≤ mQ u ∧ mA u ≤ mR u
  | [], _, h => absurd rfl h
  | [a], hd, _ => by simpa [mA, mB, mR, mQ] using digits_head hd
  | a :: b :: u, hd, _ => by
    have ih := mB_le_mQ (u := b :: u) (digits_tail hd) (List.cons_ne_nil b u)
    simp only [mA, mB, mR, mQ] at ih ⊢
    constructor
    · exact Nat.add_le_add (Nat.mul_le_mul_left a ih.1) ih.2
    · exact ih.1

end RiemannCurve
