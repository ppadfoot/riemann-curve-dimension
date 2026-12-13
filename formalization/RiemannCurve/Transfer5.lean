import RiemannCurve.Transfer4

/-! # The transfer, part 5: the planar image and the scalar graph

For the planar observation the codings have arbitrarily small cost, which gives small balls of
exponent `4/3` for the image.  For a real observation only the last quarter of the digits is
coded: at depth `⌊3N/4⌋` the admissible cylinders are longer than the ball, so at most two of
them meet it, and the codings of cost `χ/4 + ε` give small balls of exponent `5/4` for the
graph. -/
noncomputable section
namespace RiemannCurve
open MeasureTheory Set Metric Filter Real Finset
open scoped ENNReal NNReal Topology

theorem Gπ_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (C : Coding E) (P : ℂ →L[ℝ] E) (ω : Om) : 0 ≤ Gπ C P ω := by
  have h1 : C.pr (aOf ω - 1) (obsMap P ω) ≤ 1 :=
    ENNReal.ofReal_le_one.1 ((ENNReal.le_tsum (f := fun n => ENNReal.ofReal (C.pr n (obsMap P ω)))
      (aOf ω - 1)).trans (C.sum _))
  exact neg_nonneg.2 (log_nonpos (C.pos _ _).le h1)

/-- **Small balls for the planar image**, exponent `4/3`. -/
theorem smallBalls_two {g : ℝ → ℂ} {L : ℝ≥0} (hg : LipschitzWith L g) :
    SmallBalls ((volume.restrict U01).map (Fobs PV g)) (4 / 3) := by
  intro s hs0 hs
  have hχ := chi_pos
  set δ := chi * (1 - 3 * s / 4) / (2 * (4 + s))
  have hδ : 0 < δ := by
    have : 0 < 1 - 3 * s / 4 := by linarith
    positivity
  obtain ⟨K, η, g', hη0, hη2, hgc, hcost⟩ := exists_coding_two hδ
  set C := codingD K hη0 hη2 g' hgc
  have hb : ∫ ω, Gπ C PV ω ∂mS ≤ δ := hcost
  have hb0 : 0 ≤ ∫ ω, Gπ C PV ω ∂mS := integral_nonneg fun ω => Gπ_nonneg C PV ω
  have hkey : chi - 4 * δ - s * (3 * chi / 4 + δ) = chi * (1 - 3 * s / 4) / 2 := by
    simp only [δ]; field_simp; ring
  have hpos : 0 < chi * (1 - 3 * s / 4) := mul_pos hχ (by linarith)
  have hα : 0 ≤ chi - δ - (∫ ω, Gπ C PV ω ∂mS) - 2 * δ := by nlinarith
  have hlt : s < (chi - δ - (∫ ω, Gπ C PV ω ∂mS) - 2 * δ) / (3 * chi / 4 + δ) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  exact smallBalls_Fc C PV hg hδ hδ hα s hs0 hlt

/-! ### At most two cylinders meet a short interval -/

theorem not_mem_cyl_of_ne {m : ℕ} {a : ℝ} (ha : Irr a) {w : List ℕ} (hw : w ∈ Wrd m)
    (hne : wordOf m a ≠ w) : a ∉ Cyl w := by
  rintro ⟨s, hs, hsa⟩
  have := (wordOf_of_mem w hw.2 ha.2 hs hsa).1
  rw [hw.1] at this
  exact hne this

theorem cyl_middle {m : ℕ} {a b c t r : ℝ} (ha : Irr a) (hb : Irr b) (hc : Irr c)
    (hab : a < b) (hbc : b < c) (hwa : wordOf m a ≠ wordOf m b) (hwc : wordOf m c ≠ wordOf m b)
    (hta : |a - t| < r) (htc : |c - t| < r)
    (hlong : 2 * r < |bword (wordOf m b) 1 - bword (wordOf m b) 0|) : False := by
  set w := wordOf m b
  have hw : w ∈ Wrd m := ⟨length_wordOf m b, digits_wordOf m hb⟩
  have hbmem : b ∈ Cyl w := mem_cyl_wordOf m hb
  have hamem := not_mem_cyl_of_ne ha hw hwa
  have hcmem := not_mem_cyl_of_ne hc hw hwc
  rw [cyl_eq hw.2, Set.mem_uIcc] at hbmem
  rw [cyl_eq hw.2, Set.mem_uIcc] at hamem hcmem
  push Not at hamem hcmem
  rw [abs_lt] at hta htc
  rcases hbmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : a < bword w 0 := by
      by_contra h; push Not at h; exact absurd (hamem.1 h) (by linarith)
    have e2 : bword w 1 < c := by
      by_contra h; push Not at h
      have := hcmem.1 (by linarith); linarith
    rw [abs_of_nonneg (by linarith)] at hlong
    linarith
  · have e1 : a < bword w 1 := by
      by_contra h; push Not at h; exact absurd (hamem.2 h) (by linarith)
    have e2 : bword w 0 < c := by
      by_contra h; push Not at h
      have := hcmem.2 (by linarith); linarith
    rw [abs_of_nonpos (by linarith)] at hlong
    linarith

theorem two_words {S : Set ℝ} {m : ℕ} {t r : ℝ}
    (hS : ∀ x ∈ S, Irr x ∧ |x - t| < r ∧ 2 * r < |bword (wordOf m x) 1 - bword (wordOf m x) 0|) :
    ∃ v1 v2 : List ℕ, ∀ x ∈ S, wordOf m x = v1 ∨ wordOf m x = v2 := by
  by_contra h
  push Not at h
  obtain ⟨x1, hx1, -⟩ := h [] []
  obtain ⟨x2, hx2, h21, -⟩ := h (wordOf m x1) (wordOf m x1)
  obtain ⟨x3, hx3, h31, h32⟩ := h (wordOf m x1) (wordOf m x2)
  obtain ⟨i1, t1, -⟩ := hS x1 hx1
  obtain ⟨i2, t2, l2⟩ := hS x2 hx2
  obtain ⟨i3, t3, l3⟩ := hS x3 hx3
  have l1 := (hS x1 hx1).2.2
  have n12 : x1 ≠ x2 := fun h => h21 (by rw [h])
  have n13 : x1 ≠ x3 := fun h => h31 (by rw [h])
  have n23 : x2 ≠ x3 := fun h => h32 (by rw [h])
  rcases lt_or_gt_of_ne n12 with a12 | a12 <;> rcases lt_or_gt_of_ne n13 with a13 | a13 <;>
    rcases lt_or_gt_of_ne n23 with a23 | a23
  · exact cyl_middle i1 i2 i3 a12 a23 h21.symm h32 t1 t3 l2
  · exact cyl_middle i1 i3 i2 a13 a23 h31.symm (Ne.symm h32) t1 t2 l3
  · linarith
  · exact cyl_middle i3 i1 i2 a13 a12 h31 h21 t3 t2 l1
  · exact cyl_middle i2 i1 i3 a12 a13 h21 h31 t2 t3 l1
  · linarith
  · exact cyl_middle i2 i3 i1 a23 a13 (Ne.symm h32) h31.symm t2 t1 l3
  · exact cyl_middle i3 i2 i1 a23 a12 h32 h21.symm t3 t1 l2

/-! ### The scalar graph -/

/-- The graph of the observed scalar curve. -/
def Fg (ℓ : ℂ →L[ℝ] ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ × ℝ := (x, Fobs ℓ g x)

theorem continuous_Fg (ℓ : ℂ →L[ℝ] ℝ) {g : ℝ → ℝ} (hg : Continuous g) : Continuous (Fg ℓ g) :=
  continuous_id.prodMk (continuous_Fc ℓ hg)

/-- The coding depth `⌊3N/4⌋`. -/
def mdep (N : ℕ) : ℕ := 3 * N / 4

theorem mdep_le (N : ℕ) : mdep N ≤ N := by unfold mdep; omega

theorem sub_mdep_le (N : ℕ) : ((N - mdep N : ℕ) : ℝ) ≤ N / 4 + 1 := by
  have h : N - mdep N ≤ N / 4 + 1 := by unfold mdep; omega
  have h2 : ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) / 4 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self N 4
  calc ((N - mdep N : ℕ) : ℝ) ≤ ((N / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast h
    _ = ((N / 4 : ℕ) : ℝ) + 1 := by push_cast; ring
    _ ≤ N / 4 + 1 := by linarith

theorem N_le_four_sub_mdep (N : ℕ) : (N : ℝ) ≤ 4 * ((N - mdep N : ℕ) : ℝ) := by
  have h : N ≤ 4 * (N - mdep N) := by unfold mdep; omega
  exact_mod_cast h

theorem mdep_tendsto : Tendsto mdep atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ⟨4 * b + 4, fun N hN => ?_⟩
  unfold mdep; omega

theorem mass_graph (ℓ : ℂ →L[ℝ] ℝ) {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) (C : Coding ℝ)
    {δ τ ε : ℝ} (hδ : 0 < δ) (hτ : τ ≤ δ / 3) (hτε : τ ≤ ε / 8) (hτ0 : 0 ≤ τ) (hε : 0 < ε) :
    ∃ N2 : ℕ, ∀ N : ℕ, N2 ≤ N → ∀ l : ℕ, l ≤ mdep N → ∀ t z : ℝ,
      volume (good C ℓ (∫ ω, Gπ C ℓ ω ∂mS) τ l ∩
        {x | |x - t| < exp (-((3 * chi / 4 + δ) * N)) ∧ |Fobs ℓ g x - z| < exp (-((3 * chi / 4 + δ) * N))}) ≤
        ENNReal.ofReal (2 * exp (((N - mdep N : ℕ) : ℝ) * ((∫ ω, Gπ C ℓ ω ∂mS) + 2 * ε) - (chi - δ) * N)) := by
  set b := ∫ ω, Gπ C ℓ ω ∂mS
  have hχ := chi_pos
  have hb0 : 0 ≤ b := integral_nonneg fun ω => Gπ_nonneg C ℓ ω
  obtain ⟨N1, J, hJ1, hpred⟩ := pred_close C ℓ hg hδ hτ (half_pos hε)
  -- long cylinders at depth `mdep N`
  have hlimc : Tendsto (fun N : ℕ => 4 * exp ((chi + δ) * (3 * N / 4) - (3 * chi / 4 + δ) * N)) atTop (𝓝 0) := by
    have : Tendsto (fun N : ℕ => -(δ / 4 * N)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity))
    have h2 := (tendsto_exp_atBot.comp this).const_mul 4
    rw [mul_zero] at h2
    refine h2.congr fun N => ?_
    simp only [Function.comp]; congr 2; ring
  obtain ⟨N4, hN4⟩ := ((tendsto_order.1 hlimc).2 1 one_pos).exists_forall_of_atTop
  obtain ⟨N5, hN5⟩ := (mdep_tendsto.eventually (eventually_ge_atTop J)).exists_forall_of_atTop
  refine ⟨max N1 (max N4 N5), fun N hN l hl t z => ?_⟩
  have hN1 : N1 ≤ N := le_of_max_le_left hN
  have hN4' : N4 ≤ N := le_of_max_le_left (le_of_max_le_right hN)
  have hN5' : N5 ≤ N := le_of_max_le_right (le_of_max_le_right hN)
  have hlN : l ≤ N := hl.trans (mdep_le N)
  set m := mdep N
  set n := N - m
  have hmn : m + n = N := by simp only [m, n]; have := mdep_le N; omega
  set r := exp (-((3 * chi / 4 + δ) * N))
  set S := good C ℓ b τ l ∩ {x | |x - t| < r ∧ |Fobs ℓ g x - z| < r}
  -- the two prefixes
  have hlong : ∀ x ∈ S, Irr x ∧ |x - t| < r ∧ 2 * r < |bword (wordOf m x) 1 - bword (wordOf m x) 0| := by
    rintro x ⟨hxg, hxt, -⟩
    have hirr : Irr x := ⟨hxg.1, hxg.2.1⟩
    refine ⟨hirr, hxt, ?_⟩
    have hd := digits_wordOf m hirr
    rw [length_image hd zero_le_one]
    have hq := log_mQ_bounds C ℓ hxg hl
    have hq1 : (1 : ℝ) ≤ mQ (wordOf m x) := by exact_mod_cast mQ_pos hd
    have hge := clen_ge hd zero_le_one le_rfl
    refine lt_of_lt_of_le ?_ hge
    rw [abs_le] at hq
    have hm34 : (m : ℝ) ≤ 3 * N / 4 := by
      have h : m * 4 ≤ 3 * N := by simp only [m, mdep]; omega
      have h' : ((m * 4 : ℕ) : ℝ) ≤ ((3 * N : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'; linarith
    have hlogq : log (mQ (wordOf m x) : ℝ) ≤ (chi + δ) * (3 * N / 4) / 2 := by
      have : (m : ℝ) * τ ≤ m * (δ / 3) := mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg _)
      nlinarith
    have hq2 : (mQ (wordOf m x) : ℝ) ^ 2 ≤ exp ((chi + δ) * (3 * N / 4)) := by
      rw [← exp_log (by linarith : (0 : ℝ) < mQ (wordOf m x)), ← exp_nat_mul]
      exact exp_le_exp.2 (by push_cast; linarith)
    have h4 := hN4 N hN4'
    rw [one_div, ← one_div, lt_div_iff₀ (by positivity)]
    calc 2 * r * (2 * (mQ (wordOf m x) : ℝ) ^ 2) ≤ 2 * r * (2 * exp ((chi + δ) * (3 * N / 4))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * exp ((chi + δ) * (3 * N / 4) - (3 * chi / 4 + δ) * N) := by
          simp only [r]; rw [sub_eq_add_neg, exp_add]; ring
      _ < 1 := h4
  obtain ⟨v1, v2, hv⟩ := two_words hlong
  -- the mass of each prefix class
  have hT : 0 < exp ((chi - δ) * N) := exp_pos _
  have hclass : ∀ v : List ℕ, volume (S ∩ {x | wordOf m x = v}) ≤
      ENNReal.ofReal (exp (n * (b + 2 * ε)) / exp ((chi - δ) * N)) := by
    intro v
    refine mass_from_prefix (ρz_nonneg C ℓ g z) (ρz_sum C ℓ g z) v m n hT _ ?_
    rintro x ⟨⟨hxg, hxt, hxz⟩, hxv⟩
    have hirr : Irr x := ⟨hxg.1, hxg.2.1⟩
    rw [hmn]
    have hlq := log_mQ_bounds C ℓ hxg hlN
    refine ⟨hirr, hxv, ?_, ?_⟩
    · have hq0 : (0 : ℝ) < mQ (wordOf N x) := by have := mQ_pos (digits_wordOf N hirr); positivity
      rw [← exp_log hq0, ← exp_nat_mul]
      refine exp_le_exp.2 ?_
      rw [abs_le] at hlq
      have : (N : ℝ) * τ ≤ N * (δ / 3) := mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg _)
      push_cast; nlinarith
    · have hxz' : ‖Fb ℓ g x - z‖ < r := by
        rw [← Fc_eq_Fb ℓ g ⟨hxg.1.1.le, hxg.1.2.le⟩, Real.norm_eq_abs]; exact hxz
      have hP := neg_log_Pw_eq C ℓ g z hirr m n
      rw [hmn, hxv] at hP
      have hpos : 0 < Pw (ρz C ℓ g z) v ((wordOf N x).drop m) := prod_pos fun i _ => ρz_pos C ℓ g z _ _
      rw [← exp_log hpos]
      refine exp_le_exp.2 ?_
      have hsum : ∑ i ∈ range n, -log (C.pr (gdig (gauss^[m + i] x) - 1)
          (kW (wordOf (m + i) x) k0, parW (wordOf (m + i) x) 0, zc ℓ g z (wordOf (m + i) x))) ≤
          (bsG C ℓ N x - bsG C ℓ m x) + n * (ε / 2) := by
        have e : bsG C ℓ N x - bsG C ℓ m x = ∑ i ∈ range n, Gπ C ℓ (Smap^[m + i] (k0, (x, 0))) := by
          simp only [bsG]
          rw [← hmn, birkhoffSum_add]
          simp only [add_sub_cancel_left, birkhoffSum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Function.iterate_add_apply, add_comm i m]
        rw [e]
        have hc : (n : ℝ) * (ε / 2) = ∑ _i ∈ range n, ε / 2 := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul]
        rw [hc, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Gπ_orbit]
        have hm5 : J ≤ m := hN5 N hN5'
        have := hpred N hN1 x hirr (by rw [abs_le] at hlq; linarith) z hxz' (m + i) (by omega)
          (by have := Finset.mem_range.1 hi; omega)
        rw [abs_lt] at this; linarith
      have hG1 := (hxg.2.2 N hlN).1
      have hG2 := (hxg.2.2 m hl).1
      rw [abs_le] at hG1 hG2
      have hN4n := N_le_four_sub_mdep N
      have hnτ : (N : ℝ) * τ + m * τ ≤ n * (3 * ε / 2) := by
        have hmN : (m : ℝ) ≤ N := by exact_mod_cast mdep_le N
        have h1 : (N : ℝ) * τ + m * τ ≤ 2 * N * τ := by nlinarith
        have h2 : 2 * (N : ℝ) * τ ≤ 2 * N * (ε / 8) := by
          have := mul_le_mul_of_nonneg_left hτε (by positivity : (0 : ℝ) ≤ 2 * N); linarith
        have h3 : 2 * (N : ℝ) * (ε / 8) ≤ n * (3 * ε / 2) := by
          have : (N : ℝ) ≤ 4 * n := hN4n
          nlinarith
        linarith
      have hnm : (n : ℝ) = N - m := by
        simp only [n]; rw [Nat.cast_sub (mdep_le N)]
      rw [← hP] at hsum
      nlinarith
  have hsub : S ⊆ (S ∩ {x | wordOf m x = v1}) ∪ (S ∩ {x | wordOf m x = v2}) := by
    intro x hx
    rcases hv x hx with h | h
    exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (hclass v1) (hclass v2)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← exp_sub]
  congr 1; ring

end RiemannCurve
