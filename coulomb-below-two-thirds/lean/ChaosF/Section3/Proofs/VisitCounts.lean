module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section3.Proofs.VisitTwo
public import ChaosF.Section3.SamplingDefs
public import ChaosF.Section3.Proofs.VisitCountsOmit
public import ChaosF.Section3.Proofs.VisitCountsDisc

/-! # Simultaneous visit counts (`visit_counts`, L1494-1552)

The grid family `vc_Gam` (see `VisitCountsGrid`, `VisitCountsDisc`) dominates every `Ok` test, the
probability bounds of `visit_probability` apply to its members, and the abstract omission lemma
`vc_abstract_counts` (see `VisitCountsOmit`) gives the simultaneous counts. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

lemma vc_Gam_ok {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {N m : ℕ} {ε top : ℝ} {n : ℕ}
    {σ : VisitTest} (h : σ ∈ vc_Gam φ t₀ N m ε top n) : σ.Ok φ t₀ N (m + 1) := by
  unfold vc_Gam at h
  exact (Finset.mem_filter.1 h).2

lemma vc_ok_facts {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {N m : ℕ} {τ : VisitTest} (hN : 2 ≤ N)
    (hτ : τ.Ok φ t₀ N m) : 0 ≤ τ.len ∧ 0 < τ.U ∧ 0 < τ.B := by
  have hBp := hτ.poly τ.B (by simp)
  have hUp := hτ.poly τ.U (by simp)
  rw [vc_rpow_neg] at hBp hUp
  have hXpos : (0 : ℝ) < (N : ℝ) ^ m :=
    pow_pos (by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                linarith) m
  have hUpos : 0 < τ.U := lt_of_lt_of_le (inv_pos.2 hXpos) hUp.1
  have hBpos : 0 < τ.B := lt_of_lt_of_le (inv_pos.2 hXpos) hBp.1
  exact ⟨le_trans (div_pos hBpos hUpos).le hτ.mesh, hUpos, hBpos⟩

lemma vc_nn_eq (N m : ℕ) (hN : 2 ≤ N) : vc_nn N m = N ^ (4 * m + 5) + 1 := by
  unfold vc_nn
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hε : (N : ℝ) ^ (m + 2) / vc_eps N m = ((N ^ (4 * m + 5) : ℕ) : ℝ) := by
    unfold vc_eps
    push_cast
    field_simp
    ring
  rw [hε, Nat.ceil_natCast]

/-- Counting the index family of the omission argument: a polynomial in `N`, at most `(2N)^(81 m + 163)`. -/
lemma vc_index_card (N m : ℕ) (hN : 2 ≤ N) (Gam : Finset VisitTest)
    (hG : Gam.card ≤ 2 * (2 * vc_nn N m + 2) ^ 10) :
    Fintype.card (↥Gam ⊕ (↥Gam × ↥Gam × Fin (N ^ m))) ≤ (2 * N) ^ (81 * m + 163) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  rw [show Gam.card + Gam.card * (Gam.card * N ^ m) = Gam.card + Gam.card * Gam.card * N ^ m by ring]
  set Q := 2 * N with hQ
  have hQ4 : 4 ≤ Q := by omega
  have hnn := vc_nn_eq N m hN
  have hM : 2 * vc_nn N m + 2 ≤ Q ^ (4 * m + 8) := by
    rw [hnn]
    have hx : 1 ≤ N ^ (4 * m + 5) := Nat.one_le_pow _ _ (by omega)
    have h1 : N ^ (4 * m + 5) ≤ Q ^ (4 * m + 5) := Nat.pow_le_pow_left (by omega) _
    have h2 : 2 ^ 3 ≤ Q ^ 3 := Nat.pow_le_pow_left (by omega) _
    have h3 : Q ^ (4 * m + 8) = Q ^ (4 * m + 5) * Q ^ 3 := by ring
    have h4 : N ^ (4 * m + 5) * 2 ^ 3 ≤ Q ^ (4 * m + 5) * Q ^ 3 :=
      Nat.mul_le_mul h1 h2
    rw [h3]
    norm_num at h4 ⊢
    omega
  have hP : Gam.card ≤ 2 * (Q ^ (4 * m + 8)) ^ 10 := by
    refine hG.trans ?_
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hM 10)
  have hGG : Gam.card * Gam.card ≤ 4 * (Q ^ (4 * m + 8)) ^ 20 := by
    calc Gam.card * Gam.card ≤ (2 * (Q ^ (4 * m + 8)) ^ 10) * (2 * (Q ^ (4 * m + 8)) ^ 10) :=
          Nat.mul_le_mul hP hP
      _ = 4 * (Q ^ (4 * m + 8)) ^ 20 := by ring
  have hNm : N ^ m ≤ Q ^ m := Nat.pow_le_pow_left (by omega) _
  have hPle : (Q ^ (4 * m + 8)) ^ 10 ≤ (Q ^ (4 * m + 8)) ^ 20 * Q ^ m := by
    have h1 : (Q ^ (4 * m + 8)) ^ 10 ≤ (Q ^ (4 * m + 8)) ^ 20 :=
      Nat.pow_le_pow_right (by positivity) (by norm_num)
    have h2 : 1 ≤ Q ^ m := Nat.one_le_pow _ _ (by omega)
    calc (Q ^ (4 * m + 8)) ^ 10 ≤ (Q ^ (4 * m + 8)) ^ 20 := h1
      _ = (Q ^ (4 * m + 8)) ^ 20 * 1 := (mul_one _).symm
      _ ≤ (Q ^ (4 * m + 8)) ^ 20 * Q ^ m := Nat.mul_le_mul_left _ h2
  have hbig : Gam.card + Gam.card * Gam.card * N ^ m ≤ 6 * ((Q ^ (4 * m + 8)) ^ 20 * Q ^ m) := by
    have h1 : Gam.card * Gam.card * N ^ m ≤ 4 * (Q ^ (4 * m + 8)) ^ 20 * Q ^ m := by
      calc Gam.card * Gam.card * N ^ m ≤ (4 * (Q ^ (4 * m + 8)) ^ 20) * Q ^ m :=
            Nat.mul_le_mul hGG hNm
        _ = 4 * (Q ^ (4 * m + 8)) ^ 20 * Q ^ m := rfl
    have h2 : Gam.card ≤ 2 * ((Q ^ (4 * m + 8)) ^ 20 * Q ^ m) := by
      refine hP.trans ?_
      nlinarith
    nlinarith
  have hfin : 6 * ((Q ^ (4 * m + 8)) ^ 20 * Q ^ m) ≤ Q ^ (81 * m + 163) := by
    have h6 : 6 ≤ Q ^ 3 := by
      have : 4 ^ 3 ≤ Q ^ 3 := Nat.pow_le_pow_left hQ4 3
      norm_num at this
      omega
    have h7 : Q ^ (81 * m + 163) = Q ^ 3 * ((Q ^ (4 * m + 8)) ^ 20 * Q ^ m) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring
    rw [h7]
    exact Nat.mul_le_mul_right _ h6
  exact hbig.trans hfin


/-- The time separation `D_k = 2^{-(k+1)}` of the dyadic family. -/
noncomputable def vc_D {N m : ℕ} (k : Fin (N ^ m)) : ℝ := (1 / 2 : ℝ) ^ (k.val + 1)

lemma vc_D_pos {N m : ℕ} (k : Fin (N ^ m)) : 0 < vc_D k := by
  unfold vc_D; positivity

/-- The index set of the omission argument: a single test, or a pair of tests with a dyadic separation. -/
abbrev vc_Idx (Gam : Finset VisitTest) (N m : ℕ) := ↥Gam ⊕ (↥Gam × ↥Gam × Fin (N ^ m))

/-- The label set of an index. -/
noncomputable def vc_S {Gam : Finset VisitTest} {N m : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ K : ℝ) :
    vc_Idx Gam N m → Set Phase
  | Sum.inl σ => {z | ∃ u, σ.1.Hit φ t₀ (K + 1) u z}
  | Sum.inr p => {z | VisitTest.Hit₂ φ t₀ (K + 1) (vc_D p.2.2) p.1.1 p.2.1.1 z z}

/-- The probability bound of an index. -/
noncomputable def vc_Q {Gam : Finset VisitTest} {N m : ℕ} (Cv : ℝ) : vc_Idx Gam N m → ℝ
  | Sum.inl σ => Cv * σ.1.mean
  | Sum.inr p => Cv * VisitTest.mean₂ (vc_D p.2.2) p.1.1 p.2.1.1

/-- The batch size of an index. -/
noncomputable def vc_B {Gam : Finset VisitTest} {N m : ℕ} (N' : ℕ) (Cv : ℝ) (σ : vc_Idx Gam N m) : ℕ :=
  ⌈8 * logScale N' ^ 4 * (1 + (N' : ℝ) * vc_Q Cv σ)⌉₊

lemma vc_exp2_le : Real.exp 2 ≤ 8 := by
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  rw [he2]
  nlinarith

lemma vc_L_ge_one {N : ℕ} (hN : 2 ≤ N) : 1 ≤ logScale N := by
  have h2N : Real.exp 1 ≤ 2 * (N : ℝ) := by
    have h1 := Real.exp_one_lt_d9
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h := Real.log_le_log (Real.exp_pos 1) h2N
  rw [Real.log_exp] at h
  exact h

lemma vc_arith (L4 Cv N mu x : ℝ) (hL4 : 1 ≤ L4) (hCv : 0 ≤ Cv) (hN : 0 ≤ N) (hmu : 0 ≤ mu)
    (hx : x ≤ 2048 * mu) (hx0 : 0 ≤ x) :
    8 * L4 * (1 + N * (Cv * x)) + 1 ≤ (9 + 16384 * Cv) * L4 * (1 + N * mu) := by
  have h1 : N * (Cv * x) ≤ 2048 * (Cv * N * mu) := by
    calc N * (Cv * x) ≤ N * (Cv * (2048 * mu)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hCv) hN
      _ = 2048 * (Cv * N * mu) := by ring
  have h2 : 8 * L4 * (N * (Cv * x)) ≤ 8 * L4 * (2048 * (Cv * N * mu)) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : 0 ≤ L4 * (N * mu) := by positivity
  have h4 : 0 ≤ Cv * L4 := by positivity
  have h5 : 0 ≤ Cv * N * mu * L4 := by positivity
  nlinarith

/-- The number of the grid tests is at most `2 (2n+2)^10`. -/
lemma vc_Gam_card_le (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) (ε top : ℝ) (n : ℕ) :
    (vc_Gam φ t₀ N m ε top n).card ≤ 2 * (2 * n + 2) ^ 10 := by
  refine (vc_Gam_card φ t₀ N m ε top n).trans ?_
  apply Nat.mul_le_mul_left
  have h : (2 * n + 1) ^ 3 ≤ (2 * n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  calc ((2 * n + 1) ^ 3) ^ 2 * (2 * n + 2) ^ 4 ≤ ((2 * n + 2) ^ 3) ^ 2 * (2 * n + 2) ^ 4 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
    _ = (2 * n + 2) ^ 10 := by ring

/-- The summation bound: many indices with large batch sizes have a small total probability. -/
lemma vc_sum_bound {ι : Type*} [Fintype ι] (N d : ℕ) (hN : 2 ≤ N) (b : ι → ℕ)
    (hb : ∀ σ, 8 * logScale N ^ 4 ≤ (b σ : ℝ)) (hcard : Fintype.card ι ≤ (2 * N) ^ d)
    (hd1 : 1 ≤ d) (hd : (d : ℝ) ≤ logScale N) :
    ∑ σ, Real.exp (-(b σ : ℝ) / 2) ≤ 1 := by
  have hQpos : (0 : ℝ) < 2 * (N : ℝ) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hLdef : logScale N = Real.log (2 * (N : ℝ)) := rfl
  have hpow : (2 * (N : ℝ)) ^ d = Real.exp ((d : ℝ) * logScale N) := by
    rw [hLdef, ← Real.log_pow, Real.exp_log (pow_pos hQpos d)]
  have hcardR : (Fintype.card ι : ℝ) ≤ Real.exp ((d : ℝ) * logScale N) := by
    rw [← hpow]
    have := (Nat.cast_le (α := ℝ)).2 hcard
    push_cast at this
    exact this
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hL1 : 1 ≤ logScale N := le_trans hd1' hd
  have hL4 : 1 ≤ logScale N ^ 4 := one_le_pow₀ hL1
  calc ∑ σ, Real.exp (-(b σ : ℝ) / 2) ≤ ∑ _σ : ι, Real.exp (-(4 * logScale N ^ 4)) := by
        apply Finset.sum_le_sum
        intro σ _
        apply Real.exp_le_exp.2
        have := hb σ
        linarith
    _ = (Fintype.card ι : ℝ) * Real.exp (-(4 * logScale N ^ 4)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ Real.exp ((d : ℝ) * logScale N) * Real.exp (-(4 * logScale N ^ 4)) :=
        mul_le_mul_of_nonneg_right hcardR (Real.exp_pos _).le
    _ = Real.exp ((d : ℝ) * logScale N + -(4 * logScale N ^ 4)) := (Real.exp_add _ _).symm
    _ ≤ 1 := by
        apply Real.exp_le_one_iff.2
        have h1 : (d : ℝ) * logScale N ≤ logScale N * logScale N :=
          mul_le_mul_of_nonneg_right hd (by linarith)
        have hLL : 1 ≤ logScale N * logScale N := one_le_mul_of_one_le_of_one_le hL1 hL1
        have h2 : logScale N * logScale N ≤ logScale N ^ 4 := by
          have : logScale N ^ 4 = (logScale N * logScale N) * (logScale N * logScale N) := by ring
          rw [this]
          exact le_mul_of_one_le_right (by linarith) hLL
        linarith

/-- A pair of tests with separation `D' > 1` has no visits: their times lie in `[0, 1]`. -/
lemma vc_Hit₂_small {φ : ℝ → ℝ → Phase → Phase} {t₀ K : ℝ} {N m : ℕ} {τ τ' : VisitTest}
    (hτ : τ.Ok φ t₀ N m) (hτ' : τ'.Ok φ t₀ N m) (hH1 : 3 * sc eH N ≤ 1) {D' : ℝ} (hD : 1 < D') (z : Phase) :
    ¬ τ.Hit₂ φ t₀ K D' τ' z z := by
  intro h
  obtain ⟨u, u', hD'u, ⟨hu, -, -⟩, ⟨hu', -, -⟩⟩ := h
  obtain ⟨h0, h1⟩ := hτ.slab
  obtain ⟨h0', h1'⟩ := hτ'.slab
  have hb : |u - u'| ≤ 1 := abs_le.2 ⟨by linarith [hu.1, hu.2, hu'.1, hu'.2], by linarith [hu.1, hu.2, hu'.1, hu'.2]⟩
  linarith


/-- The simultaneous counts for fixed `K`, `m`: the family `vc_Gam` and the omission lemma. -/
lemma vc_G {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T)
    {K : ℝ} (hK : 0 < K) {m N : ℕ} (hN : 2 ≤ N)
    (hH1 : 3 * sc eH N ≤ 1) (hHpad : 3 * sc eH N < pad) (hHg : max 1 Cf * (3 * sc eH N) ≤ 1 / 21)
    (hH0 : 0 ≤ sc eH N) (hdN : ((81 * m + 163 : ℕ) : ℝ) ≤ logScale N)
    (μ : Measure Phase) [IsProbabilityMeasure μ] {Cv : ℝ} (hCv : 0 < Cv)
    (hq1 : ∀ τ : VisitTest, τ.Ok φ t₀ N (m + 1) →
      μ {z | ∃ u, τ.Hit φ t₀ (K + 1) u z} ≤ ENNReal.ofReal (Cv * τ.mean))
    (hq2 : ∀ τ τ' : VisitTest, τ.Ok φ t₀ N (m + 1) → τ'.Ok φ t₀ N (m + 1) → ∀ D' : ℝ, 0 < D' →
      μ {z | τ.Hit₂ φ t₀ (K + 1) D' τ' z z} ≤ ENNReal.ofReal (Cv * τ.mean₂ D' τ'))
    (T₀ : ℝ) :
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (1 - T₀ / 2)) ∧
      ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) < T₀ ∧ VisitOK φ t₀ Z O m K (9 + 16384 * Cv) := by
  have hXpos : (0 : ℝ) < (N : ℝ) ^ m :=
    pow_pos (by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                linarith) m
  have hL1 : 1 ≤ logScale N := vc_L_ge_one hN
  have hL4 : 1 ≤ logScale N ^ 4 := one_le_pow₀ hL1
  have hd1 : 1 ≤ 81 * m + 163 := by omega
  have hNn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  set Gam : Finset VisitTest := vc_Gam φ t₀ N m (vc_eps N m) (3 * sc eH N) (vc_nn N m) with hGam
  have hcard : Fintype.card (vc_Idx Gam N m) ≤ (2 * N) ^ (81 * m + 163) :=
    vc_index_card N m hN Gam (by
      have := vc_Gam_card_le φ t₀ N m (vc_eps N m) (3 * sc eH N) (vc_nn N m)
      exact this)
  have hqnn : ∀ σ : vc_Idx Gam N m, 0 ≤ vc_Q Cv σ := by
    intro σ
    cases σ with
    | inl σ =>
      have hf' := vc_ok_facts hN (vc_Gam_ok σ.2)
      exact mul_nonneg hCv.le (vp_mean_nonneg _ hf'.1 hf'.2.1.le)
    | inr p =>
      have h1 := vc_ok_facts hN (vc_Gam_ok p.1.2)
      have h2 := vc_ok_facts hN (vc_Gam_ok p.2.1.2)
      exact mul_nonneg hCv.le (vp_mean2_nonneg _ (vc_D_pos _) _ _ h1.1 h2.1 h1.2.1.le h2.2.1.le)
  have hmass : ∀ σ : vc_Idx Gam N m, μ (vc_S φ t₀ K σ) ≤ ENNReal.ofReal (vc_Q Cv σ) := by
    intro σ
    cases σ with
    | inl σ => exact hq1 σ.1 (vc_Gam_ok σ.2)
    | inr p => exact hq2 p.1.1 p.2.1.1 (vc_Gam_ok p.1.2) (vc_Gam_ok p.2.1.2) _ (vc_D_pos _)
  have hxpos : ∀ σ : vc_Idx Gam N m, 0 < 8 * logScale N ^ 4 * (1 + (N : ℝ) * vc_Q Cv σ) := by
    intro σ
    have hq := mul_nonneg hNn (hqnn σ)
    have h8 : 0 < 8 * logScale N ^ 4 := mul_pos (by norm_num) (by linarith)
    exact mul_pos h8 (by linarith)
  have hb_ge : ∀ σ : vc_Idx Gam N m, 8 * logScale N ^ 4 ≤ (vc_B N Cv σ : ℝ) := by
    intro σ
    have hNq : 0 ≤ (N : ℝ) * vc_Q Cv σ := mul_nonneg hNn (hqnn σ)
    have h1 : 1 * (1 + (N : ℝ) * vc_Q Cv σ) ≤ logScale N ^ 4 * (1 + (N : ℝ) * vc_Q Cv σ) :=
      mul_le_mul_of_nonneg_right hL4 (by linarith)
    have h2 : 8 * logScale N ^ 4 ≤ 8 * logScale N ^ 4 * (1 + (N : ℝ) * vc_Q Cv σ) := by
      have : 8 * (1 * (1 + (N : ℝ) * vc_Q Cv σ)) ≤ 8 * (logScale N ^ 4 * (1 + (N : ℝ) * vc_Q Cv σ)) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      nlinarith
    exact le_trans h2 (Nat.le_ceil _)
  have hb1 : ∀ σ : vc_Idx Gam N m, 1 ≤ vc_B N Cv σ := fun σ => Nat.ceil_pos.2 (hxpos σ)
  have hbq : ∀ σ : vc_Idx Gam N m, Real.exp 2 * ((N : ℝ) * vc_Q Cv σ) ≤ (vc_B N Cv σ : ℝ) := by
    intro σ
    have hNq : 0 ≤ (N : ℝ) * vc_Q Cv σ := mul_nonneg hNn (hqnn σ)
    have h1 : Real.exp 2 * ((N : ℝ) * vc_Q Cv σ) ≤ 8 * ((N : ℝ) * vc_Q Cv σ) :=
      mul_le_mul_of_nonneg_right vc_exp2_le hNq
    have h2 : 1 * (1 + (N : ℝ) * vc_Q Cv σ) ≤ logScale N ^ 4 * (1 + (N : ℝ) * vc_Q Cv σ) :=
      mul_le_mul_of_nonneg_right hL4 (by linarith)
    have h3 : 8 * logScale N ^ 4 * (1 + (N : ℝ) * vc_Q Cv σ) ≥ 8 * ((N : ℝ) * vc_Q Cv σ) := by
      nlinarith
    exact le_trans h1 (le_trans h3 (Nat.le_ceil _))
  have hsum : ∑ σ : vc_Idx Gam N m, Real.exp (-(vc_B N Cv σ : ℝ) / 2) ≤ 1 :=
    vc_sum_bound N (81 * m + 163) hN (vc_B N Cv) hb_ge hcard hd1 hdN
  obtain ⟨G, hGm, hGbd, hGvis⟩ := vc_abstract_counts N μ (vc_S φ t₀ K) (vc_Q Cv) (vc_B N Cv) T₀
    hqnn hmass hb1 hbq hsum
  refine ⟨G, hGm, hGbd, fun Z hZ => ?_⟩
  obtain ⟨O, hOcard, hOcount⟩ := hGvis Z hZ
  refine ⟨O, hOcard, ?_, ?_⟩
  · -- single tests
    intro τ hτ
    obtain ⟨σ, hσ, hHit, hl1, hl2, hb1', hb2', hu1, hu2⟩ :=
      vc_disc_all hf hφ ht hN hK hH1 hHpad hHg hH0 τ hτ
    have hτf := vc_ok_facts hN hτ
    have hσf := vc_ok_facts hN (vc_Gam_ok hσ)
    have hmean := vc_mean_ratio τ σ hτf.1 hτf.2.1 hl2 hσf.1 hb2' (by linarith [hτf.2.2, hb1'])
      hu2 hσf.2.1.le
    have hmean_nn : 0 ≤ σ.mean := vp_mean_nonneg σ hσf.1 hσf.2.1.le
    have hτmean : 0 ≤ τ.mean := vp_mean_nonneg τ hτf.1 hτf.2.1.le
    let idx : vc_Idx Gam N m := Sum.inl ⟨σ, hσ⟩
    have hsub : live O (fun j => ∃ u, τ.Hit φ t₀ K u (Z j)) ⊆
        Finset.univ.filter (fun j => j ∉ O ∧ Z j ∈ vc_S φ t₀ K idx) := by
      intro j hj
      unfold live at hj
      rw [Finset.mem_filter] at hj ⊢
      obtain ⟨_, hjO, u, hu⟩ := hj
      exact ⟨Finset.mem_univ _, hjO, u, hHit u _ hu⟩
    have hc1 := Finset.card_le_card hsub
    have hc1' : ((live O (fun j => ∃ u, τ.Hit φ t₀ K u (Z j))).card : ℝ) ≤
        ((Finset.univ.filter (fun j => j ∉ O ∧ Z j ∈ vc_S φ t₀ K idx)).card : ℝ) := by
      exact_mod_cast hc1
    have hc2 := hOcount idx
    have hbR : (vc_B N Cv idx : ℝ) ≤ 8 * logScale N ^ 4 * (1 + (N : ℝ) * (Cv * σ.mean)) + 1 := by
      have := Nat.ceil_lt_add_one (hxpos idx).le
      have e : (N : ℝ) * vc_Q Cv idx = (N : ℝ) * (Cv * σ.mean) := rfl
      rw [← e]
      exact this.le
    have harith := vc_arith (logScale N ^ 4) Cv N τ.mean σ.mean hL4 hCv.le hNn hτmean
      (by linarith) hmean_nn
    have hfin := hc1'.trans_lt hc2
    calc ((live O (fun j => ∃ u, τ.Hit φ t₀ K u (Z j))).card : ℝ)
        ≤ (vc_B N Cv idx : ℝ) := hfin.le
      _ ≤ 8 * logScale N ^ 4 * (1 + (N : ℝ) * (Cv * σ.mean)) + 1 := hbR
      _ ≤ (9 + 16384 * Cv) * logScale N ^ 4 * (1 + (N : ℝ) * τ.mean) := harith
  · -- pairs of tests
    intro τ τ' hτ hτ' D' hD'low
    rw [vc_rpow_neg] at hD'low
    have hτf := vc_ok_facts hN hτ
    have hτ'f := vc_ok_facts hN hτ'
    rcases le_or_gt D' 1 with hD1 | hD1
    · have hD'pos : 0 < D' := lt_of_lt_of_le (inv_pos.2 hXpos) hD'low
      obtain ⟨n, hnlt, hDlo, hDhi⟩ := vc_dyadic hN hD'pos hD1 hD'low
      obtain ⟨σ, hσ, hHσ, hl1, hl2, hb1', hb2', hu1, hu2⟩ :=
        vc_disc_all hf hφ ht hN hK hH1 hHpad hHg hH0 τ hτ
      obtain ⟨σ', hσ', hHσ', hl1', hl2', hb1'', hb2'', hu1', hu2'⟩ :=
        vc_disc_all hf hφ ht hN hK hH1 hHpad hHg hH0 τ' hτ'
      have hσf := vc_ok_facts hN (vc_Gam_ok hσ)
      have hσ'f := vc_ok_facts hN (vc_Gam_ok hσ')
      have hDn : (0 : ℝ) < vc_D (⟨n, hnlt⟩ : Fin (N ^ m)) := vc_D_pos _
      let idx : vc_Idx Gam N m := Sum.inr (⟨σ, hσ⟩, ⟨σ', hσ'⟩, ⟨n, hnlt⟩)
      have hsub : live O (fun j => τ.Hit₂ φ t₀ K D' τ' (Z j) (Z j)) ⊆
          Finset.univ.filter (fun j => j ∉ O ∧ Z j ∈ vc_S φ t₀ K idx) := by
        intro j hj
        unfold live at hj
        rw [Finset.mem_filter] at hj ⊢
        obtain ⟨_, hjO, u, u', hDu, h1, h2⟩ := hj
        exact ⟨Finset.mem_univ _, hjO, u, u', le_trans hDlo hDu, hHσ u _ h1, hHσ' u' _ h2⟩
      have hc1 := Finset.card_le_card hsub
      have hc1' : ((live O (fun j => τ.Hit₂ φ t₀ K D' τ' (Z j) (Z j))).card : ℝ) ≤
          ((Finset.univ.filter (fun j => j ∉ O ∧ Z j ∈ vc_S φ t₀ K idx)).card : ℝ) := by
        exact_mod_cast hc1
      have hc2 := hOcount idx
      have hbR : (vc_B N Cv idx : ℝ) ≤
          8 * logScale N ^ 4 * (1 + (N : ℝ) * (Cv * σ.mean₂ (vc_D (⟨n, hnlt⟩ : Fin (N ^ m))) σ')) + 1 := by
        have := Nat.ceil_lt_add_one (hxpos idx).le
        have e : (N : ℝ) * vc_Q Cv idx = (N : ℝ) * (Cv * σ.mean₂ (vc_D (⟨n, hnlt⟩ : Fin (N ^ m))) σ') := rfl
        rw [← e]
        exact this.le
      have hmean2 := vc_mean2_ratio (vc_D (⟨n, hnlt⟩ : Fin (N ^ m))) D' hDn hDlo hDhi σ σ' τ τ'
        hτf.1 hτ'f.1 hτf.2.1.le hτ'f.2.1.le hl2 hσf.1 hb2' (by linarith [hτf.2.2, hb1'])
        hu2 hσf.2.1.le hl2' hσ'f.1 hb2'' (by linarith [hτ'f.2.2, hb1''])
        hu2' hσ'f.2.1.le
      have hμ : 0 ≤ τ.mean₂ D' τ' := vp_mean2_nonneg D' hD'pos τ τ' hτf.1 hτ'f.1 hτf.2.1.le hτ'f.2.1.le
      have hx0 : 0 ≤ σ.mean₂ (vc_D (⟨n, hnlt⟩ : Fin (N ^ m))) σ' :=
        vp_mean2_nonneg _ hDn σ σ' hσf.1 hσ'f.1 hσf.2.1.le hσ'f.2.1.le
      have harith := vc_arith (logScale N ^ 4) Cv N (τ.mean₂ D' τ') _ hL4 hCv.le hNn hμ hmean2 hx0
      have hfin := hc1'.trans_lt hc2
      calc ((live O (fun j => τ.Hit₂ φ t₀ K D' τ' (Z j) (Z j))).card : ℝ)
          ≤ (vc_B N Cv idx : ℝ) := hfin.le
        _ ≤ 8 * logScale N ^ 4 * (1 + (N : ℝ) * (Cv * σ.mean₂ (vc_D (⟨n, hnlt⟩ : Fin (N ^ m))) σ')) + 1 := hbR
        _ ≤ (9 + 16384 * Cv) * logScale N ^ 4 * (1 + (N : ℝ) * τ.mean₂ D' τ') := harith
    · have hempty : live O (fun j => τ.Hit₂ φ t₀ K D' τ' (Z j) (Z j)) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro j hj
        unfold live at hj
        rw [Finset.mem_filter] at hj
        exact vc_Hit₂_small hτ hτ' hH1 hD1 (Z j) hj.2.2
      rw [hempty]
      simp only [Finset.card_empty, Nat.cast_zero]
      have hD'pos : 0 < D' := by linarith
      have hμ : 0 ≤ τ.mean₂ D' τ' := vp_mean2_nonneg D' hD'pos τ τ' hτf.1 hτ'f.1 hτf.2.1.le hτ'f.2.1.le
      have hA : 0 ≤ 1 + (N : ℝ) * τ.mean₂ D' τ' := by
        have := mul_nonneg hNn hμ
        linarith
      have hC : 0 ≤ (9 + 16384 * Cv) * logScale N ^ 4 := by
        have : 0 ≤ logScale N ^ 4 := by linarith
        positivity
      exact mul_nonneg hC hA


/-- The simultaneous visit counts (`visit_counts` in `ChaosF/Section3/Sampling.lean`, L1494-1552). -/
theorem visit_counts_proof (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∀ K : ℝ, 0 < K → ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G,
        ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧ VisitOK φ t₀ Z O m K C := by
  refine ⟨2 * a + 2, by linarith, ?_⟩
  intro K hK m
  obtain ⟨Cv, hCv, N₁, hprob⟩ := visit_probability_proof T pad Cf cf (K + 1) (by linarith) (m + 1)
  -- thresholds for the smallness of `sc eH N`, uniform in the data
  obtain ⟨NH, hNH⟩ := vp_sc_small (min (1 / 3) (1 / (63 * max 1 |Cf|)))
    (lt_min (by norm_num) (by
      apply div_pos one_pos
      have : (0 : ℝ) < max 1 |Cf| := lt_of_lt_of_le one_pos (le_max_left _ _)
      positivity))
  obtain ⟨NP, hNP⟩ : ∃ NP : ℕ, 0 < pad → ∀ N : ℕ, NP ≤ N → sc eH N ≤ pad / 4 := by
    by_cases hpad : 0 < pad
    · obtain ⟨NP, h⟩ := vp_sc_small (pad / 4) (by linarith)
      exact ⟨NP, fun _ N hN => h N hN⟩
    · exact ⟨0, fun h => absurd h hpad⟩
  set NL : ℕ := ⌈Real.exp ((81 * m + 163 : ℕ) : ℝ)⌉₊ with hNL
  refine ⟨9 + 16384 * Cv, by linarith, max (max N₁ NH) (max NL (max 2 NP)), ?_⟩
  intro f hf φ hφ N hN hN2 t₀ ht
  have hsplit : N₁ ≤ N ∧ NH ≤ N ∧ NL ≤ N ∧ NP ≤ N := by omega
  obtain ⟨hN1, hNHN, hNLN, hNPN⟩ := hsplit
  have hpad : 0 < pad := hf.pad_pos
  have hCfpos : 0 < Cf := hf.C_pos
  have hsc : sc eH N ≤ min (1 / 3) (1 / (63 * max 1 |Cf|)) := hNH N hNHN
  have hscP : sc eH N ≤ pad / 4 := hNP hpad N hNPN
  have hscpos : 0 < sc eH N := by
    unfold sc
    exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  have hH1 : 3 * sc eH N ≤ 1 := by
    have : min (1 / 3) (1 / (63 * max 1 |Cf|)) ≤ 1 / 3 := min_le_left _ _
    linarith
  have hHpad : 3 * sc eH N < pad := by linarith
  have habs : max 1 |Cf| = max 1 Cf := by rw [abs_of_pos hCfpos]
  have hHg : max 1 Cf * (3 * sc eH N) ≤ 1 / 21 := by
    have hM : (0 : ℝ) < max 1 Cf := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hε : min (1 / 3) (1 / (63 * max 1 |Cf|)) ≤ 1 / (63 * max 1 Cf) := by
      rw [habs]; exact min_le_right _ _
    have h3 : 3 * sc eH N ≤ 1 / (21 * max 1 Cf) := by
      have e : 3 * (1 / (63 * max 1 Cf)) = 1 / (21 * max 1 Cf) := by
        field_simp
        ring
      linarith
    calc max 1 Cf * (3 * sc eH N) ≤ max 1 Cf * (1 / (21 * max 1 Cf)) :=
          mul_le_mul_of_nonneg_left h3 hM.le
      _ = 1 / 21 := by field_simp
  have hH0 : 0 ≤ sc eH N := hscpos.le
  have hdN : ((81 * m + 163 : ℕ) : ℝ) ≤ logScale N := by
    have hexp : Real.exp ((81 * m + 163 : ℕ) : ℝ) ≤ (N : ℝ) := by
      have h1 : Real.exp ((81 * m + 163 : ℕ) : ℝ) ≤ (NL : ℝ) := Nat.le_ceil _
      have h2 : (NL : ℝ) ≤ N := by exact_mod_cast hNLN
      linarith
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h := Real.log_le_log (Real.exp_pos _) (show Real.exp ((81 * m + 163 : ℕ) : ℝ) ≤ 2 * (N : ℝ) by
      linarith)
    rw [Real.log_exp] at h
    exact h
  haveI hμ : IsProbabilityMeasure (RepulsiveChaos.markLaw f t₀) :=
    (dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hpad ht)).1
  have hprodEq : RepulsiveChaos.productLaw f t₀ N =
      Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t₀) :=
    (dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hpad ht)).2 N
  have hpr := hprob f hf φ hφ N hN1 t₀ ht
  obtain ⟨G, hGm, hGbd, hGvis⟩ := vc_G hf hφ ht hK hN2 hH1 hHpad hHg hH0 hdN
    (RepulsiveChaos.markLaw f t₀) hCv hpr.1 hpr.2 ((2 * a + 2) * likelihoodScale N)
  have hp1 : 1 ≤ likelihoodScale N := by
    unfold likelihoodScale
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by unfold eta; norm_num)
  refine ⟨G, ?_, ?_⟩
  · unfold SampleGood
    refine ⟨hGm, ?_⟩
    rw [hprodEq, one_mul]
    refine hGbd.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    linarith
  · intro Z hZ
    obtain ⟨O, hOc, hV⟩ := hGvis Z hZ
    exact ⟨O, hOc.le, hV⟩

end ChaosF.Proofs
