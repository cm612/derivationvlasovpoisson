module

public import ChaosF.Section3.Proofs.DpHitSet

/-! # Part F, Section 3: the deterministic list from a greedy hitting set (prefix `dpl_`)

`dpl_core`: the tests `tst i l` (slabs `[l a, l a + a]`, width `y`, speed `U'`) of the partners `i` of the
recipients `R`, for `l < Kn`, form a list `Lst` built from a greedy hitting set `S` (`dp_hs1`) of the two
partner families `A₁ j`, `A₂ j` (`j ∈ R`).  The list has at most `n (2Hs/a+1)` tests, its sum of `meanSharp`
is at most `n² U'² y⁴ (3Hs) 4/D2²` (`dp_hs3`), and then `ListOK` (first clause) bounds `#R`.
The physical inputs (each recipient is hit by a test of each of its partners, the tests are `Ok`, the
numerical bounds) are explicit hypotheses here. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

variable {N : ℕ}

theorem dpl_core (φ : ℝ → ℝ → Phase → Phase) (t₀ K C κ c₁ : ℝ) (m m₀ : ℕ) (Z : Config N) (O : Finset (Fin N))
    (hLO : ListOK φ t₀ Z O m m₀ K κ c₁ C) (hN : 2 ≤ N)
    (R : Finset (Fin N)) (hRO : ∀ j ∈ R, j ∉ O)
    (Pn A₁ A₂ : Fin N → Finset (Fin N)) (τ : Fin N → Fin N → ℝ)
    (M n a y U' D2 Hs Q : ℝ) (Kn : ℕ) (tst : Fin N → ℕ → VisitTest)
    (hM : 0 < M) (ha : 0 < a) (hU' : 0 ≤ U') (hD2 : 0 < D2)
    (hA1 : ∀ j ∈ R, A₁ j ⊆ Pn j) (hA2 : ∀ j ∈ R, A₂ j ⊆ Pn j)
    (hc1 : ∀ j ∈ R, M / 4 ≤ ((A₁ j).card : ℝ)) (hc2 : ∀ j ∈ R, M / 4 ≤ ((A₂ j).card : ℝ))
    (hsep : ∀ j ∈ R, ∀ i₁ ∈ A₁ j, ∀ i₂ ∈ A₂ j, τ j i₁ + D2 ≤ τ j i₂)
    (hn : ((R.biUnion Pn).card : ℝ) * (4 / M) * Real.log (2 * N) + 2 ≤ n)
    (htst : ∀ i ∈ R.biUnion Pn, ∀ l ∈ range Kn,
      (tst i l).start = (l : ℝ) * a ∧ (tst i l).len = a ∧ (tst i l).B = y ∧ (tst i l).U = U')
    (hok : ∀ i ∈ R.biUnion Pn, ∀ l ∈ range Kn, (tst i l).Ok φ t₀ N m ∧ (tst i l).B / (tst i l).U ≤ D2 / 8)
    (hbound : (N : ℝ) ^ (-(m : ℝ)) ≤ D2)
    (hpart : ∀ j ∈ R, ∀ i ∈ Pn j, ∃ l ∈ range Kn, (tst i l).Hit φ t₀ K (τ j i) (Z j))
    (hKn : (Kn : ℝ) ≤ 2 * Hs / a + 1) (hKa : (Kn : ℝ) * a ≤ 3 * Hs)
    (hQ1 : n * (2 * Hs / a + 1) ≤ Q)
    (hQ2 : (N : ℝ) * n ^ 2 * U' ^ 2 * y ^ 4 * (3 * Hs) * 4 / D2 ^ 2 ≤ Q)
    (hQdef : Q = likelihoodScale N * sc (-(2 * κ) * eP) N) :
    (R.card : ℝ) ≤ C * likelihoodScale N * sc (-κ * eP) N := by
  set X := R.biUnion Pn with hX
  set I : Finset (Fin N × Bool) := R ×ˢ (Finset.univ : Finset Bool) with hI
  set F : Fin N × Bool → Finset (Fin N) := fun p => if p.2 then A₁ p.1 else A₂ p.1 with hFdef
  have hF : ∀ p ∈ I, F p ⊆ X := by
    rintro ⟨j, b⟩ hp x hx
    have hj : j ∈ R := (Finset.mem_product.1 hp).1
    cases b
    · exact Finset.mem_biUnion.2 ⟨j, hj, hA2 j hj (by simpa [hFdef] using hx)⟩
    · exact Finset.mem_biUnion.2 ⟨j, hj, hA1 j hj (by simpa [hFdef] using hx)⟩
  have hc : ∀ p ∈ I, M / 4 ≤ ((F p).card : ℝ) := by
    rintro ⟨j, b⟩ hp
    have hj : j ∈ R := (Finset.mem_product.1 hp).1
    cases b
    · simpa [hFdef] using hc2 j hj
    · simpa [hFdef] using hc1 j hj
  obtain ⟨S, hSX, hShit, hSc⟩ := dp_hs1 X I F (M / 4) (by positivity) hF hc
  have hRN : (R.card : ℝ) ≤ N := by
    have := Finset.card_le_univ R
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have hIc : (I.card : ℝ) = 2 * R.card := by
    simp only [hI, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    push_cast; ring
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : Real.log (I.card : ℝ) ≤ Real.log (2 * N) := by
    by_cases h0 : (I.card : ℝ) = 0
    · rw [h0, Real.log_zero]
      exact Real.log_nonneg (by linarith)
    · have hpos : (0 : ℝ) < I.card := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      exact Real.log_le_log hpos (by rw [hIc]; linarith)
  have hXlog : 0 ≤ (X.card : ℝ) * (4 / M) * Real.log (2 * N) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hSn : (S.card : ℝ) ≤ n := by
    have e : (X.card : ℝ) / (M / 4) = X.card * (4 / M) := by
      rw [div_div_eq_mul_div]; ring
    have h1 : (X.card : ℝ) * (4 / M) * Real.log (I.card : ℝ) ≤ (X.card : ℝ) * (4 / M) * Real.log (2 * N) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    rw [e] at hSc
    linarith
  set Lst : Finset VisitTest := (S ×ˢ range Kn).image (fun p => tst p.1 p.2) with hLst
  have hLcard : (Lst.card : ℝ) ≤ n * (2 * Hs / a + 1) := by
    have h1 : Lst.card ≤ S.card * Kn := by
      calc Lst.card ≤ (S ×ˢ range Kn).card := Finset.card_image_le
        _ = S.card * Kn := by rw [Finset.card_product, Finset.card_range]
    have h2 : (Lst.card : ℝ) ≤ S.card * Kn := by exact_mod_cast h1
    have h3 : (S.card : ℝ) * Kn ≤ n * (2 * Hs / a + 1) :=
      mul_le_mul hSn hKn (by positivity) hn0
    linarith
  have hsum : ∑ x ∈ Lst, ∑ y' ∈ Lst, x.meanSharp D2 y' ≤
      (S.card : ℝ) ^ 2 * (U' ^ 2 * y ^ 4) * ((Kn : ℝ) * a) * (4 / D2 ^ 2) :=
    dp_hs3 D2 a y U' Kn S tst hD2 ha hU' (fun i hi l hl => htst i (hSX hi) l hl)
  have hS2 : (S.card : ℝ) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) hSn 2
  have hstep : (S.card : ℝ) ^ 2 * (U' ^ 2 * y ^ 4) * ((Kn : ℝ) * a) * (4 / D2 ^ 2) ≤
      n ^ 2 * (U' ^ 2 * y ^ 4) * (3 * Hs) * (4 / D2 ^ 2) := by
    have h4 : 0 ≤ 4 / D2 ^ 2 := by positivity
    have hp : 0 ≤ U' ^ 2 * y ^ 4 := by positivity
    have hK0 : 0 ≤ (Kn : ℝ) * a := by positivity
    calc (S.card : ℝ) ^ 2 * (U' ^ 2 * y ^ 4) * ((Kn : ℝ) * a) * (4 / D2 ^ 2)
        ≤ n ^ 2 * (U' ^ 2 * y ^ 4) * ((Kn : ℝ) * a) * (4 / D2 ^ 2) := by gcongr
      _ ≤ n ^ 2 * (U' ^ 2 * y ^ 4) * (3 * Hs) * (4 / D2 ^ 2) := by gcongr
  have hsumQ : (N : ℝ) * ∑ x ∈ Lst, ∑ y' ∈ Lst, x.meanSharp D2 y' ≤
      likelihoodScale N * sc (-(2 * κ) * eP) N := by
    rw [← hQdef]
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have e2 : (N : ℝ) * n ^ 2 * U' ^ 2 * y ^ 4 * (3 * Hs) * 4 / D2 ^ 2 =
        (N : ℝ) * (n ^ 2 * (U' ^ 2 * y ^ 4) * (3 * Hs) * (4 / D2 ^ 2)) := by ring
    have h5 := mul_le_mul_of_nonneg_left (hsum.trans hstep) hN0
    linarith [hQ2, e2]
  have hLQ : (Lst.card : ℝ) ≤ likelihoodScale N * sc (-(2 * κ) * eP) N := hQdef ▸ hLcard.trans hQ1
  have hLO' := hLO Lst Lst D2 (fun τ' hτ' => by
      rw [Finset.union_self] at hτ'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hτ'
      exact hok p.1 (hSX (Finset.mem_product.1 hp).1) p.2 (Finset.mem_product.1 hp).2) hbound hLQ hLQ hsumQ
  have hsub : R ⊆ live O (fun j => ∃ τ ∈ Lst, ∃ τ' ∈ Lst, τ.Hit₂ φ t₀ K D2 τ' (Z j) (Z j)) := by
    intro j hj
    obtain ⟨i₁, hi₁⟩ := hShit (j, true) (by simp [hI, hj])
    obtain ⟨i₂, hi₂⟩ := hShit (j, false) (by simp [hI, hj])
    have hi₁A : i₁ ∈ A₁ j := by simpa [hFdef] using (Finset.mem_inter.1 hi₁).1
    have hi₂A : i₂ ∈ A₂ j := by simpa [hFdef] using (Finset.mem_inter.1 hi₂).1
    have hi₁S : i₁ ∈ S := (Finset.mem_inter.1 hi₁).2
    have hi₂S : i₂ ∈ S := (Finset.mem_inter.1 hi₂).2
    obtain ⟨l₁, hl₁, hh₁⟩ := hpart j hj i₁ (hA1 j hj hi₁A)
    obtain ⟨l₂, hl₂, hh₂⟩ := hpart j hj i₂ (hA2 j hj hi₂A)
    have hsp := hsep j hj i₁ hi₁A i₂ hi₂A
    have hD : D2 ≤ |τ j i₁ - τ j i₂| := by
      rw [abs_sub_comm]
      exact le_abs.2 (Or.inl (by linarith))
    simp only [live, Finset.mem_filter]
    refine ⟨Finset.mem_univ j, hRO j hj, tst i₁ l₁, ?_, tst i₂ l₂, ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨(i₁, l₁), Finset.mem_product.2 ⟨hi₁S, hl₁⟩, rfl⟩
    · exact Finset.mem_image.2 ⟨(i₂, l₂), Finset.mem_product.2 ⟨hi₂S, hl₂⟩, rfl⟩
    · unfold VisitTest.Hit₂
      exact ⟨τ j i₁, τ j i₂, hD, hh₁, hh₂⟩
  have hcardR : (R.card : ℝ) ≤ ((live O fun j => ∃ τ ∈ Lst, ∃ τ' ∈ Lst,
      τ.Hit₂ φ t₀ K D2 τ' (Z j) (Z j)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith [hLO'.1, hcardR]

end ChaosF.Proofs

end
