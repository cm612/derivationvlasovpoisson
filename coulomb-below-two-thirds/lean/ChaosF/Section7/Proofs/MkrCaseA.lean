module

public import ChaosF.Section7.SignedDefs
public import ChaosF.Section6.Proofs.InitialFinalScales
public import ChaosF.Section7.Proofs.MkrCaseB

/-! # Deterministic decomposition of the marker difference (J5a)

Statement `mkr_case_decomp` (fixed; J5b uses it exactly as written here).
Hypotheses: the scale facts `hexp`, `hsc`, `hcap`, `heρ`, `hρR`, `hbig`, `hmτ` hold for `N ≥ N₀`
(to be supplied by J5b); `hcase` is the case of the marker; `hmm`, `hcov` are the matchings
of `MarkerMatching` in the form used by `MkrCaseInputs`.
-/

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set S6
open scoped ENNReal

/-- **Deterministic decomposition of the marker difference on the coarse list `S`.**
At the shift `Zh + ξ` (offsets in the unit ball), the difference of the two marked sums over `S`
is the sum over the matchings `M r` of the variables `Xmk` of the single pairs (frozen others
replaced by the offsets `ξ` of the pair itself). -/
theorem mkr_case_decomp {F : Pred} {N : ℕ} {s : ℝ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 3 / 2) (hsc : 8 * scRf N ≤ scBf N)
    (hcap : 0 < F.E.ε N) (heρ : F.E.ε N ≤ scRho N) (hρR : scRho N ≤ scRf N)
    (hbig : sch1 N ≤ 2 * hMark N)
    {A Λ : ℝ} (hA : 8 ≤ A) (Zh : Config N) (ξ : Fin N → Pos) (hξ : ∀ l, ‖ξ l‖ ≤ 1)
    {E₁ E₂ : ℝ → ℝ} {t₁ t₂ a' h' α h₀ : ℝ} (hcase : MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀)
    (S : Finset (Fin N)) {K : ℕ} {n : Fin K → ℕ} (M : ∀ r, Fin (n r) → Fin N × Fin N)
    (w : ∀ r, Fin (n r) → Fin N)
    (hmm : ∀ r, MarkMatch F s A Λ Zh S t₁ t₂ a' h' (M r) (w r))
    (hcov : ∀ i ∈ S, ∀ j ∈ S, i < j → F.Cand s Zh A (Icc t₁ t₂) i j →
      (∃ k, k ≠ i ∧ k ≠ j ∧ (MarkEnc F s Zh h' i k ∨ MarkEnc F s Zh h' j k)) →
      ∃! p : (r : Fin K) × Fin (n r), M p.1 p.2 = (i, j) ∨ M p.1 p.2 = (j, i)) :
    F.Pi s (shift Zh ξ) E₁ (Icc t₁ t₂) S - F.Pi s (shift Zh ξ) E₂ (Icc t₁ t₂) S =
      ∑ r, ∑ e, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) (M r) ξ {e} (fun d => (ξ (M r d).1, ξ (M r d).2)) e := by
  classical
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hM : 0 < hMark N := mul_pos (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hn _)
  have hPok : P.Ok := by rw [← h.prof]; exact hP
  have hrad := h.ok.smoothed.radial
  obtain ⟨hstart, hstop⟩ := mkr_decomp_times hcase
  have hsupp := mkr_case_support hPok hM hbig hcase
  obtain ⟨Td, hTd⟩ : ∃ Td : Fin N × Fin N → ℝ, ∀ q, Td q =
      F.mult s (shift Zh ξ) q.1 q.2 * (F.mark s (shift Zh ξ) E₁ q.1 q.2 - F.mark s (shift Zh ξ) E₂ q.1 q.2) *
        F.work s (shift Zh ξ) (Icc t₁ t₂) q.1 q.2 := ⟨_, fun q => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Fin N × Fin N), Q = (S ×ˢ S).filter (fun q => q.1 < q.2) := ⟨_, rfl⟩
  have hL : ∀ E : ℝ → ℝ, F.Pi s (shift Zh ξ) E (Icc t₁ t₂) S = ∑ q ∈ Q,
      F.mult s (shift Zh ξ) q.1 q.2 * F.mark s (shift Zh ξ) E q.1 q.2 * F.work s (shift Zh ξ) (Icc t₁ t₂) q.1 q.2 := by
    intro E
    rw [hQ]
    unfold Pred.Pi
    simp only [Finset.sum_filter, Finset.sum_product]
  have hD : F.Pi s (shift Zh ξ) E₁ (Icc t₁ t₂) S - F.Pi s (shift Zh ξ) E₂ (Icc t₁ t₂) S = ∑ q ∈ Q, Td q := by
    rw [hL E₁, hL E₂, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [hTd]
    ring
  -- the index map from the matchings to the ordered pairs
  obtain ⟨φ, hφ⟩ : ∃ φ : (Σ r : Fin K, Fin (n r)) → Fin N × Fin N, ∀ p, φ p =
      if (M p.1 p.2).1 < (M p.1 p.2).2 then M p.1 p.2 else ((M p.1 p.2).2, (M p.1 p.2).1) := ⟨_, fun p => rfl⟩
  have hne : ∀ p : (Σ r : Fin K, Fin (n r)), (M p.1 p.2).1 ≠ (M p.1 p.2).2 := fun p => ((hmm p.1).cand p.2).1
  have hφcase : ∀ p, M p.1 p.2 = φ p ∨ M p.1 p.2 = ((φ p).2, (φ p).1) := by
    intro p
    rw [hφ]
    split_ifs with hlt
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcases : ∀ p, ((φ p).1 = (M p.1 p.2).1 ∧ (φ p).2 = (M p.1 p.2).2) ∨
      ((φ p).1 = (M p.1 p.2).2 ∧ (φ p).2 = (M p.1 p.2).1) := by
    intro p
    rw [hφ]
    split_ifs with hlt
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hφlt : ∀ p, (φ p).1 < (φ p).2 := by
    intro p
    by_cases hl : (M p.1 p.2).1 < (M p.1 p.2).2
    · rw [hφ, if_pos hl]
      exact hl
    · rw [hφ, if_neg hl]
      exact lt_of_le_of_ne (not_lt.mp hl) (hne p).symm
  have hφmem : ∀ p, (φ p).1 ∈ S ∧ (φ p).2 ∈ S := by
    intro p
    rcases hcases p with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact (hmm p.1).mem p.2
    · rw [h1, h2]; exact ⟨((hmm p.1).mem p.2).2, ((hmm p.1).mem p.2).1⟩
  have hφQ : ∀ p, φ p ∈ Q := by
    intro p
    rw [hQ]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (hφmem p), hφlt p⟩
  have hcandp : ∀ p, F.Cand s Zh A (Icc t₁ t₂) (φ p).1 (φ p).2 := by
    intro p
    rcases hcases p with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ((hmm p.1).cand p.2)
    · rw [h1, h2]; exact mkr_cand_swap s Zh ((hmm p.1).cand p.2)
  have hwit : ∀ p, ∃ k, k ≠ (φ p).1 ∧ k ≠ (φ p).2 ∧
      (MarkEnc F s Zh h' (φ p).1 k ∨ MarkEnc F s Zh h' (φ p).2 k) := by
    intro p
    have hen := (hmm p.1).enc p.2
    have htr := (hmm p.1).third p.2 p.2
    refine ⟨w p.1 p.2, ?_⟩
    rcases hcases p with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨htr.1, htr.2, hen⟩
    · rw [h1, h2]; exact ⟨htr.2, htr.1, Or.comm.mp hen⟩
  have hinj : Function.Injective φ := by
    intro p p' hpp
    obtain ⟨p₀, _, huniq⟩ := hcov (φ p).1 (hφmem p).1 (φ p).2 (hφmem p).2 (hφlt p) (hcandp p) (hwit p)
    have e1 : p = p₀ := huniq p (hφcase p)
    have e2 : p' = p₀ := by
      apply huniq p'
      have := hφcase p'
      rw [← hpp] at this
      exact this
    exact e1.trans e2.symm
  have hRHS : ∑ r, ∑ e, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) (M r) ξ {e} (fun d => (ξ (M r d).1, ξ (M r d).2)) e =
      ∑ p : (Σ r : Fin K, Fin (n r)), Td (φ p) := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro e _
    rw [mkr_xmk_eq E₁ E₂ Zh (Icc t₁ t₂) (M r) (hmm r).matching ξ hξ e, hTd, hφ]
    dsimp only
    split_ifs with hl
    · ring
    · rw [mkr_mult_swap s (shift Zh ξ) (M r e).1 (M r e).2, mkr_mark_swap s (shift Zh ξ) E₁ (M r e).1 (M r e).2,
        mkr_mark_swap s (shift Zh ξ) E₂ (M r e).1 (M r e).2,
        mkr_work_swap s (shift Zh ξ) (Icc t₁ t₂) (M r e).1 (M r e).2 hrad]
      ring
  have hsumimg : ∑ p : (Σ r : Fin K, Fin (n r)), Td (φ p) = ∑ q ∈ Finset.univ.image φ, Td q :=
    (Finset.sum_image (fun p _ p' _ h => hinj h)).symm
  have himgsub : Finset.univ.image φ ⊆ Q := by
    intro q hq
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
    exact hφQ p
  have hzero : ∀ q ∈ Q, q ∉ Finset.univ.image φ → Td q = 0 := by
    intro q hq hqi
    rw [hQ, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨hS1, hS2⟩, hlt⟩ := hq
    by_cases hc : F.Cand s Zh A (Icc t₁ t₂) q.1 q.2
    · by_cases hw : ∃ k, k ≠ q.1 ∧ k ≠ q.2 ∧ (MarkEnc F s Zh h' q.1 k ∨ MarkEnc F s Zh h' q.2 k)
      · exfalso
        obtain ⟨p₀, hp₀, _⟩ := hcov q.1 hS1 q.2 hS2 hlt hc hw
        apply hqi
        refine Finset.mem_image.mpr ⟨p₀, Finset.mem_univ _, ?_⟩
        rcases hp₀ with h1 | h1
        · simp [hφ, h1, hlt]
        · simp [hφ, h1, hlt, not_lt.mpr hlt.le]
      · push_neg at hw
        have hnw : ∀ k ∈ (Finset.univ.erase q.1).erase q.2,
            ¬ MarkEnc F s Zh h' q.1 k ∧ ¬ MarkEnc F s Zh h' q.2 k := fun k hk =>
          hw k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
        have m1 := mkr_mark_one h hP hexp Zh ξ hξ h' q.1 q.2 E₁ (fun t ht => (hsupp t ht).1) hnw
        have m2 := mkr_mark_one h hP hexp Zh ξ hξ h' q.1 q.2 E₂ (fun t ht => (hsupp t ht).2) hnw
        rw [hTd, m1, m2]
        simp
    · have hw0 := mkr_work_zero_nocand h hP hexp hsc hcap heρ hρR hA Zh ξ hξ q.1 q.2 hlt.ne t₁ t₂
        hstart hstop hc
      rw [hTd, hw0]
      simp
  have hsub := Finset.sum_subset himgsub hzero
  rw [hD, hRHS, hsumimg, hsub]

end ChaosF.S7
