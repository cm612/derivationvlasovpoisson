module

public import ChaosF.Section9.Proofs.LngATwoUnion

/-! # Part F, Section 9: the two-visit bound outside the nontrivial catalogue range -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest Set Classical

lemma lngA_two_nonneg {N : ℕ} (hN : 2 ≤ N) {P : Pm} (D : Block N) (L₁ L₂ : Finset VisitTest)
    (D' : ℝ) (hd : 0 < D') (hL : ∀ τ ∈ L₁ ∪ L₂, LOk P D τ) :
    0 ≤ (N : ℝ) * ∑ τ ∈ L₁, ∑ τ' ∈ L₂, τ.meanSharp D' τ' := by
  have hfacts (τ : VisitTest) (hτ : τ ∈ L₁ ∪ L₂) : 0 ≤ τ.len ∧ 0 < τ.U ∧ 0 < τ.B := by
    have hok := hL τ hτ
    exact lngA_grid_ok_facts (H := sc xT N) (m := P.m) hN ⟨hok.path, hok.slab, hok.mesh, hok.poly⟩
  apply mul_nonneg (Nat.cast_nonneg _)
  refine Finset.sum_nonneg fun τ hτ => Finset.sum_nonneg fun τ' hτ' => ?_
  obtain ⟨hl, hu, _⟩ := hfacts τ (Finset.mem_union_left _ hτ)
  obtain ⟨hl', hu', _⟩ := hfacts τ' (Finset.mem_union_right _ hτ')
  exact lngA_meanSharp_nonneg hd τ τ' hl hl' hu.le hu'.le

lemma lngA_two_trivial {N : ℕ} (hN : 2 ≤ N) {P : Pm} (hc : 1 ≤ P.C) (D : Block N)
    (hH : 3 * sc xT N ≤ 1) (L₁ L₂ : Finset VisitTest) (D' : ℝ) (hd : 0 < D')
    (hL : ∀ τ ∈ L₁ ∪ L₂, LOk P D τ)
    (hbad : ¬ ((L₁.card : ℝ) ≤ N ∧ (L₂.card : ℝ) ≤ N ∧ D' ≤ 1)) :
  let M := N * ∑ τ ∈ L₁, ∑ τ' ∈ L₂, τ.meanSharp D' τ'
  ((live D.O fun i => ∃ τ ∈ L₁, ∃ τ' ∈ L₂, ∃ u u', D' ≤ |u - u'| ∧ Hits P D τ u i ∧ Hits P D τ' u' i).card : ℝ) ≤ cap (N := N) P (L₁.card + L₂.card) M ∧
  ((live D.O fun i => Sec D i ∧ ∃ τ ∈ L₁, ∃ τ' ∈ L₂, ∃ u u', D' ≤ |u - u'| ∧ Hits P D τ u i ∧ Hits P D τ' u' i).card : ℝ) ≤
    cap (N := N) P (L₁.card + L₂.card) (sc xrho N * M) := by
  intro M
  have hM : 0 ≤ M := lngA_two_nonneg hN D L₁ L₂ D' hd hL
  have hrho : 0 ≤ sc xrho N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hMsec : 0 ≤ sc xrho N * M := mul_nonneg hrho hM
  have hLen (l : Finset (Fin N)) : (l.card : ℝ) ≤ N := by
    have h := Finset.card_le_card (Finset.subset_univ l)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have hcap (q : ℝ) (hq : 0 ≤ q) : (L₁.card : ℝ) + L₂.card ≤ cap (N := N) P (L₁.card + L₂.card) q := by
    have hL0 : 0 ≤ logScale N := zero_le_one.trans (vc_L_ge_one hN)
    have hp0 : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
    have hmass : 0 ≤ (N : ℝ) ^ P.κ * q := by positivity
    have hsum : 0 ≤ (L₁.card : ℝ) + L₂.card + likelihoodScale N / logScale N + (N : ℝ) ^ P.κ * q :=
      add_nonneg (add_nonneg (by positivity) (div_nonneg hp0 hL0)) hmass
    have hle : (L₁.card : ℝ) + L₂.card ≤
        (L₁.card : ℝ) + L₂.card + likelihoodScale N / logScale N + (N : ℝ) ^ P.κ * q := by
      linarith [div_nonneg hp0 hL0]
    unfold cap
    exact hle.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hsum)
  have hsplit : (N : ℝ) ≤ (L₁.card : ℝ) + L₂.card ∨ 1 < D' := by
    by_contra! h
    apply hbad
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) L₂.card],
      by linarith [Nat.cast_nonneg (α := ℝ) L₁.card], h.2⟩
  rcases hsplit with hn | hd1
  · exact ⟨(hLen _).trans (hn.trans (hcap M hM)), (hLen _).trans (hn.trans (hcap _ hMsec))⟩
  · have htime {τ : VisitTest} (hτ : τ ∈ L₁ ∪ L₂) {u : ℝ} {i : Fin N}
        (hit : Hits P D τ u i) : u ∈ Icc 0 1 := by
      have hsl := (hL τ hτ).slab
      have hu : u ∈ Icc τ.start (τ.start + τ.len) := hit.1
      exact ⟨hsl.1.trans hu.1, hu.2.trans (hsl.2.trans hH)⟩
    have hnone (i : Fin N) : ¬ ∃ τ ∈ L₁, ∃ τ' ∈ L₂,
        ∃ u u', D' ≤ |u - u'| ∧ Hits P D τ u i ∧ Hits P D τ' u' i := by
      rintro ⟨τ, hτ, τ', hτ', u, u', hD, hu, hu'⟩
      obtain ⟨hu0, hu1⟩ := htime (Finset.mem_union_left _ hτ) hu
      obtain ⟨hu'0, hu'1⟩ := htime (Finset.mem_union_right _ hτ') hu'
      exact (not_le_of_gt hd1) (hD.trans (abs_le.mpr ⟨by linarith, by linarith⟩))
    simp only [live, hnone, and_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero]
    exact ⟨(by positivity : (0 : ℝ) ≤ (L₁.card : ℝ) + L₂.card).trans (hcap M hM),
      (by positivity : (0 : ℝ) ≤ (L₁.card : ℝ) + L₂.card).trans (hcap _ hMsec)⟩

end ChaosF.Proofs
