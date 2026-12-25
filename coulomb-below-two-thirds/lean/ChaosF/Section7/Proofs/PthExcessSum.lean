module

public import ChaosF.Section7.Proofs.PthExcessBudget
public import ChaosF.Section7.Proofs.PthCompareSum

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

/-- Restrict a nonnegative pair sum after increasing its summands. -/
private theorem pth_excess_restrict {N : ℕ} (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop)
    (f g : Fin N → Fin N → ℝ) (hle : ∀ i j, f i j ≤ g i j) (hg : ∀ i j, 0 ≤ g i j) :
    pth_total S Q f ≤ ∑ i ∈ S, ∑ j ∈ S.erase i, g i j := by
  refine (pth_total_mono S Q f g (fun i _ j _ _ _ => hle i j)).trans ?_
  rw [← pth_total_all S g]
  exact pth_total_restrict S Q _ g (fun _ _ _ => trivial) (fun i _ j _ _ _ => hg i j)

/-- Sum the five marker-excess prices against the fine-visit weights. -/
theorem pth_excess_sum {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (X : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ Λ : ℝ) (S₀ S : Finset (Fin N))
    (hN : 2 ≤ N) (hl : L.Outer ∨ L.InnerL) (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h)
    (hh' : 0 < L.h') (hd : 0 < L.I.d) (hΛ : 0 ≤ Λ) (h : MarkSums F L b X y κ Λ S₀ S)
    (hv : Visits F L b X y κ Λ S) (hsub : S ⊆ S₀)
    (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) :
    let U := Uw F L b X y κ z (Icc L.I.b L.T')
    pth_total S (fun i j => scRdir N ≤ L.I.pr F.E b (X i) (X j)) (fun i j =>
      U i j * ∑ k ∈ ((S.erase i).erase j).filter
        (fun k => Marked' F L b X i k ∧ scRf N ≤ L.I.pr F.E b (X j) (X k)),
        pth_excess_priceAt F L b X S₀ i k) ≤
      10 * (Λ + Λ ^ 2) * (powScale (-2000) N * (likelihoodScale N * L.I.h)) := by
  intro U
  let Q := fun i j => scRdir N ≤ L.I.pr F.E b (X i) (X j)
  let R₀ := fun i j => ((S.erase i).erase j).filter (Marked' F L b X i)
  let R := fun i j => ((S.erase i).erase j).filter
    (fun k => Marked' F L b X i k ∧ scRf N ≤ L.I.pr F.E b (X j) (X k))
  let B := bn F L b X S₀
  let E := pth_excess_pair L X
  let V := fun i j k => ∑ l ∈ ((S₀.erase i).erase j).erase k, (B i l + B k l)
  let J := pth_excess_J L
  let C := L.h' ^ 3 / scTau N + J * pth_excess_floor L
  let A := pth_excess_factor L
  let μ := N * scTau N * scRho N * L.f'
  let f₀ := fun i j => U i j * ((R i j).card : ℝ)
  let f₁ := fun i j => U i j * ∑ k ∈ R i j, E i k
  let f₂ := fun i j => U i j * ∑ k ∈ R i j, V i j k
  let f₃ := fun i j => U i j * ∑ _k ∈ R i j, B i j
  let f₄ := fun i j => U i j * ∑ k ∈ R i j, B j k
  have hRf : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hz₀ : 0 ≤ z := (Real.rpow_nonneg (Nat.cast_nonneg N) (-F.E.β)).trans hz.1
  have hU (i j : Fin N) : 0 ≤ U i j := by unfold U Uw charge; split <;> positivity
  have hB (i j : Fin N) : 0 ≤ B i j := pth_prop_bn_nonneg F L b X S₀ ht hh hN i j
  have hE (i j : Fin N) : 0 ≤ E i j :=
    div_nonneg (by unfold charge; positivity) (mul_nonneg hRf (sq_nonneg _))
  have hV (i j k : Fin N) : 0 ≤ V i j k :=
    Finset.sum_nonneg fun l _ => add_nonneg (hB i l) (hB k l)
  have hJ : 0 ≤ J := div_nonneg hh'.le hRf
  have hA : 0 ≤ A := by unfold A pth_excess_factor; split <;> positivity
  have hC : 0 ≤ C := add_nonneg (div_nonneg (pow_nonneg hh'.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (mul_nonneg hJ (pth_excess_floor_nonneg L hh hd))
  have hR (i j) : R i j ⊆ R₀ i j := by
    intro k hk
    obtain ⟨hm, hmk, _⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hm, hmk⟩
  have hcount : pth_total S Q f₀ ≤ Λ * μ := by
    refine (pth_excess_restrict S Q f₀ (fun i j => U i j * ((R₀ i j).card : ℝ))
      (fun i j => mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card (hR i j)) (hU i j))
      (fun i j => mul_nonneg (hU i j) (Nat.cast_nonneg _))).trans (h.count z hz)
  have hedge : pth_total S Q f₁ ≤ Λ * (μ * (charge N / scRf N)) := by
    refine (pth_excess_restrict S Q f₁ (fun i j => U i j * ∑ k ∈ R₀ i j, E i k)
      (fun i j => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (hR i j) (fun k _ _ => hE i k)) (hU i j))
      (fun i j => mul_nonneg (hU i j) (Finset.sum_nonneg fun k _ => hE i k))).trans (h.edge z hz)
  have hfourth : pth_total S Q f₂ ≤ Λ * (μ * L.sq) := by
    refine (pth_excess_restrict S Q f₂ (fun i j => U i j * ∑ k ∈ R₀ i j, V i j k)
      (fun i j => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (hR i j) (fun k _ _ => hV i j k)) (hU i j))
      (fun i j => mul_nonneg (hU i j) (Finset.sum_nonneg fun k _ => hV i j k))).trans (h.fourth z hz)
  have hthird : pth_total S Q f₄ ≤ Λ * (μ * (charge N / scRf N * (L.h' / scTau N))) := by
    exact (pth_excess_restrict S Q f₄ f₄ (fun _ _ => le_rfl)
      (fun i j => mul_nonneg (hU i j) (Finset.sum_nonneg fun k _ => hB j k))).trans (h.third z hz)
  have hdegree (i : Fin N) (hi : i ∈ S) (j : Fin N) : ((R i j).card : ℝ) ≤ Λ := by
    let T := (S.erase i).filter (fun k => ∃ t ∈ Icc F.α F.θ,
      ‖(F.rel (L.I.from' b) X i k t).1‖ ≤ 20 * scRf N)
    have hRT : R i j ⊆ T := by
      intro k hk
      obtain ⟨hm, hmk, _⟩ := Finset.mem_filter.mp hk
      obtain ⟨t, ht, _, _, hdist⟩ := hmk
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hm).2, t, ht,
        hdist.trans (by linarith only [hRf])⟩
    exact (show ((R i j).card : ℝ) ≤ (T.card : ℝ) by exact_mod_cast Finset.card_le_card hRT).trans
      (hv.degree i hi)
  have hpartner : pth_total S Q f₃ ≤ Λ * (Λ * (N * scRho N * charge N)) := by
    calc
      _ ≤ pth_total S Q (fun i j => Λ * (U i j * B i j)) := by
        apply pth_total_mono
        intro i hi j _ _ _
        dsimp only [f₃]
        rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hdegree i hi j) (hB i j)) (hU i j)).trans_eq
          (by ring)
      _ ≤ _ := by
        rw [pth_total_mul]
        exact mul_le_mul_of_nonneg_left (h.partner z hz) hΛ
  have hprice (i j : Fin N) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
      U i j * (∑ k ∈ R i j, pth_excess_priceAt F L b X S₀ i k) =
        C * f₀ i j + A * f₁ i j + J * (f₂ i j + f₃ i j + f₄ i j) := by
    have he : (∑ k ∈ R i j, pth_excess_priceAt F L b X S₀ i k) =
        ∑ k ∈ R i j, (C + A * E i k + J * (V i j k + B i j + B j k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hm := (Finset.mem_filter.mp hk).1
      obtain ⟨hkj, hki, hkS⟩ := Finset.mem_erase.mp hm |>.imp_right Finset.mem_erase.mp
      have hrows : pth_excess_rowCost F L b X S₀ i k + pth_excess_rowCost F L b X S₀ k i =
          V i j k + B i j + B j k :=
        pth_excess_rows F L b X S₀ i j k (hsub hi) (hsub hj) (hsub hkS) hij hki.symm hkj.symm
      unfold pth_excess_priceAt
      rw [show pth_excess_floor L + pth_excess_rowCost F L b X S₀ i k +
          pth_excess_rowCost F L b X S₀ k i =
          pth_excess_floor L + (pth_excess_rowCost F L b X S₀ i k +
            pth_excess_rowCost F L b X S₀ k i) by abel, hrows]
      dsimp only [C, A, E, J]
      ring
    rw [he]
    dsimp only [f₀, f₁, f₂, f₃, f₄]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  calc
    _ ≤ pth_total S Q (fun i j => C * f₀ i j + A * f₁ i j + J * (f₂ i j + f₃ i j + f₄ i j)) :=
      pth_total_mono S Q _ _ (fun i hi j hj hij _ => (hprice i j hi hj hij).le)
    _ = C * pth_total S Q f₀ + A * pth_total S Q f₁ +
        J * (pth_total S Q f₂ + pth_total S Q f₃ + pth_total S Q f₄) := by
      simp only [pth_total_add, pth_total_mul]
    _ ≤ C * (Λ * μ) + A * (Λ * (μ * (charge N / scRf N))) +
        J * (Λ * (μ * L.sq) + Λ * (Λ * (N * scRho N * charge N)) +
          Λ * (μ * (charge N / scRf N * (L.h' / scTau N)))) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hcount hC)
        (mul_le_mul_of_nonneg_left hedge hA)) (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hfourth hpartner) hthird) hJ)
    _ ≤ _ := pth_excess_budget hN L hl Λ hΛ

end ChaosF.Proofs
