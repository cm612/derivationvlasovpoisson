module

public import ChaosF.Section7.Proofs.PthLargeBad
public import ChaosF.Section7.Proofs.PthPropSymm

/-! # The large-displacement bad pairs with either orientation -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

lemma pth_large_uw_symm {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (κ z : ℝ) (b : Bool) (J : Set ℝ) (i j : Fin N) :
    Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z J i j =
      Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z J j i := by
  let X := Z (L.I.from' b)
  have hs : spd F L b X i j = spd F L b X j i := by
    unfold spd Pred.rel
    simpa only [Prod.snd_sub] using
      norm_sub_rev (F.path (L.I.from' b) X i F.α).2 (F.path (L.I.from' b) X j F.α).2
  have hy (u : ℝ) : ‖yv F L Z U b i j u‖ = ‖yv F L Z U b j i u‖ := by
    have hneg : yv F L Z U b i j u = -yv F L Z U b j i u := by
      unfold yv
      rw [cap_mult_symm L.I.a (Z L.I.a) i j]
      split_ifs
      · simp only [ypos, Pred.dz, Prod.fst_sub, add_zero, neg_sub]
      · simp only [ypos, Pred.dz, Prod.fst_sub, dzQ]
        abel
    exact (congrArg norm hneg).trans (norm_neg _)
  have hn : (i ≠ j) = (j ≠ i) := propext ne_comm
  unfold Uw
  rw [show Fine F L b X (yv F L Z U b) κ z J i j = Fine F L b X (yv F L Z U b) κ z J j i by
    simp only [Fine, hs, hy, hn]]

private lemma pth_large_reverse {N : ℕ} (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop)
    (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f i j = f j i) :
    pth_total S (fun i j => Q j i) f = pth_total S Q f := by
  have he (R : Fin N → Fin N → Prop) :
      pth_total S R f = ∑ i ∈ S, ∑ j ∈ S, if j ≠ i ∧ R i j then f i j else 0 := by
    unfold pth_total
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.filter_ne' S i, Finset.filter_filter, Finset.sum_filter]
  rw [he, he, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij, Ne.symm hij, hf j i]

theorem pth_large_both {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (S₀ S : Finset (Fin N)) (b : Bool) (κ Λ Λ₁ c : ℝ)
    (h : StrongEdges F L b (Z (L.I.from' b)) (yv F L Z U b) κ Λ Λ₁ c S₀ S)
    (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) (hz₀ : 0 < z) :
    let X := Z (L.I.from' b)
    let Q := pth_large_bad F L b X Λ S₀ S
    pth_total S (fun i j => Q i j ∨ Q j i) (Uw F L b X (yv F L Z U b) κ z (Icc L.I.b L.T')) ≤
      6 * tiny L c := by
  intro X Q
  let f := Uw F L b X (yv F L Z U b) κ z (Icc L.I.b L.T')
  have hn (i j : Fin N) : 0 ≤ f i j := by
    dsimp only [f, Uw]
    unfold charge
    split <;> positivity
  have hb : pth_total S Q f ≤ 3 * tiny L c :=
    pth_large_bad_sum F L b X Λ S₀ S h z hz hz₀
  refine (pth_total_union S Q (fun i j => Q j i) f (fun i _ j _ _ _ => hn i j)).trans ?_
  rw [pth_large_reverse S Q f (pth_large_uw_symm F L Z U κ z b (Icc L.I.b L.T'))]
  linarith

end ChaosF.Proofs
