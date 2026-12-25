module

public import ChaosF.Section7.Proofs.PthCompareSelect
public import ChaosF.Section6.Proofs.PairCap

@[expose] public section

namespace ChaosF.Proofs
open Set S6 S7 Classical

private theorem pth_prop_yv_neg {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (b : Bool) (i j : Fin N) (t : ℝ) :
    yv F L Z U b i j t = -yv F L Z U b j i t := by
  unfold yv
  rw [cap_mult_symm L.I.a (Z L.I.a) i j]
  split_ifs
  · simp only [ypos, Pred.dz, Prod.fst_sub, add_zero, neg_sub]
  · simp only [ypos, Pred.dz, Prod.fst_sub, dzQ]
    abel

/-- The visit weight is symmetric in the two labels. -/
theorem pth_prop_weight_symm {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (κ z : ℝ) (b : Bool) (i j : Fin N) :
    pth_W F L Z U κ b z i j = pth_W F L Z U κ b z j i := by
  let Zb := Z (L.I.from' b)
  have hs : spd F L b Zb i j = spd F L b Zb j i := by
    unfold spd Pred.rel
    simpa only [Prod.snd_sub] using
      norm_sub_rev (F.path (L.I.from' b) Zb i F.α).2 (F.path (L.I.from' b) Zb j F.α).2
  have hy (t : ℝ) : ‖yv F L Z U b i j t‖ = ‖yv F L Z U b j i t‖ :=
    (congrArg norm (pth_prop_yv_neg F L Z U b i j t)).trans (norm_neg _)
  have hn : (i ≠ j) = (j ≠ i) := propext ne_comm
  unfold pth_W Ww
  rw [show Fine F L b Zb (yv F L Z U b) κ z (Icc L.I.b L.T') i j =
      Fine F L b Zb (yv F L Z U b) κ z (Icc L.I.b L.T') j i by
    simp only [Fine, hs, hy, hn]]

private theorem pth_prop_total_ite {N : ℕ} (S : Finset (Fin N)) (R : Fin N → Fin N → Prop)
    (f : Fin N → Fin N → ℝ) :
    pth_total S R f = ∑ i ∈ S, ∑ j ∈ S, if j ≠ i ∧ R i j then f i j else 0 := by
  unfold pth_total
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.filter_ne' S i, Finset.filter_filter, Finset.sum_filter]

/-- Reversing both labels preserves a sum over a symmetric set of ordered pairs. -/
theorem pth_prop_swap {N : ℕ} (S : Finset (Fin N)) (R : Fin N → Fin N → Prop)
    (h : ∀ i j, R i j → R j i) (f : Fin N → Fin N → ℝ) :
    pth_total S R (fun i j => f j i) = pth_total S R f := by
  rw [pth_prop_total_ite, pth_prop_total_ite]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hr : (R j i) = (R i j) := propext ⟨h j i, h i j⟩
  by_cases he : i = j
  · subst j
    simp
  · simp [he, Ne.symm he, hr]

end ChaosF.Proofs
