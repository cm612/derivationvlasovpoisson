module

public import ChaosF.Setting.Basic

/-! # Restriction of the dynamics to a fixed subsystem -/

@[expose] public section

namespace ChaosF.Proofs

open Set

/-- The full row consists of the reindexed internal row and the complement row. -/
lemma out_affine_sub_sum {n : ℕ} (A : Finset (Fin n)) (e : Fin A.card ≃ ↥A)
    (g : Fin n → Pos) (i : Fin A.card) :
    (∑ j ∈ Finset.univ.erase (e i).val, g j) =
      (∑ j ∈ Finset.univ.erase i, g (e j).val) + ∑ j ∈ Aᶜ, g j := by
  classical
  have he : (∑ j : Fin A.card, g (e j).val) = ∑ j ∈ A, g j := by
    calc
      _ = ∑ j : ↥A, g j.val := e.sum_comp (fun j : ↥A => g j.val)
      _ = _ := Finset.sum_attach A g
  apply add_right_cancel (b := g (e i).val)
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ (e i).val), add_right_comm,
    Finset.sum_erase_add _ _ (Finset.mem_univ i), he, Finset.sum_add_sum_compl]

/-- On a restricted time interval the removed labels contribute exactly an
additional continuous exterior acceleration. -/
theorem out_affine_sub {n : ℕ} (q : ℝ) (K : Pos → Pos) (hK : Continuous K)
    {a b : ℝ} (X V F : ℝ → Fin n → Pos)
    (hd : ∀ i, ∀ u ∈ Icc a b,
      HasDerivWithinAt (fun u => X u i) (V u i) (Icc a b) u ∧
      HasDerivWithinAt (fun u => V u i)
        (q • ∑ j ∈ Finset.univ.erase i, K (X u i - X u j) + F u i) (Icc a b) u)
    (hF : ∀ i, ContinuousOn (fun u => F u i) (Icc a b))
    (A : Finset (Fin n)) (e : Fin A.card ≃ ↥A) {l r : ℝ} (hsub : Icc l r ⊆ Icc a b) :
    let x := fun t i => X t (e i).val
    let v := fun t i => V t (e i).val
    let f := fun t i => F t (e i).val + q • ∑ j ∈ Aᶜ, K (X t (e i).val - X t j)
    (∀ i, ∀ u ∈ Icc l r,
      HasDerivWithinAt (fun u => x u i) (v u i) (Icc l r) u ∧
      HasDerivWithinAt (fun u => v u i)
        (q • ∑ j ∈ Finset.univ.erase i, K (x u i - x u j) + f u i) (Icc l r) u) ∧
      (∀ i, ContinuousOn (fun u => f u i) (Icc l r)) := by
  dsimp only
  constructor
  · intro i u hu
    obtain ⟨hX, hV⟩ := hd (e i).val u (hsub hu)
    refine ⟨hX.mono hsub, ?_⟩
    have he := out_affine_sub_sum A e (fun j => K (X u (e i).val - X u j)) i
    rw [he, smul_add] at hV
    convert hV.mono hsub using 1
    abel
  · intro i
    have hX (j : Fin n) : ContinuousOn (fun u => X u j) (Icc l r) :=
      fun u hu => ((hd j u (hsub hu)).1.mono hsub).continuousWithinAt
    have hC : ContinuousOn (fun u => ∑ j ∈ Aᶜ, K (X u (e i).val - X u j)) (Icc l r) :=
      continuousOn_finsetSum _ fun j _ => hK.comp_continuousOn ((hX _).sub (hX j))
    exact ((hF (e i).val).mono hsub).add (hC.const_smul q)

end ChaosF.Proofs
