module

public import ChaosF.Section7.Proofs.SignedAllRootIncidence

@[expose] public section
namespace ChaosF.S7

/-- Incidence of adaptive weights on injective tuples is controlled by
the tree edge row and column bounds. Dropping the injectivity constraint
is used only for this deterministic upper bound. -/
theorem signed_tuple_incidence {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (parent : Fin m → Fin (m+1)) (hparent : ∀ i, (parent i).val < i.val+1)
    (f : Fin m → ι → ι → ℝ) (hf : ∀ i x y, 0 ≤ f i x y)
    (B : Fin m → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hrow : ∀ i x, ∑ y, f i x y ≤ B i) (hcol : ∀ i y, ∑ x, f i x y ≤ B i)
    (w : (Fin (m+1) → ι) → ℝ) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1) (x : ι) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin (m+1) → ι => x ∈ Finset.univ.image t),
       w t * (∏ i, f i (t (parent i)) (t i.succ))) ≤ ((m:ℝ)+1)*∏ i, B i := by
  classical
  let K := fun t : Fin (m+1) → ι => ∏ i, f i (t (parent i)) (t i.succ)
  have hK (t) : 0 ≤ K t := Finset.prod_nonneg fun i _ => hf _ _ _
  refine (Finset.sum_le_sum (fun t _ => mul_le_of_le_one_left (hK t) (hw t).2)).trans ?_
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ t : Fin (m+1) → ι, ∑ k : Fin (m+1), if t k=x then K t else 0 := by
      apply Finset.sum_le_sum
      intro t _
      by_cases hx : x∈Finset.univ.image t
      · obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hx
        rw [if_pos hx]
        calc
          _ = (if t k=x then K t else 0) := (if_pos hk).symm
          _ ≤ _ := Finset.single_le_sum (f := fun l => if t l=x then K t else 0)
            (fun l _ => by split_ifs <;> simp [hK]) (Finset.mem_univ k)
      · rw [if_neg hx]
        exact Finset.sum_nonneg fun k _ => by split_ifs <;> simp [hK]
    _ = ∑ k : Fin (m+1), ∑ t : Fin (m+1) → ι, if t k=x then K t else 0 := Finset.sum_comm
    _ ≤ ∑ _k : Fin (m+1), ∏ i, B i :=
      Finset.sum_le_sum fun k _ => signed_all_root_incidence parent hparent f hf B hB hrow hcol k x
    _ = _ := by simp [nsmul_eq_mul]

end ChaosF.S7
