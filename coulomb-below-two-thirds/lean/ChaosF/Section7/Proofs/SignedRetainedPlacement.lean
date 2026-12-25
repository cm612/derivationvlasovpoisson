module

public import ChaosF.Section7.Proofs.SignedRetainedIncidence
public import ChaosF.Section7.Proofs.SignedAdaptiveTube

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs

/-- Transfer the actual receiver-weighted products to the positive
tree envelopes, controlling incidence with the actual graph and not
with its enlarged testing envelope. -/
theorem signed_retained_placement {F : Pred} {N m : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hpad : scTau N ≤ pad/2) (hA : 0 ≤ A)
    (Z : Config N) (S : Finset (Fin N)) (hS : F.Coarse L.I.a Z A Λ S) (hΛ : 0 ≤ Λ)
    (parent : Fin m → Fin (m+1)) (hp : ∀ j, (parent j).val < j.val+1)
    (kind : Fin m → SignedEdgeKind) (swap : Fin m → Bool)
    (c : (Fin (m+1) → Fin N) → ℝ) (hc : ∀ t, 0 ≤ c t ∧ c t ≤ 1) :
    let E := fun j => signedEdgeKernel F L A Cf (kind j)
    let K := fun j i l => if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) l i
        else signedRetainedEdge (F:=F) L A Z S (kind j) i l
    ∃ w : (Fin (m+1) → Fin N) → ℝ,
      (∀ t, 0 ≤ w t ∧ w t ≤ 1) ∧
      (∀ t, w t*coarseTupleValue (signedTreeTest parent E univ) t Z =
        if Function.Injective t then c t*(∏ j, K j (t (parent j)) (t j.succ)) else 0) ∧
      ∀ x, (∑ t ∈ Finset.univ.filter (fun t : Fin (m+1) → Fin N => x∈Finset.univ.image t),
        w t*coarseTupleValue (signedTreeTest parent E univ) t Z) ≤ ((m:ℝ)+1)*Λ^m := by
  classical
  let E := fun j => signedEdgeKernel F L A Cf (kind j)
  let K := fun j i l => if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) l i
        else signedRetainedEdge (F:=F) L A Z S (kind j) i l
  let V := fun t : Fin (m+1) → Fin N => ∏ j, E j (Z (t (parent j))) (Z (t j.succ))
  let U := fun t : Fin (m+1) → Fin N => ∏ j, K j (t (parent j)) (t j.succ)
  have hw := signed_suffix_subset hL
  have hn (j i l) : 0 ≤ K j i l := by
    have hrow := (signed_retained_edge_rows L P Bs T pad Cf cf A Λ h hw Z S hS hΛ (kind j)).1
    unfold K
    split_ifs <;> apply hrow
  have hk (j i l) : K j i l ≤ E j (Z i) (Z l) := by
    unfold K E
    split_ifs
    · exact (signed_retained_edge_le_kernel L P Bs T pad Cf cf A Λ h hL hpad hA Z S hS
        (kind j) l i).trans_eq (signed_edge_kernel_symm F L A Cf (kind j) _ _)
    · exact signed_retained_edge_le_kernel L P Bs T pad Cf cf A Λ h hL hpad hA Z S hS (kind j) i l
  have hU (t) : 0 ≤ U t := Finset.prod_nonneg fun j _ => hn j _ _
  have hUV (t) : U t ≤ V t := Finset.prod_le_prod₀ (fun j _ => hn j _ _) (fun j _ => hk j _ _)
  let w := fun t => c t*signedRetainedRatio (U t) (V t)
  have hr (t) := signed_retained_ratio (U t) (V t) (hU t) (hUV t)
  have hf (t) : w t*coarseTupleValue (signedTreeTest parent E univ) t Z =
      if Function.Injective t then c t*U t else 0 := by
    by_cases ht : Function.Injective t
    · simp only [coarseTupleValue,ht,ite_true,signedTreeTest,mem_univ]
      change (c t*signedRetainedRatio (U t) (V t))*V t = c t*U t
      rw [mul_assoc,(hr t).2]
    · simp [coarseTupleValue,ht]
  refine ⟨w,fun t => ⟨mul_nonneg (hc t).1 (hr t).1.1,
      (mul_le_of_le_one_right (hc t).1 (hr t).1.2).trans (hc t).2⟩,hf,?_⟩
  intro x
  change (∑ t ∈ Finset.univ.filter (fun t : Fin (m+1) → Fin N => x∈Finset.univ.image t),
    w t*coarseTupleValue (signedTreeTest parent E univ) t Z) ≤ _
  simp_rw [hf]
  refine (Finset.sum_le_sum (fun t _ => show (if Function.Injective t then c t*U t else 0) ≤ c t*U t
    from by split_ifs; exacts [le_rfl,mul_nonneg (hc t).1 (hU t)])).trans ?_
  exact signed_retained_tree_incidence L P Bs T pad Cf cf A Λ h hw Z S hS hΛ parent hp kind swap c hc x

end ChaosF.S7
