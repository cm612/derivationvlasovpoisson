module

public import ChaosF.Section7.Proofs.SignedActualTupleKernels
public import ChaosF.Section7.Proofs.SignedTupleIncidence
public import ChaosF.Section7.Proofs.SignedRootTupleTest

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs

/-- Pointwise ratio used only as a coefficient in the adaptive envelope
test. The zero case avoids any non-vanishing assumption on the envelope. -/
noncomputable def signedRetainedRatio (x y : ℝ) : ℝ := x/y

theorem signed_retained_ratio (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (0 ≤ signedRetainedRatio x y ∧ signedRetainedRatio x y ≤ 1) ∧
      signedRetainedRatio x y * y = x := by
  have hy := hx.trans hxy
  unfold signedRetainedRatio
  by_cases hz : y = 0
  · have h0 : x = 0 := le_antisymm (hxy.trans_eq hz) hx
    simp [h0,hz]
  · have hyp := lt_of_le_of_ne hy (Ne.symm hz)
    exact ⟨⟨div_nonneg hx hy,(div_le_one hyp).2 hxy⟩,div_mul_cancel₀ x hz⟩

/-- All-root incidence of the actual four types of retained edge. The
orientation flag permits any tree rerooting while keeping the real
receiver mask on its original label. -/
theorem signed_retained_tree_incidence {F : Pred} {N m : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hw : Icc L.I.b L.T' ⊆ Icc F.α F.θ) (Z : Config N) (S : Finset (Fin N))
    (hS : F.Coarse L.I.a Z A Λ S) (hΛ : 0 ≤ Λ)
    (parent : Fin m → Fin (m+1)) (hp : ∀ j, (parent j).val < j.val+1)
    (kind : Fin m → SignedEdgeKind) (swap : Fin m → Bool)
    (w : (Fin (m+1) → Fin N) → ℝ) (hW : ∀ t, 0 ≤ w t ∧ w t ≤ 1) (x : Fin N) :
    let K := fun j i l => if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) l i
        else signedRetainedEdge (F:=F) L A Z S (kind j) i l
    (∑ t ∈ Finset.univ.filter (fun t : Fin (m+1) → Fin N => x∈Finset.univ.image t),
      w t*(∏ j, K j (t (parent j)) (t j.succ))) ≤ ((m:ℝ)+1)*Λ^m := by
  let K := fun j i l => if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) l i
        else signedRetainedEdge (F:=F) L A Z S (kind j) i l
  have hK (j : Fin m) := signed_retained_edge_rows L P Bs T pad Cf cf A Λ h hw Z S hS hΛ (kind j)
  have hk₀ (j i l) : 0 ≤ K j i l := by
    change 0 ≤ if swap j then _ else _
    split_ifs
    · exact (hK j).1 l i
    · exact (hK j).1 i l
  have hr (j i) : ∑ l, K j i l ≤ Λ := by
    cases hb : swap j <;> simp only [K,hb,Bool.false_eq_true,if_false,if_true]
    · exact (hK j).2.1 i
    · exact (hK j).2.2 i
  have hc (j l) : ∑ i, K j i l ≤ Λ := by
    cases hb : swap j <;> simp only [K,hb,Bool.false_eq_true,if_false,if_true]
    · exact (hK j).2.2 l
    · exact (hK j).2.1 l
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    signed_tuple_incidence parent hp K hk₀ (fun _ => Λ) (fun _ => hΛ) hr hc w hW x

end ChaosF.S7
