module
public import ChaosF.Section7.Proofs.SignedRepeatedTupleEvent
public import ChaosF.Section7.Proofs.SignedRetainedVisitTest

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

/-- The literal visit indicator preserves its time interval in mixed
moments. Only the non-visit edges use their ordinary two-mark kernels. -/
noncomputable def signedMixedEdge (F : Pred) {N : ℕ} (L : Restart N)
    (A Cf : ℝ) (e : SignedEdgeKind) (z w : Phase) : ℝ :=
  match e with
  | .visit => signedSuffixVisitKernel F L A z w
  | .suffix => signedEdgeKernel F L A Cf .suffix z w
  | .diagonal => signedEdgeKernel F L A Cf .diagonal z w
  | .full => signedEdgeKernel F L A Cf .full z w

theorem signed_mixed_edge_meas {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hpad : scTau N ≤ pad/2)
    (ha : L.I.a∈paddedWindow F.E.T pad) (hW : Icc L.I.b L.T' ⊆ paddedWindow F.E.T pad)
    (k : SignedEdgeKind) : Measurable (Function.uncurry (signedMixedEdge F L A Cf k)) := by
  cases k
  · exact signed_suffix_visit_kernel_meas L A pad h.env.flow ha hL.suffix hW
  · exact signed_edge_kernel_meas L P Bs T pad Cf cf A h hpad (signed_suffix_subset hL) .suffix
  · exact signed_edge_kernel_meas L P Bs T pad Cf cf A h hpad (signed_suffix_subset hL) .diagonal
  · exact signed_edge_kernel_meas L P Bs T pad Cf cf A h hpad (signed_suffix_subset hL) .full

theorem signed_mixed_edge_cap {F : Pred} {N : ℕ} (L : Restart N) (A Cf : ℝ)
    (k : SignedEdgeKind) (z w : Phase) :
    0 ≤ signedMixedEdge F L A Cf k z w ∧ signedMixedEdge F L A Cf k z w ≤ 1 := by
  cases k
  · change 0 ≤ signedSuffixVisitKernel F L A z w ∧ signedSuffixVisitKernel F L A z w ≤ 1
    unfold signedSuffixVisitKernel
    split_ifs <;> norm_num
  · exact signed_edge_kernel_cap F L A Cf .suffix z w
  · exact signed_edge_kernel_cap F L A Cf .diagonal z w
  · exact signed_edge_kernel_cap F L A Cf .full z w

theorem signed_mixed_edge_symm {F : Pred} {N : ℕ} (L : Restart N) (A Cf : ℝ)
    (k : SignedEdgeKind) (z w : Phase) :
    signedMixedEdge F L A Cf k z w = signedMixedEdge F L A Cf k w z := by
  cases k
  · change signedSuffixVisitKernel F L A z w=signedSuffixVisitKernel F L A w z
    have hHit : (∃ t∈Icc L.I.b L.T', ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a w).1‖ ≤ A*scRf N) ↔
        (∃ t∈Icc L.I.b L.T', ‖(F.E.φ t L.I.a w).1-(F.E.φ t L.I.a z).1‖ ≤ A*scRf N) := by
      constructor
      · rintro ⟨t,ht,hx⟩; exact ⟨t,ht,by rwa [norm_sub_rev]⟩
      · rintro ⟨t,ht,hx⟩; exact ⟨t,ht,by rwa [norm_sub_rev]⟩
    unfold signedSuffixVisitKernel
    have hBoth : (‖z.2‖ ≤ logScale N^2 ∧ ‖w.2‖ ≤ logScale N^2 ∧
        ∃ t∈Icc L.I.b L.T', ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a w).1‖ ≤ A*scRf N) ↔
      (‖w.2‖ ≤ logScale N^2 ∧ ‖z.2‖ ≤ logScale N^2 ∧
        ∃ t∈Icc L.I.b L.T', ‖(F.E.φ t L.I.a w).1-(F.E.φ t L.I.a z).1‖ ≤ A*scRf N) :=
      ⟨fun ⟨hz,hw,ht⟩ => ⟨hw,hz,hHit.mp ht⟩, fun ⟨hw,hz,ht⟩ => ⟨hz,hw,hHit.mpr ht⟩⟩
    by_cases hp : ‖z.2‖ ≤ logScale N^2 ∧ ‖w.2‖ ≤ logScale N^2 ∧
        ∃ t∈Icc L.I.b L.T', ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a w).1‖ ≤ A*scRf N
    · rw [if_pos hp, if_pos (hBoth.mp hp)]
    · rw [if_neg hp, if_neg (fun hp' => hp (hBoth.mpr hp'))]
  · exact signed_edge_kernel_symm F L A Cf .suffix z w
  · exact signed_edge_kernel_symm F L A Cf .diagonal z w
  · exact signed_edge_kernel_symm F L A Cf .full z w

set_option maxHeartbeats 5000000 in
/-- Common repeated-source concentration step for each retained tree.
The only probabilistic input is its actual mixed moment. -/
theorem signed_mixed_retained_tree_event {F : Pred} {N m : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hpad : scTau N ≤ pad/2) (hA : 0 ≤ A) (hΛ : 0 ≤ Λ)
    (ha : L.I.a∈paddedWindow F.E.T pad) (hW : Icc L.I.b L.T' ⊆ paddedWindow F.E.T pad)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (n : ℕ) (hn : 1 ≤ n)
    (parent : Fin m → Fin (m+1)) (hp : ∀ j, (parent j).val < j.val+1)
    (kind : Fin m → SignedEdgeKind) (swap : Fin m → Bool)
    (g : (Fin (m+1) → Phase) → ℝ) (hg : Measurable g)
    (G M : ℝ) (hG : 0 ≤ G) (hM : 0 ≤ M) (hcap : ∀ z, 0 ≤ g z ∧ g z ≤ G)
    (hmean : (∫ z, (∏ j : Fin m, signedMixedEdge F L A Cf (kind j) (z (parent j)) (z j.succ))*g z
      ∂(Measure.pi fun _ : Fin (m+1) => μ)) ≤ M) :
    let ν := Measure.pi fun _ : Fin N => μ
    ∃ Q : Set (Config N), MeasurableSet Q ∧ ν Qᶜ ≤ ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈Q, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
      ∀ w : (Fin (m+1) → Fin N) → ℝ, (∀ t, 0 ≤ w t ∧ w t ≤ 1) →
      let K := fun j i l => if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) l i
        else signedRetainedEdge (F:=F) L A Z S (kind j) i l
      (∑ t : Fin (m+1) → Fin N, if Function.Injective t then
        w t*(∏ j : Fin m, K j (t (parent j)) (t j.succ))*g (Z ∘ t) else 0) ≤
        2*Real.exp 1*((N:ℝ)^(m+1)*M)+2*(n:ℝ)*((m:ℝ)+1)*(((m:ℝ)+1)*Λ^m*G) := by
  classical
  let f := fun k => signedMixedEdge F L A Cf k
  let q := fun z : Fin (m+1) → Phase => ∏ j : Fin m, f (kind j) (z (parent j)) (z j.succ)
  have hwin := signed_suffix_subset hL
  have hfm := signed_mixed_edge_meas L P Bs T pad Cf cf A Λ h hL hpad ha hW
  have hfc := signed_mixed_edge_cap (F:=F) L A Cf
  have hfSymm := signed_mixed_edge_symm (F:=F) L A Cf
  have hq : Measurable q := by
    apply Finset.measurable_prod
    intro j _
    change Measurable (Function.uncurry (signedMixedEdge F L A Cf (kind j)) ∘
      fun z : Fin (m+1) → Phase => (z (parent j),z j.succ))
    exact (hfm (kind j)).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hqCap (z) : 0 ≤ q z ∧ q z ≤ 1 := by
    refine ⟨Finset.prod_nonneg (fun _ _ => (hfc _ _ _).1),?_⟩
    exact (Finset.prod_le_prod₀ (fun _ _ => (hfc _ _ _).1) (fun _ _ => (hfc _ _ _).2)).trans_eq
      (by simp : (∏ _ : Fin m, (1:ℝ))=1)
  have hDom (Z : Config N) (S : Finset (Fin N)) (hS : F.Coarse L.I.a Z A Λ S)
      (k : SignedEdgeKind) (i j : Fin N) : signedRetainedEdge (F:=F) L A Z S k i j ≤ f k (Z i) (Z j) := by
    cases k
    · exact signed_visit_row_le_actual L A Λ Z S hS i j
    · exact signed_retained_edge_le_kernel L P Bs T pad Cf cf A Λ h hL hpad hA Z S hS .suffix i j
    · exact signed_retained_edge_le_kernel L P Bs T pad Cf cf A Λ h hL hpad hA Z S hS .diagonal i j
    · exact signed_retained_edge_le_kernel L P Bs T pad Cf cf A Λ h hL hpad hA Z S hS .full i j
  have hFactor (Z : Config N) (S : Finset (Fin N)) (hS : F.Coarse L.I.a Z A Λ S)
      (t : Fin (m+1) → Fin N) :
      (∏ j : Fin m, if swap j then
        signedRetainedEdge (F:=F) L A Z S (kind j) (t j.succ) (t (parent j)) else
        signedRetainedEdge (F:=F) L A Z S (kind j) (t (parent j)) (t j.succ)) ≤ q (Z ∘ t) := by
    unfold q
    apply Finset.prod_le_prod₀
    · intro j _
      have hrow := (signed_retained_edge_rows L P Bs T pad Cf cf A Λ h hwin Z S hS hΛ (kind j)).1
      split_ifs <;> exact hrow _ _
    · intro j _
      split_ifs
      · exact (hDom Z S hS _ _ _).trans_eq (hfSymm _ _ _)
      · exact hDom Z S hS _ _ _
  exact signed_repeated_tuple_event L P Bs T pad Cf cf A Λ h hL hpad hA hΛ
    μ n hn parent hp kind swap g q hg hq G M hG hM hcap hqCap hFactor hmean

end ChaosF.S7
