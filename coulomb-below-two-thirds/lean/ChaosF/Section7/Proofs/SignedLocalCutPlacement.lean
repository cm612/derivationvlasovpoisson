module
public import ChaosF.Section7.Proofs.SignedLocalRetainedEdges

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open Classical

/-- The cut and retained labels are prescribed before conditioning.
The cut acts on the receiver only, regardless of the edge orientation. -/
noncomputable def signedLocalCutPlacement {F : Pred} {N m : ℕ} (L : Restart N) (A : ℝ)
    (S : Finset (Fin N)) (Q : Set Phase)
    (parent : Fin m → Fin (m+1)) (kind : Fin m → SignedEdgeKind) (swap : Fin m → Bool)
    (c : (Fin (m+1) → Fin N) → ℝ) (t : Fin (m+1) → Fin N) (z : Fin (m+1) → Phase) : ℝ :=
  if z 0∈Q then 0 else c t * ∏ j,
    if swap j then signedLocalRetainedEdge (F:=F) L A S (kind j) (t j.succ) (t (parent j)) (z j.succ) (z (parent j))
    else signedLocalRetainedEdge (F:=F) L A S (kind j) (t (parent j)) (t j.succ) (z (parent j)) (z j.succ)

theorem signed_local_cut_placement_nonneg {F : Pred} {N m : ℕ} (L : Restart N) (A : ℝ)
    (S : Finset (Fin N)) (Q : Set Phase)
    (parent : Fin m → Fin (m+1)) (kind : Fin m → SignedEdgeKind) (swap : Fin m → Bool)
    (c : (Fin (m+1) → Fin N) → ℝ) (hc : ∀ t, 0 ≤ c t)
    (t : Fin (m+1) → Fin N) (z : Fin (m+1) → Phase) :
    0 ≤ signedLocalCutPlacement (F:=F) L A S Q parent kind swap c t z := by
  unfold signedLocalCutPlacement
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (hc t) (Finset.prod_nonneg fun j _ => ?_)
    split_ifs <;> apply signed_local_retained_edge_nonneg

theorem signed_local_cut_placement_meas {F : Pred} {N m : ℕ} (L : Restart N) (A : ℝ)
    (S : Finset (Fin N)) (Q : Set Phase) (hQ : MeasurableSet Q)
    (parent : Fin m → Fin (m+1)) (kind : Fin m → SignedEdgeKind) (swap : Fin m → Bool)
    (c : (Fin (m+1) → Fin N) → ℝ)
    (hK : ∀ j i k, Measurable (Function.uncurry (signedLocalRetainedEdge (F:=F) L A S (kind j) i k)))
    (t : Fin (m+1) → Fin N) :
    Measurable (signedLocalCutPlacement (F:=F) L A S Q parent kind swap c t) := by
  apply Measurable.ite (measurable_pi_apply (0:Fin (m+1)) hQ) measurable_const
  apply measurable_const.mul
  apply Finset.measurable_prod
  intro j _
  by_cases hs : swap j = true
  · simp only [hs,if_true]
    change Measurable (Function.uncurry (signedLocalRetainedEdge (F:=F) L A S (kind j)
      (t j.succ) (t (parent j))) ∘ fun z : Fin (m+1) → Phase => (z j.succ,z (parent j)))
    exact (hK j (t j.succ) (t (parent j))).comp ((measurable_pi_apply j.succ).prodMk (measurable_pi_apply (parent j)))
  · simp only [hs,if_false]
    change Measurable (Function.uncurry (signedLocalRetainedEdge (F:=F) L A S (kind j)
      (t (parent j)) (t j.succ)) ∘ fun z : Fin (m+1) → Phase => (z (parent j), z j.succ))
    exact (hK j (t (parent j)) (t j.succ)).comp ((measurable_pi_apply (parent j)).prodMk (measurable_pi_apply j.succ))

theorem signed_local_cut_placement_eq {F : Pred} {N m : ℕ} (L : Restart N) (A : ℝ)
    (S : Finset (Fin N)) (Q : Set Phase)
    (parent : Fin m → Fin (m+1)) (kind : Fin m → SignedEdgeKind) (swap : Fin m → Bool)
    (c : (Fin (m+1) → Fin N) → ℝ) (t : Fin (m+1) → Fin N) (Z : Config N) :
    signedLocalCutPlacement (F:=F) L A S Q parent kind swap c t (Z ∘ t) =
      if Z (t 0)∈Q then 0 else c t * ∏ j,
        if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) (t j.succ) (t (parent j))
        else signedRetainedEdge (F:=F) L A Z S (kind j) (t (parent j)) (t j.succ) := by
  simp only [signedLocalCutPlacement,Function.comp_apply,signed_local_retained_edge_eq]

end ChaosF.S7
