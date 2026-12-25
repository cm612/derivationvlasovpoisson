module
public import ChaosF.Section7.Proofs.SignedActualTupleKernels
public import ChaosF.Section7.Proofs.SignedSpatialHitMeas

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open Classical

/-- Retained placement weights as functions of the two endpoint marks.
The visit test is literal, with the fast gate, and agrees for any
configuration, without a coarse-event assumption. -/
noncomputable def signedLocalRetainedEdge {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (S : Finset (Fin N)) (kind : SignedEdgeKind) (i j : Fin N) (x y : Phase) : ℝ :=
  match kind with
  | .visit =>
    if i∈S ∧ j∈S ∧ i≠j ∧
        scBf N/2 ≤ ‖(F.E.φ F.α L.I.a x).2-(F.E.φ F.α L.I.a y).2‖ ∧
        (∃ t∈Icc L.I.b L.T', ‖(F.E.φ t L.I.a x).1-(F.E.φ t L.I.a y).1‖ ≤ A*scRf N)
    then 1 else 0
  | .suffix => if i∈S ∧ i≠j then signedSuffixH F L x y else 0
  | .diagonal => if i∈S ∧ i≠j then signedSuffixH F L x y^2 else 0
  | .full => if i∈S ∧ i≠j then coarseBcap F N L.I.a x y else 0

theorem signed_local_retained_edge_eq {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (kind : SignedEdgeKind) (i j : Fin N) :
    signedLocalRetainedEdge (F:=F) L A S kind i j (Z i) (Z j) =
      signedRetainedEdge (F:=F) L A Z S kind i j := by
  cases kind
  · simp only [signedLocalRetainedEdge,signedRetainedEdge,signedVisitRow,SufVisit,
      Pred.Cand,Pred.rel,Pred.path,Prod.fst_sub,Prod.snd_sub]
    congr 1
  · rfl
  · rfl
  · rfl

theorem signed_local_retained_edge_nonneg {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (S : Finset (Fin N)) (kind : SignedEdgeKind) (i j : Fin N) (x y : Phase) :
    0 ≤ signedLocalRetainedEdge (F:=F) L A S kind i j x y := by
  cases kind <;> dsimp only [signedLocalRetainedEdge] <;> split_ifs
  all_goals try norm_num
  · exact signed_suffixH_nonneg _ _ _ _
  · exact sq_nonneg _
  · exact le_min zero_le_one (coarseB_nonneg _ _ _ _ _)

theorem signed_local_retained_first_two_meas {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hpad : scTau N≤pad/2)
    (ha : L.I.a∈paddedWindow F.E.T pad) (hα : F.α∈paddedWindow F.E.T pad)
    (hWin : Icc L.I.b L.T' ⊆ paddedWindow F.E.T pad)
    (S : Finset (Fin N)) (i j : Fin N) :
    Measurable (Function.uncurry (signedLocalRetainedEdge (F:=F) L A S .visit i j)) ∧
      Measurable (Function.uncurry (signedLocalRetainedEdge (F:=F) L A S .suffix i j)) := by
  constructor
  · have hhit := (signed_spatial_hit_closed h.env.flow ha hL.suffix hWin (r:=A*scRf N)).measurableSet
    have hf := (coarse_reference_transport h.env.data h.env.flow ha hα).1.measurable.snd
    have hv := measurableSet_le (measurable_const (a := scBf N/2))
      ((hf.comp measurable_fst).sub (hf.comp measurable_snd)).norm
    change Measurable (fun z : Phase × Phase => if i∈S ∧ j∈S ∧ i≠j ∧
        scBf N/2 ≤ ‖(F.E.φ F.α L.I.a z.1).2-(F.E.φ F.α L.I.a z.2).2‖ ∧
        (∃ t∈Icc L.I.b L.T', ‖(F.E.φ t L.I.a z.1).1-(F.E.φ t L.I.a z.2).1‖ ≤ A*scRf N)
      then (1:ℝ) else 0)
    exact Measurable.ite ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter (hv.inter hhit)))) measurable_const measurable_const
  · change Measurable (fun z : Phase × Phase => if i∈S ∧ i≠j then
        signedSuffixH F L z.1 z.2 else (0:ℝ))
    exact Measurable.ite (MeasurableSet.const _)
        (signed_suffixH_meas L P Bs T pad Cf cf h hpad (signed_suffix_subset hL)) measurable_const

end ChaosF.S7
