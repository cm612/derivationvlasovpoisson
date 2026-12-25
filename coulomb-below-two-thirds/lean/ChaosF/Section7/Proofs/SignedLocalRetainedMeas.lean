module
public import ChaosF.Section7.Proofs.SignedLocalRetainedEdges

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- All four actual directed edge weights are measurable functions of
their two endpoint marks. -/
theorem signed_local_retained_meas {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hpad : scTau N ≤ pad/2)
    (ha : L.I.a∈paddedWindow F.E.T pad) (hα : F.α∈paddedWindow F.E.T pad)
    (hWin : Icc L.I.b L.T' ⊆ paddedWindow F.E.T pad)
    (S : Finset (Fin N)) (kind : SignedEdgeKind) (i j : Fin N) :
    Measurable (Function.uncurry (signedLocalRetainedEdge (F:=F) L A S kind i j)) := by
  obtain ⟨hJ,hH⟩ := signed_local_retained_first_two_meas L P Bs T pad Cf cf A Λ h hL hpad ha hα hWin S i j
  cases kind
  · exact hJ
  · exact hH
  · change Measurable (fun z : Phase×Phase => if i∈S ∧ i≠j then
        (signedSuffixH F L z.1 z.2)^2 else (0:ℝ))
    exact Measurable.ite (MeasurableSet.const _)
      ((signed_suffixH_meas L P Bs T pad Cf cf h hpad (signed_suffix_subset hL)).pow_const 2) measurable_const
  · change Measurable (fun z : Phase×Phase => if i∈S ∧ i≠j then
        coarseBcap F N L.I.a z.1 z.2 else (0:ℝ))
    exact Measurable.ite (MeasurableSet.const _)
      (measurable_const.min (coarseBC_meas L.I.a P Bs T pad Cf cf h hpad).1) measurable_const

end ChaosF.S7
