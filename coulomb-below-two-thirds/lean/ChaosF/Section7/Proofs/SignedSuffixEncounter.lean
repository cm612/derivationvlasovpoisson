module

public import ChaosF.Section7.SignedDefs
public import ChaosF.Section6.Proofs.CoarseEncounter

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

theorem signed_suffix_subset {F : Pred} {N : ℕ} {L : Restart N} {Λ : ℝ}
    (hL : L.Ok F Λ) : Icc L.I.b L.T' ⊆ Icc F.α F.θ :=
  Icc_subset_Icc (hL.start.trans hL.order) hL.stop

/-- Every retained suffix visit yields a hit for the symmetric two-mark
kernel. This only uses the speed box for the two endpoints. -/
theorem signed_suffix_encounter {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hpad : scTau N ≤ pad/2) (hA : 0 < A * scRf N)
    (hU : 0 < logScale N ^ 2) (Zh : Config N) (S : Finset (Fin N))
    (hS : F.Coarse L.I.a Zh A Λ S) {i j : Fin N} (hi : i∈S) (hj : j∈S)
    (hvisit : SufVisit F L A Zh i j) :
    coarseEncounter F N L.I.a (A * scRf N) (logScale N ^ 2) Cf (Zh i) (Zh j) := by
  apply coarseEncounter_of_visit L.I.a (A * scRf N) (logScale N ^ 2) P Bs T pad Cf cf
    h hpad hA hU (Zh i) (Zh j) (hS.speed i hi) (hS.speed j hj)
  obtain ⟨u,hu,hux⟩ := hvisit.2.2
  have hu' := signed_suffix_subset hL hu
  exact ⟨u, ⟨hu'.1, by linarith [hu'.2,h.ok.length]⟩, hux⟩

end ChaosF.S7
