module
public import ChaosF.Section7.Proofs.SignedExteriorOuterGood
public import ChaosF.Section7.Proofs.SignedOuterGeometry

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 RepulsiveChaos ChaosF.Proofs Classical

/-- The complete second restoration price at the frozen outer scales,
with all off-matching terms restricted to disjoint pairs. -/
theorem signed_exterior_list_physical (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf a A CΛ : ℝ)
    (hpad : 0 < pad) (hCf : 0 < Cf) (hcf : 0 < cf) (ha : 0 < a) (hA : 0 < A)
    (hCΛ : 0 ≤ CΛ) (mΛ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (hχ : RepulsiveChaos.RadialCutoff χ) (h : F.Setup L.I.a P Bs T pad Cf cf N) (hN₀ : N₀ ≤ N)
      (hOuter : L.Outer) (Λ : ℝ) (hΛ : 1 ≤ Λ) (hΛU : Λ ≤ CΛ*logScale N^mΛ) (hL : L.Ok F Λ) (hEnd : L.T'=F.θ),
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => F.hatLaw N L.I.a) G ∧
        ∀ Z∈G, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
          let E := signedSuffixEdges (F:=F) L A Z S
          (charge N/scRf N^2)*(∑ e∈E, ∑ d∈E.erase e, signedDisjointWeight (fun e d => (edgeDprime (F:=F) L χ Z e-edgeCprime (F:=F) L χ Z e d)*edgeBprime (F:=F) L.I.a Z e d) e d) ≤
            C*logScale N^15*((N:ℝ)*scTau N^6*L.sq*ff N) := by
  obtain ⟨C,u₀,hC,hu,N₁,hGood⟩ := signed_exterior_outer_good P hP Bs T pad Cf cf a A CΛ
    hCf hcf ha hA hCΛ mΛ
  obtain ⟨N₂,hGeom⟩ := signed_outer_geometry pad Cf u₀ hpad hCf.le hu
  refine ⟨C,hC,max N₁ N₂,?_⟩
  intro F N L χ hχ h hN₀ hOuter Λ hΛ hΛU hL hEnd
  obtain ⟨hN,hCfN,hε,hεr,hτ,hsmall,hvel,hhsmall,hh₀,hh₁,hhp⟩ :=
    hGeom ((le_max_right _ _).trans hN₀) L hOuter F h.env.beta
  exact hGood L χ hχ h ((le_max_left _ _).trans hN₀) hN hCfN hOuter hε hεr Λ hΛ hΛU hL
    hτ hsmall hvel hhsmall hh₀ hh₁ hhp hEnd

end ChaosF.S7
