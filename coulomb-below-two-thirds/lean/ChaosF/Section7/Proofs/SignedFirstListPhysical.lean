module
public import ChaosF.Section7.Proofs.SignedFirstOuterGood
public import ChaosF.Section7.Proofs.SignedOuterGeometry

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 RepulsiveChaos ChaosF.Proofs Classical

/-- The complete first weighted list at the frozen outer scales. Its
event works for every surviving list passing the coarse tests. -/
theorem signed_first_list_physical (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf a A CΛ : ℝ)
    (hpad : 0 < pad) (hCf : 0 < Cf) (hcf : 0 < cf) (ha : 0 < a) (hA : 0 < A)
    (hCΛ : 0 ≤ CΛ) (mΛ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (hχ : RepulsiveChaos.RadialCutoff χ) (h : F.Setup L.I.a P Bs T pad Cf cf N) (hN₀ : N₀ ≤ N)
      (hOuter : L.Outer) (Λ : ℝ) (hΛ : 1 ≤ Λ) (hΛU : Λ ≤ CΛ*logScale N^mΛ) (hL : L.Ok F Λ),
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => F.hatLaw N L.I.a) G ∧
        ∀ Z∈G, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
          (charge N/scRf N^2)*(∑ e∈signedSuffixEdges (F:=F) L A Z S, edgeDprime (F:=F) L χ Z e) ≤
            C*logScale N^10*((N:ℝ)*scTau N^4*L.sq) := by
  obtain ⟨C,u₀,hC,hu,N₁,hGood⟩ := signed_first_outer_good P hP Bs T pad Cf cf a A CΛ
    hCf hcf ha hA hCΛ mΛ
  obtain ⟨N₂,hGeom⟩ := signed_outer_geometry pad Cf u₀ hpad hCf.le hu
  refine ⟨C,hC,max N₁ N₂,?_⟩
  intro F N L χ hχ h hN₀ hOuter Λ hΛ hΛU hL
  obtain ⟨hN,hCfN,hε,hεr,hτ,hsmall,hvel,hhsmall,hh₀,hh₁,hhp⟩ :=
    hGeom ((le_max_right _ _).trans hN₀) L hOuter F h.env.beta
  exact hGood L χ hχ h ((le_max_left _ _).trans hN₀) hN hCfN hOuter hε hεr Λ hΛ hΛU hL
    hτ hsmall hvel hhsmall hh₀ hh₁ hhp

end ChaosF.S7
