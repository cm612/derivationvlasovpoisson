module
public import ChaosF.Section7.Proofs.SignedCrossPhysicalNear
public import ChaosF.Section7.Proofs.SignedCrossRoots
public import ChaosF.Section7.Proofs.SignedOuterTreeMassGood

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs Classical
open scoped ENNReal

theorem signed_cross_mass_good (T pad Cf cf A K a CΛ : ℝ)
    (hCf : 0 ≤ Cf) (hA : 0 ≤ A) (hK : 0 ≤ K) (ha : 0 < a) (hCΛ : 0 ≤ CΛ) (mΛ : ℕ) :
    ∃ Cm : ℝ, 0 < Cm ∧ ∃ N₀ : ℕ,
    ∀ {F : Pred} {N : ℕ} (L : Restart N)
      (P : Prof) (Bs : ℕ → ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N) (hN : N₀ ≤ N)
      (hOuter : L.Outer) (Λ : ℝ) (hΛ : 0 ≤ Λ) (hΛU : Λ ≤ CΛ*logScale N^mΛ)
      (hL : L.Ok F Λ) (hpad : scTau N ≤ pad/2)
      (hs : Cf*scTau N^2 ≤ 1/8) (hv : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
      (μ : Measure Phase) [IsProbabilityMeasure μ]
      (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a),
      let Bp := charge N/scRf N^2
      let W := (N:ℝ)*scTau N^3*ff N
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
        ∀ Z∈G, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
          ∀ rev : Bool,
            let I := Finset.univ.filter (fun t : Fin 4 → Fin N => Function.Injective t)
            Bp*(∑ t∈I, signedCrossWeight (F:=F) L A Z S rev t) ≤ Cm*logScale N^6*W := by
  classical
  obtain ⟨Cm,hCm,hMass⟩ := signed_cross_physical_mass A K Cf cf hA hK hCf
  obtain ⟨N₀,hG⟩ := signed_outer_tree_mass_good T pad Cf cf A K (a+1) CΛ Cm
    hA hK (by linarith) hCΛ hCm.le 3 mΛ 6
  refine ⟨Cm+32,by linarith,N₀,?_⟩
  intro F N L P Bs h hN hOuter Λ hΛ hΛU hL hpad hs hv μ hprob hμ
  dsimp only
  let W := (N:ℝ)*scTau N^3*ff N
  have hMin := signed_min_mass_le_cross N h.two
  obtain ⟨G₀,hG₀,h0⟩ := hG L P Bs h hN hOuter Λ hΛ hΛU hL hpad hs hv μ hμ
    signedCrossParent signed_cross_parent_order signedCrossKind
    (signedCrossSwap false) W hMin (hMass N h.two)
  obtain ⟨G₁,hG₁,h1⟩ := hG L P Bs h hN hOuter Λ hΛ hΛU hL hpad hs hv μ hμ
    signedCrossParent signed_cross_parent_order signedCrossKind
    (signedCrossSwap true) W hMin (hMass N h.two)
  refine ⟨G₀∩G₁,canon_inter_good h.two a _ _ _ hG₀ hG₁,?_⟩
  intro Z hZG S hS rev
  cases rev
  · simpa only [signedCrossWeight,
      show 2*(((3:ℕ):ℝ)+1)^2=(32:ℝ) by norm_num] using h0 Z hZG.1 S hS
  · simpa only [signedCrossWeight,
      show 2*(((3:ℕ):ℝ)+1)^2=(32:ℝ) by norm_num] using h1 Z hZG.2 S hS

end ChaosF.S7
