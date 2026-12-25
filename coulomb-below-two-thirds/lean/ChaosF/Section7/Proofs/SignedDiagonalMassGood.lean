module
public import ChaosF.Section7.Proofs.SignedDiagonalPhysicalNear
public import ChaosF.Section7.Proofs.SignedDiagonalWeights
public import ChaosF.Section7.Proofs.SignedOuterTreeMassGood

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs Classical
open scoped ENNReal

theorem signed_diagonal_mass_good (T pad Cf cf A K a CΛ : ℝ)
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
      let W := (N:ℝ)*scTau N^3*gg N
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
        ∀ Z∈G, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
          ∀ rev : Bool,
            let I := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
            Bp*(∑ t∈I, signedDiagonalWeight (F:=F) L A Z S rev t) ≤ Cm*logScale N^4*W := by
  classical
  obtain ⟨Cm,hCm,hMass⟩ := signed_diagonal_physical_mass A K Cf cf hA hK hCf
  obtain ⟨N₀,hG⟩ := signed_outer_tree_mass_good T pad Cf cf A K (a+1) CΛ Cm
    hA hK (by linarith) hCΛ hCm.le 2 mΛ 4
  refine ⟨Cm+18,by linarith,N₀,?_⟩
  intro F N L P Bs h hN hOuter Λ hΛ hΛU hL hpad hs hv μ hprob hμ
  dsimp only
  let W := (N:ℝ)*scTau N^3*gg N
  have hMin := signed_min_mass_le_diagonal N h.two
  obtain ⟨G₀,hG₀,h0⟩ := hG L P Bs h hN hOuter Λ hΛ hΛU hL hpad hs hv μ hμ
    (signedFirstParent false) (signed_first_parent_order false) (signedDiagonalKind false)
    (signedFirstSwap false) W hMin (hMass N h.two).1
  obtain ⟨G₁,hG₁,h1⟩ := hG L P Bs h hN hOuter Λ hΛ hΛU hL hpad hs hv μ hμ
    (signedFirstParent true) (signed_first_parent_order true) (signedDiagonalKind true)
    (signedFirstSwap true) W hMin (hMass N h.two).2
  refine ⟨G₀∩G₁,canon_inter_good h.two a _ _ _ hG₀ hG₁,?_⟩
  intro Z hZG S hS rev
  cases rev
  · simpa only [signedDiagonalWeight,
      show 2*(((2:ℕ):ℝ)+1)^2=(18:ℝ) by norm_num] using h0 Z hZG.1 S hS
  · simpa only [signedDiagonalWeight,
      show 2*(((2:ℕ):ℝ)+1)^2=(18:ℝ) by norm_num] using h1 Z hZG.2 S hS

end ChaosF.S7
