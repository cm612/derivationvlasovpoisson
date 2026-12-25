module
public import ChaosF.Section7.Proofs.SignedDistinctPhysicalNear
public import ChaosF.Section7.Proofs.SignedOuterTreeMassGood

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs Classical
open scoped ENNReal

theorem signed_distinct_mass_good (T pad Cf cf A K a CΛ : ℝ)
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
          ∀ rev : Fin 3,
            let I := Finset.univ.filter (fun t : Fin 4 → Fin N => Function.Injective t)
            Bp*(∑ t∈I, signedDistinctWeight (F:=F) L A Z S rev t) ≤ Cm*logScale N^6*W := by
  classical
  obtain ⟨Cm,hCm,hMass⟩ := signed_distinct_physical_mass A K Cf cf hA hK hCf
  obtain ⟨N₀,hG⟩ := signed_outer_tree_mass_good T pad Cf cf A K (a+2) CΛ Cm
    hA hK (by linarith) hCΛ hCm.le 3 mΛ 6
  refine ⟨Cm+32,by linarith,N₀,?_⟩
  intro F N L P Bs h hN hOuter Λ hΛ hΛU hL hpad hs hv μ hprob hμ
  dsimp only
  let W := (N:ℝ)*scTau N^3*gg N
  have hMin := signed_min_mass_le_diagonal N h.two
  have he (v : Fin 3) := hG L P Bs h hN hOuter Λ hΛ hΛU hL hpad hs hv μ hμ
    (signedDistinctParent v) (signed_distinct_parent_order v) (signedDistinctKind v)
    (signedDistinctSwap v) W hMin (hMass N h.two v)
  obtain ⟨G₀,hG₀,h0⟩ := he 0
  obtain ⟨G₁,hG₁,h1⟩ := he 1
  obtain ⟨G₂,hG₂,h2⟩ := he 2
  refine ⟨(G₀∩G₁)∩G₂,signed_three_good h.two a _ _ _ _ hG₀ hG₁ hG₂,?_⟩
  intro Z hZG S hS rev
  have hv : rev=0 ∨ rev=1 ∨ rev=2 := by fin_cases rev <;> decide
  rcases hv with rfl|rfl|rfl
  · simpa only [signedDistinctWeight,show 2*(((3:ℕ):ℝ)+1)^2=(32:ℝ) by norm_num] using h0 Z hZG.1.1 S hS
  · simpa only [signedDistinctWeight,show 2*(((3:ℕ):ℝ)+1)^2=(32:ℝ) by norm_num] using h1 Z hZG.1.2 S hS
  · simpa only [signedDistinctWeight,show 2*(((3:ℕ):ℝ)+1)^2=(32:ℝ) by norm_num] using h2 Z hZG.2 S hS

end ChaosF.S7
