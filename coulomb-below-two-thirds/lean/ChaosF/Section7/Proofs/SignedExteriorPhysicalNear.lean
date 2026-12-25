module
public import ChaosF.Section7.Proofs.SignedOuterPhysicalNearTree
public import ChaosF.Section7.Proofs.SignedFirstPhysicalMassGood
public import ChaosF.Section7.Proofs.SignedExteriorPhysicalMass
public import ChaosF.Section7.Proofs.SignedRepeatSquareRates
public import ChaosF.Section7.Proofs.SignedLocalRetainedMeas
public import ChaosF.Section7.Proofs.SignedRepeatedPhysicalConfidence
public import ChaosF.Section5.Proofs.CanonListSetup

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 RepulsiveChaos ChaosF.Proofs Classical
open scoped ENNReal

set_option maxHeartbeats 2500000 in
/-- One product-law event controls both orientations of the exterior
physical near-field test, with separate receiver cuts. -/
theorem signed_exterior_physical_near (T pad Cf cf K a A CΛ : ℝ)
    (hCf : 0 ≤ Cf) (hK : 0 ≤ K) (ha₀ : 0 < a) (hA : 0 ≤ A) (hCΛ : 0 ≤ CΛ)
    (mΛ : ℕ) :
    ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧ ∃ N₀ : ℕ,
    ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ)
      (h : F.Setup L.I.a P Bs T pad Cf cf N) (hN₀ : N₀ ≤ N) (hN : 16 ≤ N) (hCfN : Cf ≤ N)
      (hOuter : L.Outer) (hε : 0 < F.E.ε N)
      (μ : Measure Phase) [IsProbabilityMeasure μ]
      (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
      (Λ : ℝ) (hΛ : 1 ≤ Λ) (hΛU : Λ ≤ CΛ*logScale N^mΛ) (hL : L.Ok F Λ)
      (hpad : scTau N ≤ pad/2) (hτsmall : Cf*scTau N^2 ≤ 1/8)
      (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
      (hhsmall : Cf*L.I.h^2 ≤ 1/24)
      (ha : L.I.a∈paddedWindow F.E.T pad) (hα : F.α∈paddedWindow F.E.T pad)
      (hWin : Icc L.I.a (L.I.a+L.I.h) ⊆ paddedWindow F.E.T pad)
      (hSuf : Icc L.I.b L.T' ⊆ paddedWindow F.E.T pad)
      (hh₀ : L.I.h ≤ u₀) (hh₁ : L.I.h ≤ 1) (attach : Bool),
      let Bp := charge N/scRf N^2
      let ℓ := logScale N
      let p := T0 L
      let Γ := scGam N
      let W₀ := (N:ℝ)*scTau N^5*ff N
      let U₀ := fun w => outForce χ F.E.ζ (F.E.ε N) (rr L) w-
        outForce χ F.E.ζ (F.E.ε N) (signedNearRadius N) w
      let X := fun z => (Metric.closedBall (0:Phase) (N:ℝ)).indicator (signedKernelImpulse F L U₀ z)
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
        ∀ Z∈G, (∀ i, ‖Z i‖ ≤ (N:ℝ)) → ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
          ∀ rev : Bool, ∃ Q : Set Phase, MeasurableSet Q ∧
            let I := Finset.univ.filter (fun t : Fin 5 → Fin N => Function.Injective t)
            let f := fun j i k => if signedExteriorSwap rev j then
              signedRetainedEdge (F:=F) L A Z S (signedExteriorKind rev j) k i
              else signedRetainedEdge (F:=F) L A Z S (signedExteriorKind rev j) i k
            let w := fun t : Fin 5 → Fin N => ∏ j : Fin 4, f j (t (signedExteriorParent attach rev j)) (t j.succ)
            let Y := fun t => ∑ j∈Finset.univ \ Finset.univ.image t,
              (rproj p (X (Z (t 0)) (Z j))-∫ u, rproj p (X (Z (t 0)) u) ∂μ)
            let Flag := fun t => ∑ j∈Finset.univ \ Finset.univ.image t, if p < ‖X (Z (t 0)) (Z j)‖ then p else 0
            let Wt := fun t => if Z (t 0)∈Q then 0 else w t
            Bp*Γ^2*(∑ t∈I, if Z (t 0)∈Q then w t else 0) ≤ W₀ ∧
            Bp*(∑ t∈I, Wt t*‖Y t‖) ≤ C*ℓ^11*W₀*L.sq ∧
            Bp*(∑ t∈I, Wt t*signedHuber p ‖(2:ℝ) • Y t‖) ≤ C*ℓ^11*W₀*L.sq^2 ∧
            p*(Bp*(∑ t∈I, Wt t*Flag t)) ≤ C*ℓ^11*W₀*L.sq^2 := by
  classical
  obtain ⟨Cm,hCm,hM⟩ := signed_exterior_physical_mass A K Cf cf hA hK hCf
  obtain ⟨C,u₀,hC,hu₀,N₀,hNear⟩ := signed_outer_physical_near_tree T pad Cf cf K (a+1) CΛ Cm
    hCf hK (by linarith) hCΛ hCm.le mΛ 4 8
  refine ⟨C,u₀,hC,hu₀,N₀,?_⟩
  intro F N L χ hχ P Bs h hN₀ hN hCfN hOuter hε μ hprob hμ Λ hΛ hΛU hL hpad hτsmall
    hscale hhsmall ha hα hWin hSuf hh₀ hh₁ attach
  dsimp only
  have hmin := le_refl ((N:ℝ)*scTau N^5*ff N)
  have hMass (rev : Bool) : (charge N/scRf N^2)*(2*Real.exp 1*(N:ℝ)^5*
      (∏ j : Fin 4, signedEdgeCost N A K Cf cf (signedExteriorKind rev j))) ≤
        Cm*logScale N^8*((N:ℝ)*scTau N^5*ff N) := by
    exact hM N h.two rev
  have hMeas (rev : Bool) (S : Finset (Fin N)) (j : Fin 4) (i k : Fin N) :
      Measurable (Function.uncurry (signedLocalRetainedEdge (F:=F) L A S (signedExteriorKind rev j) i k)) := by
    exact signed_local_retained_meas L P Bs T pad Cf cf A Λ h hL hpad ha hα hSuf S _ i k
  have hPair (rev : Bool) :=
    hNear L χ hχ P Bs h hN₀ hN hCfN hOuter hε μ hμ A Λ hA hΛ hΛU hL hpad hτsmall hscale
      hhsmall (signedExteriorParent attach rev) (signed_exterior_parent_order attach rev) (signedExteriorKind rev) (signedExteriorSwap rev)
      (hMeas rev) ha hWin hh₀ hh₁ ((N:ℝ)*scTau N^5*ff N) hmin (hMass rev)
  obtain ⟨G₀,hG₀,h₀⟩ := hPair false
  obtain ⟨G₁,hG₁,h₁⟩ := hPair true
  refine ⟨G₀∩G₁,canon_inter_good h.two a _ _ _ hG₀ hG₁,?_⟩
  intro Z hZ hBox S hS rev
  cases rev
  · exact h₀ Z hZ.1 hBox S hS
  · exact h₁ Z hZ.2 hBox S hS

end ChaosF.S7
