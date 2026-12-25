module
public import ChaosF.Section7.Proofs.SignedFirstRepeatedPhysicalEvent
public import ChaosF.Section7.Proofs.SignedRepeatedPhysicalConfidence
public import ChaosF.Section7.Proofs.SignedRepeatedPhysicalParameters

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 RepulsiveChaos ChaosF.Proofs Classical
open scoped ENNReal

set_option maxHeartbeats 1200000 in
/-- A physical first-row repeated-source event at the target confidence,
with the concentration order, extension, and dyadic indices eliminated. -/
theorem signed_first_physical_repeat_good (T pad Cf cf K a A CΛ : ℝ)
    (hCf : 0 ≤ Cf) (hK : 0 ≤ K) (ha₀ : 0 < a) (hA : 0 < A) (hCΛ : 0 ≤ CΛ)
    (mΛ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ)
      (h : F.Setup L.I.a P Bs T pad Cf cf N) (hN₀ : N₀ ≤ N) (hN : 16 ≤ N) (hCfN : Cf ≤ N)
      (hOuter : L.Outer) (hε : 0 < F.E.ε N)
      (μ : Measure Phase) [IsProbabilityMeasure μ]
      (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
      (Λ : ℝ) (hΛ : 0 ≤ Λ) (hΛU : Λ ≤ CΛ*logScale N^mΛ) (hL : L.Ok F Λ)
      (hpad : scTau N ≤ pad/2) (hτsmall : Cf*scTau N^2 ≤ 1/8)
      (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
      (ha : L.I.a∈paddedWindow F.E.T pad) (hθ : F.θ ≤ F.E.T),
      let Bp := charge N/scRf N^2
      let W₀ := (N:ℝ)*scTau N^3
      let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-
        outForce χ F.E.ζ (F.E.ε N) (signedNearRadius N) u
      let X := fun x y => signedKernelImpulse F L B x y
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
        ∀ Z∈G, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
          let I := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
          let w := fun t : Fin 3 → Fin N => signedVisitRow (F:=F) L A Z S (t 0) (t 1) *
            signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2)
          let R := fun (t : Fin 3 → Fin N) (s : Fin 3) =>
            (∑ j ∈ (Finset.univ.image t).erase (t s), min (T0 L) ‖X (Z (t s)) (Z j)‖)
          Bp*(∑ t∈I, w t*(R t 0+R t 2)) ≤ C*logScale N^6*W₀*L.sq := by
  let D := 2/Real.log 2+8*(2+2*Cf)
  have hD : 0 ≤ D := by unfold D; have hlog := Real.log_pos (by norm_num : (1:ℝ)<2); positivity
  obtain ⟨C,hC,hRep⟩ := signed_first_repeated_physical_event T pad Cf cf A K D hCf hA hK hD
  obtain ⟨N₀,hCn⟩ := signed_repeated_physical_confidence a A CΛ ha₀ hCΛ mΛ
  refine ⟨C,hC,N₀,?_⟩
  intro F N L χ hχ P Bs h hN₀ hN hCfN hOuter hε μ hprob hμ Λ hΛ hΛU hL hpad hτsmall hscale ha hθ
  dsimp only
  have hnPos : 1 ≤ N := by omega
  obtain ⟨hn,hAr,hBudget,hConf⟩ := hCn hN₀ hnPos L hOuter Λ hΛ hΛU
  obtain ⟨hδ,hWin,hSmall,hReverse,hδRat,hkb,hlR,hklog⟩ :=
    signed_repeated_physical_parameters L F hL hOuter hN Cf A pad hCf hCfN hA hAr hpad hτsmall ha hθ
  obtain ⟨hrr,_,_,hb,_,hb₀⟩ := signed_near_scale_bounds L hOuter hN
  obtain ⟨hR,hR₁,_⟩ := coarse_scale_bounds N h.two
  have hh : 0 < L.I.h := by rw [hOuter.1]; unfold sch1 powScale; positivity
  obtain ⟨G,hG,hProb,hCost⟩ := hRep L χ hχ P Bs h hL hΛ hpad hA ha hWin hSmall hτsmall hscale
    hδ hReverse hε hh hrr (signedNearRadius N) hb _ hkb hR hR₁ _ hlR μ hμ hOuter hb₀ _ hn hklog hklog hδRat hBudget
  exact ⟨G,⟨hG,hProb.trans (by simpa only [one_mul] using hConf)⟩,hCost⟩

end ChaosF.S7
