module
public import ChaosF.Section7.Proofs.CurShiftMassDef
public import ChaosF.Section7.Proofs.CurShiftTripleEvent
public import ChaosF.Section7.Proofs.CurShiftCommonEvent
public import ChaosF.Section7.Proofs.CurShiftConfidenceScale
public import ChaosF.Section7.Proofs.PthCompareCard

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Simultaneous confidence over all shells, both actual arrays,
and all four displacement/multiplier cost tests. -/
theorem cur_shift_all_events {F : Pred} {N : ℕ} (L : Restart N) (P : Prof)
    (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hI : L.InnerL) (hN : 3≤N) (hP : P.Ok)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hε : 0<F.E.ε N)
    (hrCur : 0<rCur L) (hr1 : rCur L≤1) (hεr : F.E.ε N≤rCur L/16) (hRr : scRf N≤rCur L/16)
    (hpad : scTau N≤pad/2) (hsmall' : Cf*scTau N^2≤1/16)
    (hRτ : scRf N≤scTau N) (hGτ : 64*scRf N*GG N≤scTau N)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (hsmall : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2)≤1/4)
    (hτ : 2*scTau N≤1/2) (hsv : 2*Cf*scTau N≤scBf N/8)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N)≤scBf N/2)
    (hrspace : 16*scRf N≤scBf N) (hρ : 2*scRho N≤scRf N)
    (B U : ℝ) (hh : 0<L.I.h) (hB : 2*B≤scRf N) (hBv : 2*B≤L.I.h*scBf N/8)
    (D Dh : ℝ) (hD : 0≤D) (hDh : 0≤Dh) (hU : 0<U)
    (hhat : IsProbabilityMeasure (F.hatLaw N L.I.a))
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N L.I.a z)) (hHd : ∀ z,0<F.hatDens N L.I.a z)
    (hμ : F.hatLaw N L.I.a≤ENNReal.ofReal Dh • markLaw F.E.f L.I.a)
    (hdens : ∀ z ξ,ENNReal.ofReal (F.offDens N L.I.a z ξ)≤ENNReal.ofReal D)
    (hunit : ∀ z ξ,1<‖ξ‖ → ENNReal.ofReal (F.offDens N L.I.a z ξ)=0)
    (a : ℝ) (ha : 0<a) (hlog : logScale N≤likelihoodScale N) :
    let n := ⌈(2*a+100)*likelihoodScale N⌉₊
    let μ := curJointLaw F N L.I.a
    ∃ G : Set (Config N×(Fin N→Pos)),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-2*a*likelihoodScale N)) ∧
      ∀ Z∈G,∀ r∈shells F.E N,∀ f : Bool,∀ k : Fin 4,
        let T := curShiftTriple F L χ B r U Cf f (curShiftKernel F L χ r k)
        ∀ w : (Fin 3→Fin N)→ℝ,(∀ t,0≤w t ∧ w t≤1)→∀ J : ℝ,0≤J→
        (∀ i,∑ t∈Finset.univ.filter (fun t : Fin 3→Fin N=>i∈Finset.univ.image t),w t*T t Z≤J) →
        ∑ t,w t*T t Z≤2*Real.exp 1*curShiftMass L Bs Cf cf D Dh U r k+2*(n:ℝ)*3*J := by
  classical
  intro n μ
  let ι := {r : ℝ // r∈shells F.E N}×Bool×Fin 4
  have hcard : (Fintype.card ι:ℝ)≤64*logScale N := by
    have H := pth_compare_card F hF.two hF.env.beta
    unfold ι
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Fintype.card_fin]
    push_cast
    linarith
  obtain ⟨hn,hn',hconf⟩ := cur_shift_confidence_scale hF.two a ha hlog (Fintype.card ι) hcard
  let Q := fun (p : ι) (Z : Config N×(Fin N→Pos))=>
    let T := curShiftTriple F L χ B p.1.1 U Cf p.2.1 (curShiftKernel F L χ p.1.1 p.2.2)
    ∀ w : (Fin 3→Fin N)→ℝ,(∀ t,0≤w t ∧ w t≤1)→∀ J : ℝ,0≤J→
    (∀ i,∑ t∈Finset.univ.filter (fun t : Fin 3→Fin N=>i∈Finset.univ.image t),w t*T t Z≤J) →
      ∑ t,w t*T t Z≤2*Real.exp 1*curShiftMass L Bs Cf cf D Dh U p.1.1 p.2.2+2*(n:ℝ)*3*J
  have hQ (p : ι) : ∃ G : Set (Config N×(Fin N→Pos)),MeasurableSet G ∧
      μ Gᶜ≤ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧ ∀ Z∈G,Q p Z := by
    let r := p.1.1
    have hrange := pth_work_shell_range F hF.two hF.env.beta r p.1.2
    have hr : 0<r := hε.trans_le hrange.1
    obtain ⟨hKm,hK0,hm,hKmean⟩ := cur_shift_kernel_mean L P hP Bs T pad Cf cf Λ hF hL hI hN χ hχ hε hrCur hr1 hεr hRr
      hpad hsmall' hRτ hGτ hhat hprob hHd Dh hDh hμ r hr p.2.2
    exact cur_shift_triple_event hn L P Bs T pad Cf cf Λ hF hL hP χ hχ hε hexp hsmall hτ hsv hs hrspace hρ
      B r U hr hrange.2 hh hB hBv D Dh hD hDh hU hhat hprob hμ hdens hunit
      (curShiftKernel F L χ r p.2.2) hKm hK0 (curShiftMean L Bs Cf cf Dh r p.2.2) hm hKmean p.2.1
  obtain ⟨G,hGm,hGp,hG⟩ := cur_common_event μ _ Q hQ
  refine ⟨G,hGm,hGp.trans hconf,?_⟩
  intro Z hZ r hr f k
  exact hG Z hZ (⟨r,hr⟩,f,k)

end ChaosF.Proofs
