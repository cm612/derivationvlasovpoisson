module
public import ChaosF.Section6.Proofs.CurrentProtectedMatching
public import ChaosF.Section6.Proofs.CurrentMatchingFamilyTail
public import ChaosF.Section6.Proofs.CurrentSignedCanon

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical
open scoped ENNReal

set_option maxHeartbeats 750000 in
/-- Conditional independent-offset concentration on the protected list.
The actual signed work, not a proxy, is controlled for supported offsets. -/
theorem current_protected_tail {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Zh : Config N) (S : Finset (Fin N))
    (A : ℝ) (hA : 20≤A) (m : ℕ) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hP : P.Ok)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2) (hR : 0<scRf N)
    (he : 0<F.E.ε N) (heρ : F.E.ε N≤scRho N) (hρR : scRho N≤scRf N)
    (hS : S⊆F.canon L.I.a Zh (A+4) m)
    (hcur : ∀ i∈S,∀ j∈S,∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh i j t‖≤scRf N)
    [∀ i,IsProbabilityMeasure (F.offLaw N L.I.a (Zh i))]
    (hunit : ∀ᵐ ξ ∂(Measure.pi fun i=>F.offLaw N L.I.a (Zh i)),∀ i,‖ξ i‖≤1)
    (b D W H t v : ℝ) (hb : 0<b) (hD : 0≤D) (hW : 0≤W) (hH : 0≤H) (ht : 0≤t)
    (hscale : ((2*m*(m+1)+1:ℕ):ℝ)*(H+Real.sqrt (2*(D*W)*t)+(4/3)*b*t)≤v)
    (d M : Fin N×Fin N→ℝ)
    (hcap : ∀ a∈currentVisitEdges (F:=F) L Zh S,∀ xy,|currentClippedPairValue F L χ Zh a.1 a.2 xy|≤b)
    (hlin : ∀ a∈currentVisitEdges (F:=F) L Zh S,∀ xy,|currentClippedPairValue F L χ Zh a.1 a.2 xy|≤D)
    (hd : ∀ a∈currentVisitEdges (F:=F) L Zh S,0≤d a)
    (hm : ∀ a∈currentVisitEdges (F:=F) L Zh S,0≤M a)
    (hfirst : ∀ a∈currentVisitEdges (F:=F) L Zh S,
      (∫ xy,|currentClippedPairValue F L χ Zh a.1 a.2 xy| ∂((F.offLaw N L.I.a (Zh a.1)).prod (F.offLaw N L.I.a (Zh a.2))))≤d a)
    (hmean : ∀ a∈currentVisitEdges (F:=F) L Zh S,
      |∫ xy,currentClippedPairValue F L χ Zh a.1 a.2 xy ∂((F.offLaw N L.I.a (Zh a.1)).prod (F.offLaw N L.I.a (Zh a.2)))|≤M a)
    (hWsum : ∑ a∈currentVisitEdges (F:=F) L Zh S,d a≤W)
    (hHsum : ∑ a∈currentVisitEdges (F:=F) L Zh S,M a≤H) :
    (Measure.pi fun i=>F.offLaw N L.I.a (Zh i))
      {ξ | ¬(∀ i,‖ξ i‖≤1) ∨ v < |∑ i∈S,∑ j∈S.filter (fun j=>i<j),currentSignedWeight F L χ Zh (shift Zh ξ) i j|}
      ≤ ((2*m*(m+1)+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (2*Real.exp (-t)) := by
  obtain ⟨n,M₁,hM₁,hcover⟩ := current_protected_matching L Zh S A hA m hR Λ hL hS
  let E := currentVisitEdges (F:=F) L Zh S
  let μ := fun i=>F.offLaw N L.I.a (Zh i)
  haveI : ∀ i,IsProbabilityMeasure (μ i) := by intro i; dsimp [μ]; infer_instance
  let f := fun a : Fin N×Fin N=>currentClippedPairValue F L χ Zh a.1 a.2
  have hmeas : ∀ a∈E,Measurable (f a) := fun a _=>
    current_clipped_pair_value_measurable F L χ hχ Zh a.1 a.2 P Bs T pad Cf cf Λ hF hL hP
  have htail := current_matching_family_tail μ E M₁ (fun r=>(hM₁ r).1) (fun r=>(hM₁ r).2)
    hcover f hmeas b D W H t hb hD hW hH ht hcap hlin d M hd hm hfirst hmean hWsum hHsum
  refine le_trans (measure_mono_ae ?_) htail
  filter_upwards [hunit] with ξ hξ hx
  have hEq := current_protected_sum_eq L χ Zh ξ hξ S P Bs T pad Cf cf Λ hF hL hexp hR he heρ hρR hcur
  have hx' := hx.resolve_left (not_not_intro hξ)
  exact hscale.trans_lt (by rwa [←hEq] )
end ChaosF.Proofs
