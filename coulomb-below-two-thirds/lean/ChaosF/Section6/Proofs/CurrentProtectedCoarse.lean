module
public import ChaosF.Section6.Proofs.CurrentProtectedBudgets
public import ChaosF.Section6.Proofs.CurrentDisplacementBudget
public import ChaosF.Section6.Proofs.CurrentWeightedHattedEvent
public import ChaosF.Section6.Proofs.CoarseTests
public import ChaosF.Section6.Proofs.CoarseLaw
public import ChaosF.Section6.Proofs.CurrentOffsetData
public import ChaosF.Section6.Proofs.CurrentProbabilityCore
public import ChaosF.Section6.Proofs.CurrentBudgetDom
public import ChaosF.Section6.Proofs.CurrentSignedScaleCore

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical
open scoped ENNReal

/-- The already established frozen-receiver estimate, with just the
part used by signed current matching. -/
def CurrentReceiverInput : Prop :=
  ∀ (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hP : P.Ok) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (a : ℝ) (ha : 0<a) (Cl : ℝ) (ml : ℕ),
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N),N₀≤N→
      F.Setup L.I.a P Bs T pad Cf cf N→L.Ok F (Cl*logScale N^ml)→L.InnerL→
      ∃ G : Set (Config N),SampleGood a 1 (Measure.pi fun _ : Fin N=>F.hatLaw N L.I.a) G ∧
        ∀ Zh∈G,∃ O : Finset (Fin N),(O.card:ℝ)≤C*logScale N^m*likelihoodScale N ∧
          ∀ i,i∉O→∀ j,∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh i j t‖+
           L.I.h*‖deriv (Tcur F L χ Zh i j) t‖≤C*logScale N^m*dCur L

set_option maxHeartbeats 750000 in
/-- Select the same protected receiver list for the moment budget,
the displacement price and the deterministic pointwise caps. Its
choice uses the hatted array alone. -/
theorem current_protected_coarse (hRecv : CurrentReceiverInput)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hP : P.Ok) (hCf : 0≤Cf)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (A : ℝ) (hA : 20≤A) (a : ℝ) (ha : 0<a)
    (Cl : ℝ) (ml : ℕ) :
    ∃ m₀ : ℕ,∀ m₁≥m₀,∃ C B U V : ℝ,0<C ∧ 0<B ∧ 0<U ∧ 0<V ∧
      ∃ mC mB mU N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N),N₀≤N→
      F.Setup L.I.a P Bs T pad Cf cf N→L.Ok F (Cl*logScale N^ml)→L.InnerL→
      charge N≤L.I.h→0<L.I.h→L.I.h≤pad/2→charge N≤ rCur L→ rCur L≤1→ rCur L=curSigR N→
      0<F.E.ε N→0< rCur L→F.E.ε N≤ rCur L/16→0<scRf N→
      scTau N≤pad/2→Cf*scTau N^2≤1/8→(2*((1+Cf)*logScale N^2)+1)*(N:ℝ)^(-10:ℝ)≤ rCur L→
      ∃ G : Set (Config N),SampleGood a 1 (Measure.pi fun _ : Fin N=>F.hatLaw N L.I.a) G ∧
       ∀ Zh∈G,∃ S : Finset (Fin N),
        (Sᶜ.card:ℝ)≤B*logScale N^mB*likelihoodScale N ∧
        S⊆F.canon L.I.a Zh (A+4) m₁ ∧
        (∀ i∈S,∀ j,∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh i j t‖+L.I.h*‖deriv (Tcur F L χ Zh i j) t‖≤C*logScale N^mC*dCur L) ∧
        (∑ e∈currentVisitEdges (F:=F) L Zh S,(charge N/scRf N^2)*
          (sSup ((fun t=>‖Tcur F L χ Zh e.1 e.2 t‖) '' Icc L.I.a L.I.b)+
           sSup ((fun t=>‖Tcur F L χ Zh e.2 e.1 t‖) '' Icc L.I.a L.I.b)))≤U*logScale N^mU*((N:ℝ)*L.I.h^2*charge N/rCur L) ∧
        (∑ e∈currentVisitEdges (F:=F) L Zh S,F.Jw L.I.a Zh 7 (Icc L.I.a L.I.b) e.1 e.2)≤
          V*((N:ℝ)*L.I.h*scRho N+likelihoodScale N*jStar N) := by
  obtain ⟨m₀,hcanon⟩ := coarse_tests_proof P hP Bs T pad Cf cf (A+4) (by linarith)
  refine ⟨m₀,?_⟩
  intro m₁ hm₁
  obtain ⟨C,hC,mC,Nc,hRc⟩ := hRecv P Bs T pad Cf cf hP χ hχ (a+2) (by positivity) Cl ml
  obtain ⟨B₀,hB₀,mB,Nb,hBc⟩ := hcanon m₁ hm₁ (a+2) (by positivity)
  obtain ⟨D,hD,Nd,hDens⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨K,hK,Nk,hLaw⟩ := coarse_laws P hP Bs T pad Cf cf
  obtain ⟨U₀,hU₀,mU,Nu,hUc⟩ := current_weighted_hatted_event χ hχ P Bs T pad Cf cf (1+K) (a+2) A hCf (by linarith) (by positivity) m₁
  let D₁ := D*(RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)+1)+
      (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf)+2*Cf
  let U := 2*U₀*(1+3*D₁)
  let V := 1+max 0 (2*Real.exp 1*((1+K)*coarseMassK Cf cf*7^3))+8*(a+3)*56*(m₁:ℝ)
  have hD₁ : 0≤D₁ := by
    unfold D₁
    have := RepulsiveChaos.rhoBound_nonneg (Cd:=Cf) (cd:=cf) hCf
    have := RepulsiveChaos.ballVol_nonneg
    positivity
  have hU : 0<U := by unfold U; positivity
  have hV : 0<V := by unfold V; positivity
  refine ⟨C,B₀+C+1,U,V,hC,by positivity,hU,hV,mC,mB+mC,mU,Nc+Nb+Nd+Nk+Nu,?_⟩
  intro F N L hN hF hL hI hqh hh hpad hqr hr1 hrEq he hr her hR hpadτ hτ hmesh
  obtain ⟨Gr,hGr,hgr⟩ := hRc F N L (by omega) hF hL hI
  obtain ⟨Gc,hGc,hgc⟩ := hBc F N L.I.a (by omega) hF _ (Or.inl rfl)
  obtain ⟨hhat,_,_,hd⟩ := hDens F N L.I.a (by omega) hF
  haveI : IsProbabilityMeasure (F.hatLaw N L.I.a) := hhat
  have hμ := (hLaw F N L.I.a (by omega) hF (F.hatLaw N L.I.a) (Or.inl rfl)).2.2.2
  obtain ⟨Gw,hGw,hgw⟩ := hUc F N L _ (by omega) hF hL hI hqh hpad hqr hr1 hrEq hpadτ hmesh _ hμ
  obtain ⟨Gj,hGj,hgj⟩ := currentJ_pair_event L (a+2) P Bs T pad Cf cf _ hF hL hpadτ hτ (by positivity)
    (F.hatLaw N L.I.a) (1+K) (by positivity) hμ
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by have := hF.two; omega)) (by norm_num [eta])
  let G := (Gr∩Gc)∩(Gw∩Gj)
  have hG : SampleGood a 1 (Measure.pi fun _ : Fin N=>F.hatLaw N L.I.a) G := by
    apply current_sample_inter a hp
    · exact current_sample_inter (a+1) hp (by simpa only [show a+1+1=a+2 by ring] using hGr) (by simpa only [show a+1+1=a+2 by ring] using hGc)
    · exact current_sample_inter (a+1) hp (by simpa only [show a+1+1=a+2 by ring] using hGw) (by simpa only [show a+1+1=a+2 by ring] using hGj)
  have hswin : L.I.a∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.env.data.pad_pos,hF.ok.start,hF.mem.1],by linarith [hF.env.data.pad_pos,hF.ok.stop,hF.mem.2]⟩
  have hψc : Continuous F.P.ψ := by rw [hF.prof]; exact hP.ψ.smooth.continuous
  have hfc : Continuous (F.E.f L.I.a) := od_slice_cont hF.env.data hswin
  have hjoint : Continuous (fun p : Phase×Pos=>F.P.ψ p.2*F.E.f L.I.a (p.1.1-scRf N • p.2,p.1.2)) :=
    (hψc.comp continuous_snd).mul (hfc.comp (by fun_prop))
  have hhatm : Measurable (F.hatDens N L.I.a) := (hjoint.stronglyMeasurable.integral_prod_right' (ν:=(volume:Measure Pos))).measurable
  refine ⟨G,hG,?_⟩
  intro Zh hZh
  obtain ⟨O,hO,hRcv⟩ := hgr Zh hZh.1.1
  have hCan := (hgc Zh hZh.1.2).1
  let S := F.canon L.I.a Zh (A+4) m₁ \ O
  have hS : S⊆F.canon L.I.a Zh (A+4) m₁ := Finset.sdiff_subset
  have hLog := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
  change 1≤logScale N at hLog
  have hSc : (Sᶜ.card:ℝ)≤B₀*logScale N^mB*likelihoodScale N+C*logScale N^mC*likelihoodScale N := by
    have hsub : Sᶜ⊆(F.canon L.I.a Zh (A+4) m₁)ᶜ∪O := by
      intro i hi
      simp only [S,Finset.mem_compl,Finset.mem_sdiff,Finset.mem_union,not_and_or,not_not] at hi ⊢
      exact hi
    have hc := Finset.card_le_card hsub |>.trans (Finset.card_union_le _ _)
    exact (by exact_mod_cast hc : (Sᶜ.card:ℝ)≤_+_).trans (add_le_add hCan hO)
  have hSc' : (Sᶜ.card:ℝ)≤(B₀+C+1)*logScale N^(mB+mC)*likelihoodScale N := by
    refine hSc.trans ?_
    have H := current_list_budget_dom (logScale N) B₀ C hLog hB₀.le hC.le mB mC 1
    have H' := mul_le_mul_of_nonneg_right H (zero_le_one.trans hp)
    push_cast at H'
    linarith only [H']
  have hRcv' : ∀ i∈S,∀ j,∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh i j t‖+L.I.h*‖deriv (Tcur F L χ Zh i j) t‖≤C*logScale N^mC*dCur L :=
    fun i hi=>hRcv i (Finset.mem_sdiff.mp hi).2
  obtain ⟨hw₁,hw₂⟩ := hgw Zh hZh.2.1
  have hwd := current_displacement_budget L χ hχ P Bs T pad Cf cf _ hF hL hI hrEq he hr her (D*scRf N) D
    (by positivity) hD.le le_rfl hhatm (fun z=>(hd z).1.le) (fun z=>(hd z).2.2.1) Zh
    (currentCoarseAdj F (N:=N) L.I.a (A+4)) (currentEncounter F L (7*scRf N) (logScale N^2) Cf)
    (fun z=>‖z.2‖≤logScale N^2) m₁ U₀ hU₀.le mU hw₁ hw₂ _ (Finset.Subset.refl _)
  have hShift := current_protected_shift_budget L χ Zh S A hA m₁ P Bs T pad Cf cf _ hF hL hh hpad hS _ hwd hχ
  have hJ := current_protected_J_budget L Zh S A hA m₁ P Bs T pad Cf cf _ hF hL hS hR hpadτ hτ
    (2*Real.exp 1*((1+K)*coarseMassK Cf cf*7^3)*(N:ℝ)*L.I.h*scRho N+
      8*(a+3)*likelihoodScale N*(56*(m₁:ℝ)*jStar N)) (fun hrow=>
        (hgj Zh hZh.2.2 S _ (by unfold jStar charge scRho scRf powScale; positivity) hrow).trans_eq (by ring))
  refine ⟨S,hSc',hS,hRcv',hShift, hJ.trans ?_⟩
  let X := (N:ℝ)*L.I.h*scRho N
  let Y := likelihoodScale N*jStar N
  have hX : 0≤X := by unfold X scRho powScale; positivity
  have hY : 0≤Y := by unfold Y jStar likelihoodScale charge scRho scRf powScale; positivity
  have hV₁ : 2*Real.exp 1*((1+K)*coarseMassK Cf cf*7^3)≤V := by
    unfold V
    linarith [le_max_right 0 (2*Real.exp 1*((1+K)*coarseMassK Cf cf*7^3)),
      show 0≤8*(a+3)*56*(m₁:ℝ) by positivity]
  have hV₂ : 8*(a+3)*56*(m₁:ℝ)≤V := by unfold V; linarith [le_max_left 0 (2*Real.exp 1*((1+K)*coarseMassK Cf cf*7^3))]
  calc
    _ = (2*Real.exp 1*((1+K)*coarseMassK Cf cf*7^3))*X+(8*(a+3)*56*(m₁:ℝ))*Y := by unfold X Y; ring
    _ ≤ V*X+V*Y := add_le_add (mul_le_mul_of_nonneg_right hV₁ hX) (mul_le_mul_of_nonneg_right hV₂ hY)
    _ = _ := by unfold X Y; ring
end ChaosF.Proofs
