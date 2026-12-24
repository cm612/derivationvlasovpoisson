module
public import RepulsiveChaos.Restart.Rest.Step.VariationFamily
public import RepulsiveChaos.Restart.Rest.Step.CommonList
public import RepulsiveChaos.Restart.Rest.Step.EndpointArith
public import RepulsiveChaos.Restart.Rest.Step.EndpointPartition
public import RepulsiveChaos.Restart.Rest.Step.Transfer
public import RepulsiveChaos.Restart.Rest.Canonical.Split
public import RepulsiveChaos.Step.Comparison
public import RepulsiveChaos.Step.Rest.GeometricStepAssembly

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

set_option maxHeartbeats 1500000 in
/-- RT8. Product shell tests on both arrays are transferred before selecting
one common whole-component list. All signed tests are forward; the reverse
array is used only for the large-increment positive cost and remainder. -/
theorem restart_step_test_with_lists (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ tuning : StepTuning, tuning.Valid ∧
    ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ, ∀ Cextra : ℝ, ∀ Kextra : ℕ, 0<Cextra →
    ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower →
      (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧
        ab.2-ab.1 ≤ stepLength tuning N) →
    ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
      G ⊆ goodInitial δ σ ∧
      ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
        let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
        ∀ A₀ A₁ : Finset (Fin N), ((N-A₀.card:ℕ):ℝ)≤Cextra*logScale N^Kextra*likelihoodScale δ N →
          ((N-A₁.card:ℕ):ℝ)≤Cextra*logScale N^Kextra*likelihoodScale δ N →
        ∃ S : Finset (Fin N), S⊆A₀ ∧ S⊆A₁ ∧ GeometricStepOutput s S C K ∧
          (∀ back, (∑ i ∈ S, ((maxStepError s back i)^2+stepRemainder s back i)) ≤
            C*logScale N^K*spacingD N ∧
            stepAbsoluteError χ s S back ≤ C*logScale N^K*radiusR δ N) ∧
          |restartEndpointError χ s S| ≤
            likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ) := by
  obtain ⟨tuning,ht,hStep⟩ := short_step_comparison δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  obtain ⟨Csh,hCsh,Nd,hDecomp⟩ := restart_shell_decompose δ σ χ hχ hδ hδ' hσ hσ'
  obtain ⟨Bt,ball,small,hBt,hball,hs,hs1,Na,hAna⟩ := analytic_shell_family δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨Λ,hΛ,hCompare⟩ := forward_backward_error T pad Cdata cdata
  obtain ⟨C₁,B',hC₁,hB',hLaw⟩ := pair_remainder_two_arrays Bt small Λ hBt hs hs1 hΛ
  obtain ⟨Ct,γt,hCt,hγt,Nt,hTiny⟩ := primitive_tiny_ball δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨Ns,hSplit⟩ := primitive_split δ σ T pad Cdata cdata Csh hδ hδ'
  refine ⟨tuning,ht,?_⟩
  intro B hB meshPower Cextra Kextra hCextra
  obtain ⟨Cs,cs,hCs,hcs,Ks,Nstep,hStep⟩ := hStep B hB meshPower
  let c₀ := B+4+meshPower
  let a₀ := c₀+1
  have hc₀ : 0<c₀ := by unfold c₀;positivity
  have ha₀ : 0<a₀ := by unfold a₀;positivity
  obtain ⟨Bclip,Cv,hBclip,hCv,Kv,hVar⟩ := shell_variation_list_family δ σ T pad Cdata cdata a₀ Csh ball C₁ tuning ht hδ hδ' hσ hσ' ha₀ hCsh (by linarith) hC₁
  let Ccommon := max Cv Cextra
  let Kcommon := max Kv Kextra
  have hCcommon : 0<Ccommon := hCv.trans_le (le_max_left _ _)
  obtain ⟨Cdel,hCdel,Kdel,hCommon⟩ := common_shell_list Cs Ccommon (4*Csh+2) Ks Kcommon hCs hCcommon (by positivity)
  obtain ⟨γv,hγv,Nv,hVar⟩ := hVar Cdel Kdel hCdel
  obtain ⟨γ,hγ,Narth,hArith⟩ := restart_endpoint_arith δ γt γv Ct Cv Cs Csh B' Kv Ks hδ hδ' hγt hγv hCt hCv hCs hCsh hB'
  obtain ⟨Ctr,ctr,hCtr,hctr,Ntr,hTransfer⟩ := transfer_step_events δ σ T pad Cdata cdata B c₀ 1 meshPower hδ hδ' hσ (by linarith) hB (by unfold c₀;linarith)
  obtain ⟨Ni,hInter⟩ := sampleGood_inter δ a₀ 1 c₀ 1 hδ hδ' one_pos hc₀ (by unfold a₀;linarith)
  obtain ⟨Nm,hNm⟩ := polylog_le_rpow 1 (2*Csh) one_pos 1 (by positivity)
  let C := max (max Cs Cdel) (Cs+Ctr)+1
  let K := max Ks Kdel
  have hC : 0<C := by unfold C;have := le_max_right (max Cs Cdel) (Cs+Ctr);linarith
  have hCsC : Cs≤C := by unfold C;linarith [le_max_left Cs Cdel,le_max_left (max Cs Cdel) (Cs+Ctr)]
  have hCdelC : Cdel≤C := by unfold C;linarith [le_max_right Cs Cdel,le_max_left (max Cs Cdel) (Cs+Ctr)]
  have hprobC : Cs+Ctr≤C := by unfold C;linarith [le_max_right (max Cs Cdel) (Cs+Ctr)]
  refine ⟨C,min cs ctr,γ,hC,lt_min hcs hctr,hγ,K,Nd+Na+Nt+Ns+Nstep+Nv+Narth+Ntr+Ni+Nm,?_⟩
  intro f hf φ hφ N hN hN2 steps hcard hstepTimes
  let p := likelihoodScale δ N
  let D := spacingD N
  let L := logScale N
  let Rcap := Cv*L^Kv*(coreM δ N*avgTau δ N+(avgTau δ N)^2)
  let V := p*D*(N:ℝ)^(-γv)
  let tiny := Ct*p*D*(N:ℝ)^(-γt)
  let budget := (1+2*B')*V+2*B'*Rcap*Cs*L^Ks*D
  have hp : 0≤p := by unfold p likelihoodScale;positivity
  have hD : 0≤D := by unfold D spacingD;positivity
  have hL : 1≤L := StepRest.step_logScale_one_le hN2
  have hLn : 0≤L := by linarith
  have hRcap : 0≤Rcap := by unfold Rcap coreM charge avgTau;positivity
  have hV : 0≤V := by unfold V;positivity
  have htiny : 0≤tiny := by unfold tiny;positivity
  have hbudget : 0≤budget := by unfold budget;positivity
  obtain ⟨m,hm,sh,hsh,K₀,hK₀,hKodd,hKsup,hKb,hpartition⟩ := hDecomp N (by omega) hN2
  have hcard' : Fintype.card (Fin m × Bool)≤N^1 := by
    have h1 := hNm N (by omega)
    rw [pow_one,Real.rpow_one] at h1
    have h2 : (2:ℝ)*m≤N := by nlinarith only [hm,h1]
    simpa [Fintype.card_prod,Fintype.card_bool,mul_comm] using (show 2*m≤N by exact_mod_cast h2)
  have hinter (F : Fin m × Bool→Set (Config N)) (hF : ∀ k,SampleGood δ a₀ 1 (productLaw f 0 N) (F k)) :
      SampleGood δ c₀ 1 (productLaw f 0 N) (⋂ k,F k) := by
    have hh := hInter N (by omega) (productLaw f 0 N) (Finset.univ : Finset (Fin m × Bool)) F
      (by simpa using hcard') (fun k _=>hF k)
    simpa using hh
  obtain ⟨Gs,hGs,hGs0,hStepZ⟩ := hStep f hf φ hφ N (by omega) hN2 steps hcard hstepTimes
  have hEvt (ab : ℝ × ℝ) : ∃ E : Bool→Set (Config N),
      (∀ back,MeasurableSet (E back)) ∧ (ab∈steps →
        (∀ back,SampleGood δ c₀ 1 (productLaw f ab.2 N) (E back)) ∧
        ∀ back Z,Z∈E back → ∀ k late,TaylorPairs δ f φ ab.2 late (sh k) Bt ball small Z ∧
          ∃ S₀,VariationList δ σ f φ ab.1 ab.2 back late (sh k) Bclip Cv Kv ball C₁ Cdel γv Kdel Z S₀) := by
    by_cases hab : ab∈steps
    swap
    · exact ⟨fun _=>univ,fun _=>MeasurableSet.univ,fun h=>(hab h).elim⟩
    obtain ⟨ha,hb,hlen⟩ := hstepTimes ab hab
    have hb' : ab.2∈Icc 0 T := ⟨ha.1.trans hb.1,hb.2⟩
    have hAna' (k : Fin m) (late : Bool) := hAna N (by omega) hN2 f hf φ hφ ab.2 hb' late (sh k) (hsh k)
    have hBad (k : Fin m) (late : Bool) : ∃ Bad : Set (Config N),MeasurableSet Bad ∧ productLaw f ab.2 N Bad=0 ∧
      ∀ Z∉Bad,TaylorPairs δ f φ ab.2 late (sh k) Bt ball small Z := (hAna' k late).2.2.2.2
    have hInter' (F : Fin m × Bool→Set (Config N)) (hF : ∀ k,SampleGood δ a₀ 1 (productLaw f ab.2 N) (F k)) :
        SampleGood δ c₀ 1 (productLaw f ab.2 N) (⋂ k,F k) := by
      have hh := hInter N (by omega) (productLaw f ab.2 N) (Finset.univ : Finset (Fin m × Bool)) F
        (by simpa using hcard') (fun k _=>hF k)
      simpa using hh
    obtain ⟨E,hE,hpayload⟩ := fixed_shell_events δ σ f φ ab.1 ab.2 sh Bt Bclip Cv ball small C₁ Cdel γv a₀ c₀ Kv Kdel
      hInter' hBad (fun back k late=>hVar f hf φ hφ N (by omega) hN2 ab.1 ab.2 ha hb hlen back late (sh k) (hsh k))
    exact ⟨E,fun back=>(hE back).1,fun _=>⟨hE,hpayload⟩⟩
  choose E hEm hE using hEvt
  obtain ⟨Gt,hGt,htrans⟩ := hTransfer f hf φ hφ N (by omega) hN2 steps hcard
    (fun ab hab => ⟨(hstepTimes ab hab).1,(hstepTimes ab hab).2.1⟩)
    (fun ab=>E ab false) (fun ab=>E ab true) (fun ab=>⟨hEm ab false,hEm ab true⟩)
    (fun ab hab=>⟨((hE ab hab).1 false).2,((hE ab hab).1 true).2⟩)
  let G := Gs∩Gt
  have hG := StepRest.sampleGood_inter_sum δ cs ctr Cs Ctr (productLaw f 0 N) Gs Gt hp hCs.le hCtr.le hGs hGt
  refine ⟨G,⟨hG.1,hG.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hprobC (Real.exp_pos _).le))⟩,
    fun Z hZ=>hGs0 hZ.1,?_⟩
  intro Z hZ ab hab htime s A₀ A₁ hA₀ hA₁
  obtain ⟨ha,hb,hlen⟩ := hstepTimes ab hab
  have hsValid : s.Valid T pad Cdata cdata := ⟨hN2,hδ,hδ',hσ,hσ',ht,hf,hφ,hGs0 hZ.1,ha,hb,hlen⟩
  have hb' : ab.2∈Icc 0 T := ⟨ha.1.trans hb.1,hb.2⟩
  let Y := refStep s false s.b
  let X := physical s s.b
  have hYX := htrans Z hZ.2 ab hab htime
  have hY : Y∈E ab false := hYX.1
  have hX : X∈E ab true := hYX.2
  obtain ⟨Sstep,hGeom,hErr⟩ := hStepZ Z hZ.1 ab hab htime
  let ι := Bool × (Fin m × Bool)
  let Arr := fun back : Bool => if back then X else Y
  have hArr (back : Bool) : Arr back∈E ab back := by cases back <;> assumption
  have hLists (key : ι) : ∃ S₀,VariationList δ σ f φ ab.1 ab.2 key.1 key.2.2 (sh key.2.1) Bclip Cv Kv ball C₁ Cdel γv Kdel (Arr key.1) S₀ :=
    ((hE ab hab).2 key.1 (Arr key.1) (hArr key.1) key.2.1 key.2.2).2
  choose lists hLists using hLists
  let J := Sum ι Bool
  let allLists : J→Finset (Fin N) := fun key=>match key with
    | .inl k=>lists k
    | .inr false=>A₀
    | .inr true=>A₁
  have hcardι : (Fintype.card J:ℝ)≤(4*Csh+2)*L := by
    have h : (Fintype.card J:ℝ)=4*m+2 := by simp [J,ι,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool];ring
    rw [h];nlinarith only [hm,hL]
  have hcommon (key : J) : ((N-(allLists key).card:ℕ):ℝ)≤Ccommon*L^Kcommon*p := by
    have hv := mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left Cv Cextra)
      (pow_le_pow_right₀ hL (le_max_left Kv Kextra)) (by positivity) hCcommon.le) hp
    have he := mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right Cv Cextra)
      (pow_le_pow_right₀ hL (le_max_right Kv Kextra)) (by positivity) hCcommon.le) hp
    cases key with
    | inl k=>exact (hLists k).loss.trans hv
    | inr k=>cases k <;> first | exact hA₀.trans he | exact hA₁.trans he
  obtain ⟨S,hSub,hSubList',hLoss,hDel',hGeometry⟩ := hCommon N hN2 s Sstep hGeom hcardι allLists hcommon
  have hSubList (k : ι) : S⊆lists k := hSubList' (.inl k)
  have hDel (k : ι) : (((lists k).card-S.card:ℕ):ℝ)≤Cdel*L^Kdel*p := hDel' (.inl k)
  have hRsum (back : Bool) : (∑ i∈S,stepRemainder s back i)≤Cs*L^Ks*D := by
    refine (Finset.sum_le_sum fun i _=>le_add_of_nonneg_left (sq_nonneg (maxStepError s back i))).trans ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun i _ _=>add_nonneg (sq_nonneg _) (norm_nonneg _))).trans (hErr back).1
  have hEach (k : Fin m) (late : Bool) : |pairSum S (shellPrimitive δ N late (sh k) f φ ab.2) X-
    pairSum S (shellPrimitive δ N late (sh k) f φ ab.2) Y|≤budget := by
    obtain ⟨hU,hell0,hell1,hA,_,_,_,_⟩ := hAna N (by omega) hN2 f hf φ hφ ab.2 hb' late (sh k) (hsh k)
    let U := shellU δ N (sh k).r
    let ell := shellEll δ N late (sh k).r
    have hell : 0<ell := (by positivity : 0<(N:ℝ)^(-6:ℝ)).trans_le hell0
    let P := shellPrimitive δ N late (sh k) f φ ab.2
    let I := shellVisit δ N late (sh k).r ball φ ab.2
    let M := shellTaylorCost δ N late (sh k) ball φ ab.2
    let g := shellGradient δ N late (sh k) f φ ab.2
    have hT := ((hE ab hab).2 false Y hY k late).1
    have hv := hLists (false,k,late)
    have hvb := hLists (true,k,late)
    have hv' := hv.tests S (hSubList (false,k,late)) (hDel (false,k,late))
    have hvb' := hvb.tests S (hSubList (true,k,late)) (hDel (true,k,late))
    have hRow (back : Bool) (i : Fin N) (hi : i∈S) :
        (∑ j∈S.filter (fun j=>j≠i),U*I (Arr back i) (Arr back j)/ell)≤Rcap := by
      have hsub : S.filter (fun j=>j≠i) ⊆ (lists (back,k,late)).filter (fun j=>j≠i) :=
        Finset.filter_subset_filter _ (hSubList (back,k,late))
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _=>div_nonneg (mul_nonneg hU (hA.I_pos _ _)) hell.le)).trans
        ((hLists (back,k,late)).row_cap i (hSubList (back,k,late) hi))
    have hh := shell_endpoint_budget T pad Cdata cdata s hsValid S Bt small Λ C₁ B' Bclip U ell hLaw hB'.le hell hU hBclip.le P I M g hA
      (fun i=>(hCompare N s hsValid i).1) (fun i hi j hj hij=>hT i j hij) V V V Rcap hRcap
      (hv'.1 rfl) hv'.2 hvb'.2 (hRow false) (hRow true)
    refine hh.trans ?_
    have hr1 := mul_le_mul_of_nonneg_left (hRsum false) hRcap
    have hr2 := mul_le_mul_of_nonneg_left (hRsum true) hRcap
    have hre := mul_le_mul_of_nonneg_left (add_le_add hr1 hr2) hB'.le
    unfold budget
    nlinarith only [hre]
  let P := primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) ab.2
  let P₀ := primitiveP f φ K₀ N (avgTau δ N) ab.2
  let Q := fun k late=>shellPrimitive δ N late (sh k) f φ ab.2
  have hPart (z z' : Phase) : P z z'=P₀ z z'+∑ k,∑ late : Bool,Q k late z z' :=
    (hSplit N (by omega) hN2 f hf φ hφ ab.2 hb' (nearForce χ δ σ N) K₀ m sh hsh hK₀ hKodd hKb hpartition z z').1
  have hTiny' (W : Config N) : |pairSum S P₀ W|≤tiny := by
    unfold pairSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _=>Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact hTiny N (by omega) hN2 f hf φ hφ ab.2 hb' K₀ hK₀ hKodd hKsup hKb W S
  have hEnd := endpoint_partition_bound S Y X P P₀ Q hPart tiny budget (hTiny' Y) (hTiny' X) hEach
  have hEnd' : |restartEndpointError χ s S|≤p*D*(N:ℝ)^(-γ) := by
    refine hEnd.trans ?_
    have hbound := mul_le_mul_of_nonneg_right hm (show 0≤2*budget by positivity)
    have har := hArith N (by omega) hN2
    change _≤_
    unfold tiny budget V Rcap
    nlinarith only [hbound,har]
  refine ⟨S,hSubList' (.inr false),hSubList' (.inr true),StepRest.geometric_output_mono hN2 s S (max_le hCsC hCdelC) le_rfl
    (le_max_left Cs Cdel |>.trans' hCs.le) hGeometry,?_,hEnd'⟩
  intro back
  have hpow : L^Ks≤L^K := pow_le_pow_right₀ hL (le_max_left _ _)
  have hCK := mul_le_mul hCsC hpow (by positivity) hC.le
  constructor
  · exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun i _ _=>add_nonneg (sq_nonneg _) (norm_nonneg _))).trans
      ((hErr back).1.trans (mul_le_mul_of_nonneg_right hCK hD))
  · exact (StepRest.stepAbsoluteError_mono χ s Sstep S hSub back).trans
      ((hErr back).2.trans (mul_le_mul_of_nonneg_right hCK (by unfold radiusR;positivity)))

theorem restart_step_test_assembly (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ tuning : StepTuning, tuning.Valid ∧
    ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ,
    ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower →
      (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧
        ab.2-ab.1 ≤ stepLength tuning N) →
    ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
      G ⊆ goodInitial δ σ ∧
      ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
        let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
        ∃ S : Finset (Fin N), GeometricStepOutput s S C K ∧
          (∀ back, (∑ i ∈ S, ((maxStepError s back i)^2+stepRemainder s back i)) ≤
            C*logScale N^K*spacingD N ∧
            stepAbsoluteError χ s S back ≤ C*logScale N^K*radiusR δ N) ∧
          |restartEndpointError χ s S| ≤
            likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ):= by
  obtain ⟨tuning,ht,h⟩ := restart_step_test_with_lists δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  refine ⟨tuning,ht,?_⟩
  intro B hB meshPower
  obtain ⟨C,c,γ,hC,hc,hγ,K,N₀,h⟩ := h B hB meshPower 1 0 one_pos
  refine ⟨C,c,γ,hC,hc,hγ,K,N₀,?_⟩
  intro f hf φ hφ N hN hN2 steps hcard htimes
  obtain ⟨G,hG,hG0,hZ⟩ := h f hf φ hφ N hN hN2 steps hcard htimes
  refine ⟨G,hG,hG0,?_⟩
  intro Z hZG ab hab hstop s
  have hz : ((N-(Finset.univ : Finset (Fin N)).card:ℕ):ℝ)≤1*logScale N^0*likelihoodScale δ N := by
    simp [Fintype.card_fin]
    unfold likelihoodScale
    positivity
  obtain ⟨S,_,_,hS,hRest,hEnd⟩ := hZ Z hZG ab hab hstop Finset.univ Finset.univ hz hz
  exact ⟨S,hS,hRest,hEnd⟩

end RepulsiveChaos.RestartRest
