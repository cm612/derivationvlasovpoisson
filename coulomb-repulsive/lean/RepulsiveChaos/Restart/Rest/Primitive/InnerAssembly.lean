module
public import RepulsiveChaos.Restart.Rest.Step.Assembly
public import RepulsiveChaos.Restart.Rest.Primitive.StepIdentity
public import RepulsiveChaos.Restart.Rest.Primitive.BAssembly
public import RepulsiveChaos.Restart.Rest.Primitive.ListChange
public import RepulsiveChaos.Restart.Rest.Primitive.CanonicalMesh
public import RepulsiveChaos.Restart.Rest.Primitive.LargePartition
public import RepulsiveChaos.Restart.Rest.Primitive.Telescope

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- The exact IP3 theorem interface reserved for the other writer.
No hypothesis is added to the frozen theorem: the final wrapper supplies
the library proof of this proposition. -/
def RemainingInput (δ σ T pad Cdata cdata : ℝ) (χ : ℝ→ℝ) : Prop :=
  ∀ (tuning : StepTuning), tuning.Valid → ∀ B : ℝ,0<B → ∀ meshPower : ℕ,∀ C₃ : ℝ,∀ K₃ : ℕ,
    ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower →
      (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧ ab.2-ab.1≤stepLength tuning N) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G⊆goodInitial δ σ ∧
      ∀ Z∈G,∀ ab∈steps,ab.2≤stopTime δ σ T B f Z →
      let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
      ∀ S : Finset (Fin N),GeometricStepOutput s S C₃ K₃ →
        |remainingStepWork χ s S|≤spacingD N*likelihoodScale δ N*(N:ℝ)^(-γ)

/-- The uniform near-score centring estimate supplied by IP3-3. -/
def CenteringInput (δ σ T pad Cdata cdata : ℝ) (χ : ℝ→ℝ) : Prop :=
  ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ f : ℝ→Phase→ℝ,RepulsiveData T pad Cdata cdata f →
  ∀ N≥N₀,2≤N → ∀ u∈Icc 0 T,∀ z z' : Phase,
    |centredScore f (nearForce χ δ σ N) u z z'-pairScore f (nearForce χ δ σ N) u z z'|≤C*radiusR δ N

/-- Elementary per-step triangle inequality, retaining each cost with its
own physical scale. -/
theorem inner_step_algebra (A L J Pa Pb Ba Ca Cb Lc rem c1 c2 c3 c4 c5 c6 : ℝ)
    (hpart : A=J+Lc+rem)
    (hJ : |J-(Pa-Pb+Ba)|≤c1)
    (hB : |Ba|≤c2) (hCa : |Pa-Ca|≤c3) (hCb : |Pb-Cb|≤c4)
    (hL : |Lc-L|≤c5) (hR : |rem|≤c6) :
    |A-L-(Ca-Cb)|≤c1+c2+c3+c4+c5+c6 := by
  have he : A-L-(Ca-Cb)=(J-(Pa-Pb+Ba))+Ba+(Pa-Ca)-(Pb-Cb)+(Lc-L)+rem := by rw [hpart];ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have h1 := (abs_add_le ((J-(Pa-Pb+Ba))+Ba+(Pa-Ca)-(Pb-Cb)) (Lc-L))
  have h2 := abs_sub ((J-(Pa-Pb+Ba))+Ba+(Pa-Ca)) (Pb-Cb)
  have h3 := abs_add_le ((J-(Pa-Pb+Ba))+Ba) (Pa-Ca)
  have h4 := abs_add_le (J-(Pa-Pb+Ba)) Ba
  linarith

set_option maxHeartbeats 1800000 in
/-- IP6 assembly. Both prescribed endpoint canonical lists are imposed
before the shell tests' deletion-tolerant conclusion is used. Thus the
list-change cost uses only canonical absolute rows, never the square of
the number of added labels. -/
theorem inner_primitive_comparison_assembly (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hRem : RemainingInput δ σ T pad Cdata cdata χ)
    (hCenter : CenteringInput δ σ T pad Cdata cdata χ) :
    ∃ tuning : StepTuning, tuning.Valid ∧
    ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ,
      ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ mesh : Finset ℝ, mesh.card ≤ N^meshPower →
      (∀ t ∈ mesh, t ∈ Icc 0 T) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧ ∀ Z ∈ G,
        ∀ t ∈ mesh, t ≤ stopTime δ σ T B f Z →
          (∀ ab ∈ shortIntervals tuning N t,
            ((largeLabels tuning (fun u => particleFlow δ σ u Z) ab.1 ab.2).card:ℝ) ≤
              C*likelihoodScale δ N) ∧
          IntegrableOn (fun u => scoreSum f (nearForce χ δ σ N) u
            (particleFlow δ σ u Z)) (Icc 0 t) volume ∧
          |(∫ u in Icc 0 t, scoreSum f (nearForce χ δ σ N) u (particleFlow δ σ u Z))-
              largeWork χ δ σ t tuning f φ Z| ≤ likelihoodScale δ N*(N:ℝ)^(-γ) := by
  obtain ⟨tuning,htuning,hRT⟩ := restart_step_test_with_lists δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  obtain ⟨M,hM,Nmesh,hMesh⟩ := short_mesh tuning htuning T
  obtain ⟨Ccenter,hCcenter,Ncenter,hCenter⟩ := hCenter
  obtain ⟨Nid,hId⟩ := step_inner_identity δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  obtain ⟨Cpr,hCpr,Npr,hCrude⟩ := near_primitive_crude δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  refine ⟨tuning,htuning,?_⟩
  intro B hB meshPower
  obtain ⟨Can,Cp,cp,γc,hCan,hCp,hcp,hγc,Kcan,Ncan,hCanon⟩ :=
    canonical_mesh_test δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ' B hB (meshPower+2)
  obtain ⟨Cs,cs,γs,hCs,hcs,hγs,Ks,Ns,hRT⟩ := hRT B hB (meshPower+1) Can Kcan hCan
  obtain ⟨Cb,cb,hCb,hcb,hBtest⟩ := B_integral_small_for_deletions δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ' tuning htuning B hB (meshPower+1)
  obtain ⟨γb,hγb,Nb,hBtest⟩ := hBtest Cs Ks hCs
  obtain ⟨Cr,cr,γr,hCr,hcr,hγr,Kr,Nr,hRem⟩ := hRem tuning htuning B hB (meshPower+1) Cs Ks
  obtain ⟨γ,hγ,Na,hArith⟩ := inner_total_arith δ γr γb γs γc Cs (Ccenter*Cs) M Ks hδ hγr hγb hγs hγc hCs (by positivity) hM
  let C := Cp+Cs+Cb+Cr
  let c := min (min cp cs) (min cb cr)
  have hC : 0<C := by unfold C;positivity
  have hc : 0<c := lt_min (lt_min hcp hcs) (lt_min hcb hcr)
  refine ⟨C,c,γ,hC,hc,hγ,Nmesh+Ncenter+Nid+Npr+Ncan+Ns+Nb+Nr+Na,?_⟩
  intro f hf φ hφ N hN hN2 mesh hcard htimes
  let p := likelihoodScale δ N
  let D := spacingD N
  let L := logScale N
  let r := radiusR δ N
  let P := primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N)
  let steps := mesh.biUnion (fun t=>(shortIntervals tuning N t).toFinset)
  let times := insert 0 (mesh∪steps.image Prod.fst∪steps.image Prod.snd)
  have hp : 0≤p := by unfold p likelihoodScale;positivity
  have hD : 0<D := spacingD_pos (by omega)
  have hL : 0≤L := by
    unfold L logScale
    apply Real.log_nonneg
    have hn : (2:ℝ)≤N := by exact_mod_cast hN2
    linarith
  have hr : 0≤r := by unfold r radiusR;positivity
  have hCn : Cs≤C := by unfold C;linarith
  obtain ⟨hsteps,hTimes,hStepValid,hTimeValid,hLength⟩ := hMesh N (by omega) hN2 meshPower mesh hcard htimes
  obtain ⟨canon,hCanon⟩ := hCanon f hf φ hφ N (by omega) hN2
  obtain ⟨Gc,hGc,hCanZ⟩ := hCanon times hTimes (hTimeValid hf.T_pos.le)
  obtain ⟨Gs,hGs,hGs0,hRTZ⟩ := hRT f hf φ hφ N (by omega) hN2 steps hsteps hStepValid
  obtain ⟨Gb,hGb,hGb0,hBZ⟩ := hBtest f hf φ hφ N (by omega) hN2 steps hsteps hStepValid
  obtain ⟨Gr,hGr,hGr0,hRemZ⟩ := hRem f hf φ hφ N (by omega) hN2 steps hsteps hStepValid
  let G := (Gc∩Gs)∩(Gb∩Gr)
  have hG := StepRest.sampleGood_inter_sum δ (min cp cs) (min cb cr) (Cp+Cs) (Cb+Cr) (productLaw f 0 N) (Gc∩Gs) (Gb∩Gr)
    hp (by positivity) (by positivity)
    (StepRest.sampleGood_inter_sum δ cp cs Cp Cs (productLaw f 0 N) Gc Gs hp hCp.le hCs.le hGc hGs)
    (StepRest.sampleGood_inter_sum δ cb cr Cb Cr (productLaw f 0 N) Gb Gr hp hCb.le hCr.le hGb hGr)
  refine ⟨G,by simpa [G,C,c,add_assoc] using hG,fun Z hZ=>hGs0 hZ.1.2,?_⟩
  intro Z hZ t ht hstop
  let F := fun u=>scoreSum f (nearForce χ δ σ N) u (particleFlow δ σ u Z)
  let Pa := fun u=>pairSum (canon u (particleFlow δ σ u Z)) (P u) (particleFlow δ σ u Z)
  let large := fun ab : ℝ × ℝ=>largeStepWork χ (⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩ : PhysicalStep N)
  let cap := p*D*(N:ℝ)^(-γr)+p*D*(N:ℝ)^(-γb)+p*D*(N:ℝ)^(-γs)+
      Cs*L^Ks*r+Ccenter*Cs*p*D*r+2*Cs*L^Ks*p*D*(N:ℝ)^(-γc)
  have hstop0 : 0≤stopTime δ σ T B f Z := (stopTime_facts δ σ T pad Cdata cdata B hδ hδ' hσ (by linarith) hB hf N (by omega)).2.1 Z |>.1
  have hCan0 (u : ℝ) (hu : u∈times) (hstopu : u≤stopTime δ σ T B f Z) := hCanZ Z hZ.1.1 u hu hstopu
  have hPa0 : |Pa 0|≤p*(N:ℝ)^(-γc) := (hCan0 0 (Finset.mem_insert_self _ _) hstop0).2.1
  have hPat : |Pa t|≤p*(N:ℝ)^(-γc) :=
    (hCan0 t (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ ht))) hstop).2.1
  have hChoose (ab : ℝ × ℝ) (hab : ab∈shortIntervals tuning N t) :
      ∃ S : Finset (Fin N), let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
      S⊆canon ab.1 (particleFlow δ σ ab.1 Z) ∧ S⊆canon ab.2 (particleFlow δ σ ab.2 Z) ∧
      GeometricStepOutput s S Cs Ks ∧
      (∀ back,(∑ i∈S,((maxStepError s back i)^2+stepRemainder s back i))≤Cs*L^Ks*D ∧
        stepAbsoluteError χ s S back≤Cs*L^Ks*r) ∧
      |restartEndpointError χ s S|≤p*D*(N:ℝ)^(-γs) := by
    obtain ⟨hmem,haM,hbM⟩ := (hLength t ht).2 ab hab
    have hFacts := (shortIntervals_facts tuning htuning N (by omega) t ((htimes t ht).1)).1 ab hab
    have hsB := hFacts.2.2.1.trans hstop
    have hsA := hFacts.2.1.trans hsB
    exact hRTZ Z hZ.1.2 ab hmem hsB
      (canon ab.1 (particleFlow δ σ ab.1 Z)) (canon ab.2 (particleFlow δ σ ab.2 Z))
      (hCan0 ab.1 haM hsA).1 (hCan0 ab.2 hbM hsB).1
  have hStep (ab : ℝ×ℝ) (hab : ab∈shortIntervals tuning N t) :
      |(∫ u in Icc ab.1 ab.2,F u)-large ab-(Pa ab.1-Pa ab.2)|≤cap := by
    obtain ⟨hmem,haM,hbM⟩ := (hLength t ht).2 ab hab
    obtain ⟨ha,hb,hlen⟩ := hStepValid ab hmem
    have hFacts := (shortIntervals_facts tuning htuning N (by omega) t ((htimes t ht).1)).1 ab hab
    have hsB := hFacts.2.2.1.trans hstop
    have hsA := hFacts.2.1.trans hsB
    let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
    have hsValid : s.Valid T pad Cdata cdata := ⟨hN2,hδ,hδ',hσ,hσ',htuning,hf,hφ,hGs0 hZ.1.2,ha,hb,hlen⟩
    obtain ⟨S,hSa,hSb,hGeom,hErr,hEnd⟩ := hChoose ab hab
    let J := charge N*(∑ i∈S,∑ j∈S.filter (fun j=>i < j),
      ∫ u in Icc s.a s.b,centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j))
    let Pₐ := pairSum S (P s.a) (physical s s.a)
    let Pᵦ := pairSum S (P s.b) (physical s s.b)
    let BI := ∫ u in s.a..s.b,pairSum S (primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) u) (refStep s false u)
    have hPart := step_score_partition T pad Cdata cdata χ hχ s hsValid S Cs Ks hGeom
    have hI := hId N (by omega) hN2 s hsValid rfl rfl S
    have hRem' := hRemZ Z hZ.2.2 ab hmem hsB S hGeom
    have hBI := hBZ Z hZ.2.1 ab hmem hsB S hGeom.2.1
    have hRbound := hGeom.1
    have hℓ : s.b-s.a≤D := hlen.trans ((mul_le_of_le_one_left (mul_nonneg htuning.1.le hD.le) htuning.2.2.2.1).trans (mul_le_of_le_one_left hD.le htuning.2.1))
    have hcent := large_centring_error T pad Cdata cdata χ hχ s hsValid (Ccenter*r) (by unfold r radiusR;positivity)
      (hCenter f hf N (by omega) hN2)
    have hcent' : |largeCentredStepWork χ s-large ab|≤Ccenter*Cs*p*D*r := by
      have h := mul_le_mul hRbound hℓ (sub_nonneg.mpr hb.1) (by positivity : 0≤Cs*p)
      calc |largeCentredStepWork χ s-large ab| ≤ Ccenter*r* (largeLabels s.tuning (physical s) s.a s.b).card * (s.b-s.a) := hcent
        _ = (Ccenter*r)*((largeLabels s.tuning (physical s) s.a s.b).card*(s.b-s.a)) := by ring
        _ ≤ (Ccenter*r)*(Cs*p*D) := mul_le_mul_of_nonneg_left h (mul_nonneg hCcenter.le hr)
        _ = _ := by ring
    have hBound (u : ℝ) (hu : u∈times) (hstopu : u≤stopTime δ σ T B f Z)
        (hS : S⊆canon u (particleFlow δ σ u Z)) : |pairSum S (P u) (particleFlow δ σ u Z)-Pa u|≤Cs*L^Ks*p*D*(N:ℝ)^(-γc) := by
      let A := canon u (particleFlow δ σ u Z)
      let X := particleFlow δ σ u Z
      have huT := hTimeValid hf.T_pos.le u hu
      have hrow := (hCan0 u hu hstopu).2.2
      let crude := Cpr*L*charge N/coreRadius δ N
      have hcrude (z z' : Phase) : |P u z z'|≤crude := by
        have h := hCrude N (by omega) hN2 f hf φ hφ u huT z z'
        exact (le_add_of_nonneg_right (show 0≤avgTau δ N*|primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) u z z'| by unfold avgTau;positivity)).trans h
      have hrow' (i : Fin N) : (∑ j∈A.filter (fun j=>j≠i),|P u (X i) (X j)|)≤D*(N:ℝ)^(-γc) :=
        (Finset.sum_le_sum fun j _=>le_add_of_nonneg_right (show 0≤avgTau δ N*|primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) u (X i) (X j)| by unfold avgTau;positivity)).trans (hrow i)
      have hRm : ((A\S).card:ℝ)+((S\A).card:ℝ)≤Cs*L^Ks*p := by
        have he : S\A=∅ := Finset.sdiff_eq_empty_iff_subset.mpr hS
        rw [he,Finset.card_empty,Nat.cast_zero,add_zero,Finset.card_sdiff_of_subset hS]
        exact (show ((A.card-S.card:ℕ):ℝ)≤((N-S.card:ℕ):ℝ) by exact_mod_cast Nat.sub_le_sub_right (by simpa using A.card_le_univ : A.card≤N) S.card).trans hGeom.2.1
      have hsym : ∀ z z',P u z z'=P u z' z := by
        have hodd (x : Pos) : nearForce χ δ σ N (-x)=-nearForce χ δ σ N x := by unfold nearForce radialForce;rw [norm_neg,coreForce_odd,smul_neg]
        intro z z';unfold P primitiveP;congr 1
        refine setIntegral_congr_fun measurableSet_Icc fun v _=>?_
        rw [centredScore_symm_any (T:=T) (pad:=pad) (C:=Cdata) (c:=cdata) hodd]
      have hh := pairSum_list_delta (P u) X S A hsym (D*(N:ℝ)^(-γc)) crude (Cs*L^Ks*p)
        (by positivity) (by unfold crude charge coreRadius; positivity) hrow' hcrude hRm
      rw [Finset.sdiff_eq_empty_iff_subset.mpr hS,Finset.card_empty,Nat.cast_zero,zero_pow (by norm_num),zero_mul,add_zero] at hh
      exact hh.trans_eq (by ring)
    have hPa := hBound ab.1 haM hsA hSa
    have hPb := hBound ab.2 hbM hsB hSb
    have hI' : |J-(Pₐ-Pᵦ+BI)|≤Cs*L^Ks*r+p*D*(N:ℝ)^(-γs) := hI.trans (add_le_add (hErr false).2 hEnd)
    have hPart' : (∫ u in Icc ab.1 ab.2,F u)=J+largeCentredStepWork χ s+remainingStepWork χ s S := hPart
    have hBI' : |BI|≤p*D*(N:ℝ)^(-γb) := hBI.trans_eq (by ring)
    have hRem'' : |remainingStepWork χ s S|≤p*D*(N:ℝ)^(-γr) := hRem'.trans_eq (by ring)
    have halg := inner_step_algebra _ _ _ Pₐ Pᵦ BI (Pa ab.1) (Pa ab.2) _ _ _ _ _ _ _ _
      hPart' hI' hBI' hPa hPb hcent' hRem''
    exact halg.trans_eq (by unfold cap;ring)
  have hFc : ContinuousOn F (Icc 0 t) := by
    unfold F scoreSum pairSum
    apply continuousOn_const.mul
    apply continuousOn_finsetSum _
    intro i _
    apply continuousOn_finsetSum _
    intro j _
    have h := near_score_continuousOn δ σ T pad Cdata cdata χ hχ hδ hσ (by linarith) N (by omega) f hf
    have hX (i : Fin N) : Continuous (fun u=>particleFlow δ σ u Z i) :=
      (continuous_apply i).comp (particleFlow_cont_all δ σ Z)
    exact pair_observable_along (Icc 0 T) (centredScore f (nearForce χ δ σ N)) h
      (fun u=>particleFlow δ σ u Z i) (fun u=>particleFlow δ σ u Z j)
      (hX i).continuousOn (hX j).continuousOn (fun u hu=>⟨hu.1,hu.2.trans (htimes t ht).2⟩)
  have hFi : IntegrableOn F (Icc 0 t) volume := hFc.integrableOn_Icc
  refine ⟨?_,hFi,?_⟩
  · intro ab hab
    obtain ⟨S,_,_,hGeom,_,_⟩ := hChoose ab hab
    exact hGeom.1.trans (mul_le_mul_of_nonneg_right hCn hp)
  · have hh := telescope_step_errors tuning htuning N (by omega) t ((htimes t ht).1) F hFi large Pa cap (p*(N:ℝ)^(-γc)) hPa0 hPat hStep
    have hcap : 0≤cap := by unfold cap;positivity
    have hlen := mul_le_mul_of_nonneg_right (hLength t ht).1 hcap
    have hh' := hh.trans (add_le_add hlen le_rfl)
    exact hh'.trans (by rw [← mul_assoc]; exact hArith N (by omega) hN2)

end RepulsiveChaos.RestartRest
