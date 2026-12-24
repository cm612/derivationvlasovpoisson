module
public import RepulsiveChaos.Step.Rest.ExteriorSquareTest
public import RepulsiveChaos.Step.Rest.GeometricStepAssembly
public import RepulsiveChaos.Step.Rest.ReferenceJointStepTransfer
public import RepulsiveChaos.Step.Rest.IntegratedRowSelection

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

set_option maxHeartbeats 400000 in
/-- SC1 on both physical and reference arrays. This uses the actual
time-dependent bad event and small exceptional-length bounds, not a
time-grid approximation to the force rows. -/
theorem exterior_rows_test (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (B : ℝ) (hB : 0 < B) (meshPower : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ K N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower → StepData tuning T N steps →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
          let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
          ∀ back : Bool, ∀ Y ∈ ({physical s, refStep s back} : Set (ℝ → Config N)),
            (∫ t in Icc s.a s.b, ∑ i, ‖exteriorStepRow χ δ σ (stepSide tuning N) f t (Y t) Finset.univ i‖^2) ≤
              C*logScale N^K*N*(spacingD N)^3 := by
  let conf := B+4
  have hconf : 0<conf := by dsimp [conf];positivity
  have hσ1 : σ<1 := by linarith
  obtain ⟨Ct,hCt,K,Nt,hTest⟩ := exterior_step_test δ σ T pad Cdata cdata conf tuning.c₀ χ hχ
    hδ hδ' hσ hσ' hconf ht.1
  obtain ⟨Cg,cg,hCg,hcg,Ng,hTr⟩ := transferred_tests δ σ T pad Cdata cdata B conf 0
    hδ hδ' hσ hσ1 hB (by dsimp [conf];linarith)
  obtain ⟨Nr,hRef⟩ := reference_step_joint_bad_time_transfer δ σ T pad Cdata cdata B
    hδ hδ' hσ hσ1 hB tuning ht meshPower
  obtain ⟨Na,hNa⟩ := stop_grid_absorb δ hδ' 5
  obtain ⟨Nc,hNc⟩ := exists_nat_ge Cdata
  let C := max (Cg+2) (Ct+4)
  let c := min cg 1
  have hC : 0<C := (show 0<Cg+2 by linarith).trans_le (le_max_left _ _)
  have hc : 0<c := lt_min hcg zero_lt_one
  refine ⟨C,c,hC,hc,K,max Nt (max Ng (max Nr (max Na Nc))),?_⟩
  intro f hf φ hφ N hN hN2 steps hcard hdata
  have hNt : Nt≤N := by omega
  have hNg' : Ng≤N := by omega
  have hNr : Nr≤N := by omega
  have hNa' : Na≤N := by omega
  have hNc' : Nc≤N := by omega
  have hCd : Cdata≤N := hNc.trans (by exact_mod_cast hNc')
  have hN1 : 1≤N := by omega
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let p := likelihoodScale δ N
  let L := logScale N
  let D := spacingD N
  let d := stepSide tuning N
  let M := Ct*L^K*N*D^2
  have hD : 0<D := spacingD_pos (by omega)
  have hL : 1≤L := step_logScale_one_le hN2
  have hL0 : 0≤L := by linarith
  have hp : 0≤p := by unfold p likelihoodScale;positivity
  have hM : 0≤M := by unfold M;positivity
  let A : Set (ℝ × Config N) := {q | M<exteriorSquare χ δ σ d T f q.1 q.2}
  have hQc := exteriorSquare_continuous (δ:=δ) hf hN1 hσ hσ1 χ hχ d
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hQc.measurable
  have hprob (t : ℝ) (ht' : t∈Icc 0 T) :
      productLaw f t N {Z | (t,Z)∈A}≤ENNReal.ofReal (Real.exp (-conf*p)) := by
    obtain ⟨G,hG,hTest'⟩ := hTest f hf N hNt hN2 t ht' Finset.univ
    have hsub : {Z | (t,Z)∈A}⊆Gᶜ := by
      intro Z hZ hZG
      have h := (hTest' Z hZG).2.1
      have hh : exteriorSquare χ δ σ d T f t Z≤M := by
        unfold exteriorSquare d stepSide M L D
        rw [tpClamp_of_mem ht']
        exact h
      exact (not_lt_of_ge hh) hZ
    exact (measure_mono hsub).trans (by simpa using hG.2)
  obtain ⟨Gp,hGp,hPhys⟩ := hTr f hf N hNg' hN2 ∅ (by simp) (by simp) A hAm hprob
  obtain ⟨Gr,hGr,hRef'⟩ := hRef f hf φ hφ N hNr hN2 steps hcard hdata A hAm hprob
  have hG := sampleGood_inter_sum δ cg 1 Cg 2 (productLaw f 0 N) Gp Gr hp hCg.le (by norm_num) hGp hGr
  have hG' := sampleGood_inter_goodInitial hN1 hσ hσ1 hf hG
  refine ⟨(Gp∩Gr)∩goodInitial δ σ,⟨hG'.1,hG'.2.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))⟩,inter_subset_right,?_⟩
  intro Z hZ ab hab hstop s back Y hY
  obtain ⟨ha,hb,hlen⟩ := hdata ab hab
  have hs : s.Valid T pad Cdata cdata := ⟨hN2,hδ,hδ',hσ,hσ',ht,hf,hφ,hZ.2,ha,hb,hlen⟩
  have hlen' := step_length_le_spacing T pad Cdata cdata s hs
  change Y∈({physical s,refStep s back}:Set (ℝ → Config N)) at hY
  have hY' : Y=physical s ∨ Y=refStep s back := by simpa using hY
  have hcont : ContinuousOn Y (Icc ab.1 ab.2) := by
    rcases hY' with rfl|rfl
    · exact (particleFlow_cont_all δ σ Z).continuousOn
    · exact continuousOn_pi.mpr fun i => refStep_continuousOn s hf.pad_pos hφ.1 ha hb back i
  let E := {t∈Icc ab.1 ab.2 | (t,Y t)∈A}
  have hvol : volume E≤ENNReal.ofReal (Real.exp (-p)) := by
    rcases hY' with rfl|rfl
    · refine (measure_mono (fun t h => ?_)).trans (hPhys Z hZ.1.1).2
      exact ⟨⟨ha.1.trans h.1.1,h.1.2.trans hstop⟩,h.2⟩
    · exact hRef' Z hZ.1.2 ab hab hstop back
  let Q := fun t => exteriorSquare χ δ σ d T f t (Y t)
  have hPair : ContinuousOn (fun t : ℝ => (t,Y t)) (Icc ab.1 ab.2) := continuousOn_id.prodMk hcont
  have hQ : ContinuousOn Q (Icc ab.1 ab.2) :=
    Continuous.comp_continuousOn' (g := fun q : ℝ × Config N => exteriorSquare χ δ σ d T f q.1 q.2)
      (f := fun t : ℝ => (t,Y t)) hQc hPair
  have hEm : MeasurableSet E := by
    have hclosed : IsClosed (Icc ab.1 ab.2 ∩ Q ⁻¹' Iic M) :=
      hQ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have he : E = Icc ab.1 ab.2 \ (Icc ab.1 ab.2 ∩ Q ⁻¹' Iic M) := by
      ext t
      change (t ∈ Icc ab.1 ab.2 ∧ M<Q t) ↔ (t ∈ Icc ab.1 ab.2 ∧ ¬(t ∈ Icc ab.1 ab.2 ∧ Q t≤M))
      rw [not_and_or,not_le]
      tauto
    rw [he]
    exact isClosed_Icc.measurableSet.diff hclosed.measurableSet
  have hgood (t : ℝ) (ht : t∈Icc ab.1 ab.2) (hn : t∉E) : Q t≤M :=
    le_of_not_gt fun h => hn ⟨ht,h⟩
  have hall (t : ℝ) (ht : t∈Icc ab.1 ab.2) : Q t≤M+4*(N:ℝ)^5 :=
    (exteriorSquare_cap hf hN2 hδ hσ hσ1 χ hχ d t (Y t) hCd).trans (le_add_of_nonneg_left hM)
  have hvol' : volume (Icc ab.1 ab.2∩E)≤ENNReal.ofReal (Real.exp (-p)) := (measure_mono inter_subset_right).trans hvol
  have hi := exceptional_integral_bound_on ab.1 ab.2 hb.1 Q hQ E hEm M (4*(N:ℝ)^5)
    (Real.exp (-p)) (by positivity) (Real.exp_pos _).le hvol' hgood hall
  rw [intervalIntegral.integral_of_le hb.1,← integral_Icc_eq_integral_Ioc] at hi
  have he : (∫ t in Icc ab.1 ab.2,∑ i,‖exteriorStepRow χ δ σ d f t (Y t) Finset.univ i‖^2) =
      ∫ t in Icc ab.1 ab.2,Q t := by
    apply setIntegral_congr_fun isClosed_Icc.measurableSet
    intro t ht'; dsimp [Q,exteriorSquare]
    rw [tpClamp_of_mem ⟨ha.1.trans ht'.1,ht'.2.trans hb.2⟩]
  have hND : (N:ℝ)*D^3=1 := by unfold D spacingD;rw [← Real.rpow_mul_natCast hn.le,show (-1/3:ℝ)*(3:ℕ)= -1 by norm_num,Real.rpow_neg_one,mul_inv_cancel₀ hn.ne']
  change (∫ t in Icc ab.1 ab.2,∑ i,‖exteriorStepRow χ δ σ d f t (Y t) Finset.univ i‖^2)≤C*L^K*N*D^3
  rw [he]
  refine hi.trans ?_
  have hlenD : ab.2-ab.1≤D := hlen'
  have hpoly : 4*(N:ℝ)^5*Real.exp (-p)≤4 := by nlinarith only [hNa N hNa']
  have hmain : M*(ab.2-ab.1)≤Ct*L^K := by
    refine (mul_le_mul_of_nonneg_left hlenD hM).trans_eq ?_
    calc
      M*D = Ct*L^K*((N:ℝ)*D^3) := by unfold M;ring
      _ = Ct*L^K := by rw [hND,mul_one]
  have hC' : Ct+4≤C := le_max_right _ _
  have hLK : 1≤L^K := one_le_pow₀ hL
  rw [show C*L^K*(N:ℝ)*D^3=C*L^K by calc
    _ = C*L^K*((N:ℝ)*D^3) := by ring
    _ = _ := by rw [hND,mul_one]]
  nlinarith only [hmain,hpoly,hLK,mul_le_mul_of_nonneg_right hC' (show 0≤L^K by positivity)]

end RepulsiveChaos.StepRest
