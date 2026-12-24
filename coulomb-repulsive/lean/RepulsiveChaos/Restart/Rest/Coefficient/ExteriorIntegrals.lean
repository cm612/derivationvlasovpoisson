module
public import RepulsiveChaos.Restart.Rest.Coefficient.ExteriorObservables

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

set_option maxHeartbeats 800000 in
/-- Fixed source class: turn the instantaneous exterior row tests into
integrated reference-path tests under the exact right-endpoint product law.
Bad times are bounded by joint Fubini and a polynomial absolute cap. -/
theorem reference_exterior_integrals (δ σ T pad Cd cd a₀ : ℝ) (tuning : StepTuning) (ht : tuning.Valid)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0<δ) (hδ' : δ≤1/100) (hσ : 0<σ) (hσ' : σ<δ/2) (ha₀ : 0<a₀) :
    ∃ C : ℝ,0<C ∧ ∃ K N₀ : ℕ,∀ N≥N₀,2≤N →
      ∀ f,RepulsiveData T pad Cd cd f → ∀ φ,TransportsReference T pad f φ →
      ∀ a b : ℝ,a∈Icc 0 T → b∈Icc a T → b-a≤stepLength tuning N → ∀ J : Finset (Fin N),
      ∃ G : Set (Config N),SampleGood δ a₀ 1 (productLaw f b N) G ∧ ∀ Z∈G,
        let R := fun t i => exteriorStepRow χ δ σ (stepSide tuning N) f t (fun j => φ t b (Z j)) J i
        (∀ i, (∫ t in Icc a b,‖R t i‖)≤C*logScale N^K*likelihoodScale δ N*(spacingD N)^2) ∧
        (∑ i,(∫ t in Icc a b,‖R t i‖)^2)≤C*logScale N^K*spacingD N := by
  let conf := a₀+2
  have hconf : 0<conf := by dsimp [conf];linarith
  obtain ⟨Ct,hCt,K,Nt,hTest⟩ := exterior_step_test δ σ T pad Cd cd conf tuning.c₀ χ hχ hδ hδ' hσ hσ' hconf ht.1
  obtain ⟨Na,hNa⟩ := stop_grid_absorb δ hδ' 6
  obtain ⟨Nc,hNc⟩ := exists_nat_ge Cd
  let C := Ct+20
  refine ⟨C,by unfold C;linarith,K,max Nt (max Na Nc),?_⟩
  intro N hN hN2 f hf φ hφ a b ha hb hlen J
  have hN1 : 1≤N := by omega
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn2 : (2:ℝ)≤N := by exact_mod_cast hN2
  have hCd : Cd≤N := hNc.trans (by exact_mod_cast (show Nc≤N by omega))
  let d := stepSide tuning N
  let D := spacingD N
  let L := logScale N
  let p := likelihoodScale δ N
  have hd : 0<d := mul_pos ht.1 (spacingD_pos (by omega))
  have hD : 0<D := spacingD_pos (by omega)
  have hD1 : D≤1 := spacingD_le_one N (by omega)
  have hL : 1≤L := StepRest.step_logScale_one_le hN2
  have hp : 1≤p := by unfold p likelihoodScale;exact Real.one_le_rpow (by exact_mod_cast hN1) (by linarith)
  have hlenD : b-a≤D := hlen.trans ((mul_le_of_le_one_left hd.le ht.2.2.2.1).trans (mul_le_of_le_one_left hD.le ht.2.1))
  have hb' : b∈Icc 0 T := ⟨ha.1.trans hb.1,hb.2⟩
  have hσ1 : σ<1 := by linarith
  let row := fun (q : ℝ × Config N) i => exteriorStepRow χ δ σ d f (tpClamp T q.1) q.2 J i
  let S := fun q : ℝ × Config N => ∑ i,‖row q i‖^2
  have hrowc (i : Fin N) : Continuous (fun q : ℝ × Config N => row q i) :=
    exteriorRow_continuousJ hf hN1 hσ hσ1 χ hχ d J i
  have hSc : Continuous S := continuous_finsetSum _ fun i _ => (hrowc i).norm.pow 2
  let M := Ct*L^K*p*D
  let Q := Ct*L^K*N*D^2
  let Bad : Set (ℝ × Config N) := {q | (∃ i,M<‖row q i‖) ∨ Q<S q}
  have hBad : MeasurableSet Bad := by
    have he : Bad=(⋃ i : Fin N,{q : ℝ × Config N | M<‖row q i‖})∪{q | Q<S q} := by ext q;simp [Bad]
    rw [he]
    exact (MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (hrowc i).norm.measurable).union
      (measurableSet_lt measurable_const hSc.measurable)
  have hprob (u : ℝ) (hu : u∈Icc 0 T) :
      productLaw f u N {Z | (u,Z)∈Bad}≤ENNReal.ofReal (Real.exp (-conf*p)) := by
    obtain ⟨G,hG,h⟩ := hTest f hf N (by omega) hN2 u hu J
    have hsub : {Z | (u,Z)∈Bad}⊆Gᶜ := by
      intro Z hZ hZG
      obtain ⟨hi,hQ,-⟩ := h Z hZG
      rcases hZ with ⟨i,hi'⟩|hq
      · exact (not_lt_of_ge (by simpa [row,M,L,p,D,d,stepSide,tpClamp_of_mem hu] using hi i)) hi'
      · exact (not_lt_of_ge (by simpa [S,row,Q,L,D,d,stepSide,tpClamp_of_mem hu] using hQ)) hq
    exact (measure_mono hsub).trans (by simpa only [one_mul] using hG.2)
  obtain ⟨hlenm,hprob'⟩ := StepRest.referenceJointBadLength_test hf hφ N a b b conf p ha hb hb' Bad hBad hprob
  let G : Set (Config N) := {Z | StepRest.referenceJointBadLength φ T b a b Bad Z≤ENNReal.ofReal (Real.exp (-p))}
  refine ⟨G,⟨measurableSet_le hlenm measurable_const,?_⟩,?_⟩
  · have he : Gᶜ={Z | ENNReal.ofReal (Real.exp (-p))<StepRest.referenceJointBadLength φ T b a b Bad Z} := by ext Z;simp [G]
    rw [he]
    refine hprob'.trans (ENNReal.ofReal_le_ofReal ?_)
    have hE : Real.exp (-(conf-1)*p)≤Real.exp (-a₀*p) := Real.exp_le_exp.mpr (by dsimp [conf];nlinarith)
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (hlenD.trans hD1)).trans (by simpa only [one_mul] using hE)
  intro Z hZ
  let Y := fun t : ℝ => fun j : Fin N => φ (tpClamp T t) b (Z j)
  have hYc : Continuous Y := by
    apply continuous_pi
    intro j
    exact continuousOn_univ.mp (hφ.1.joint_continuous.comp
      (((tpClamp_continuous T).prodMk (continuous_const.prodMk continuous_const))).continuousOn
      (fun _ _=>⟨stop_padded hf (tpClamp_mem hf.T_pos.le _),stop_padded hf hb',mem_univ _⟩))
  let F := fun t : ℝ => (t,Y t)
  have hF : Continuous F := continuous_id.prodMk hYc
  let R := fun t i => row (F t) i
  have hRc (i : Fin N) : Continuous (fun t => R t i) := (hrowc i).comp hF
  let E := {u∈Icc a b | F u∈Bad}
  have hEm : MeasurableSet E := isClosed_Icc.measurableSet.inter (hF.measurable hBad)
  have hvol : volume E≤ENNReal.ofReal (Real.exp (-p)) := hZ
  have hvol' : volume (Icc a b∩E)≤ENNReal.ofReal (Real.exp (-p)) := (measure_mono inter_subset_right).trans hvol
  have hcap (u : ℝ) (i : Fin N) : ‖R u i‖≤3*(N:ℝ)^2 := by
    have h := exteriorRow_capJ hf hN2 hδ hσ hσ1 χ hχ d _ (tpClamp_mem hf.T_pos.le u) (Y u) J i
    exact h.trans (by nlinarith)
  have hScap (u : ℝ) : S (F u)≤9*(N:ℝ)^5 := by
    unfold S
    refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcap u i) 2).trans_eq ?_
    simp [Finset.sum_const,nsmul_eq_mul];ring
  have hgood (u : ℝ) (hu : u∈Icc a b) (he : u∉E) :
      (∀ i,‖R u i‖≤M) ∧ S (F u)≤Q := by
    constructor
    · intro i;exact le_of_not_gt fun h=>he ⟨hu,Or.inl ⟨i,h⟩⟩
    · exact le_of_not_gt fun h=>he ⟨hu,Or.inr h⟩
  have hM : 0≤M := by unfold M;positivity
  have hQ : 0≤Q := by unfold Q;positivity
  have hpoly := hNa N (by omega)
  have hNprod : (N:ℝ)^6*Real.exp (-p)≤1 := hpoly
  have hpoly1 : (N:ℝ)^2*Real.exp (-p)≤D^2 := by
    have h1 : (N:ℝ)^3*Real.exp (-p)≤1 := (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show 1≤(N:ℝ) by linarith) (by norm_num : 3≤6)) (Real.exp_pos _).le).trans hNprod
    have h2 : (N:ℝ)^2*Real.exp (-p)≤(N:ℝ)⁻¹ := by rw [← one_div,le_div_iff₀ hn];nlinarith only [h1]
    refine h2.trans ?_
    unfold D spacingD
    rw [← Real.rpow_neg_one,← Real.rpow_mul_natCast hn.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hpoly2 : (N:ℝ)^5*Real.exp (-p)≤1 := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (show 1≤(N:ℝ) by linarith) (by norm_num : 5≤6)) (Real.exp_pos _).le).trans hNprod
  have hrowI (i : Fin N) : (∫ u in Icc a b,‖R u i‖)≤C*L^K*p*D^2 := by
    have hi := StepRest.exceptional_integral_bound_on a b hb.1 (fun u => ‖R u i‖) (hRc i).norm.continuousOn E hEm M
      (3*(N:ℝ)^2) (Real.exp (-p)) (by positivity) (Real.exp_pos _).le hvol'
      (fun u hu hn => (hgood u hu hn).1 i) (fun u _ => (hcap u i).trans (le_add_of_nonneg_left hM))
    rw [intervalIntegral.integral_of_le hb.1,← integral_Icc_eq_integral_Ioc] at hi
    refine hi.trans ?_
    have h := mul_le_mul_of_nonneg_left hlenD hM
    have hLp : 1≤L^K*p := by nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n:=K)) (show 0≤p by linarith)]
    unfold M C
    nlinarith only [h,hpoly1,mul_le_mul_of_nonneg_right hLp (sq_nonneg D)]
  have hsumI : (∫ u in Icc a b,S (F u))≤C*L^K := by
    have hi := StepRest.exceptional_integral_bound_on a b hb.1 (fun u => S (F u))
      (hSc.comp hF).continuousOn E hEm Q (9*(N:ℝ)^5) (Real.exp (-p)) (by positivity) (Real.exp_pos _).le hvol'
      (fun u hu hn => (hgood u hu hn).2) (fun u _ => (hScap u).trans (le_add_of_nonneg_left hQ))
    rw [intervalIntegral.integral_of_le hb.1,← integral_Icc_eq_integral_Ioc] at hi
    refine hi.trans ?_
    have hnD : (N:ℝ)*D^3=1 := by unfold D spacingD;rw [← Real.rpow_mul_natCast hn.le,show (-1/3:ℝ)*(3:ℕ)= -1 by norm_num,Real.rpow_neg_one,mul_inv_cancel₀ hn.ne']
    have h := (mul_le_mul_of_nonneg_left hlenD hQ).trans_eq (show Q*D=Ct*L^K by
      unfold Q
      rw [show Ct*L^K*(N:ℝ)*D^2*D=Ct*L^K*((N:ℝ)*D^3) by ring,hnD,mul_one])
    unfold C
    nlinarith only [h,hpoly2,one_le_pow₀ hL (n:=K)]
  have hsq : (∑ i,(∫ u in Icc a b,‖R u i‖)^2)≤C*L^K*D := by
    refine (Finset.sum_le_sum fun i _=>StepRest.integral_square_le_length a b hb.1 (fun u=>‖R u i‖)
      ((hRc i).norm.continuousOn.integrableOn_Icc) (((hRc i).norm.pow 2).continuousOn.integrableOn_Icc)).trans ?_
    rw [← Finset.mul_sum]
    have hI (i : Fin N) : IntegrableOn (fun u => ‖R u i‖^2) (Icc a b) := ((hRc i).norm.pow 2).continuousOn.integrableOn_Icc
    have he : (∑ i,(∫ u in Icc a b,‖R u i‖^2))=(∫ u in Icc a b,S (F u)) := by
      exact (integral_finsetSum (μ:=volume.restrict (Icc a b)) (f:=fun i u=>‖R u i‖^2)
        Finset.univ (fun i _=>hI i)).symm
    rw [he]
    change (b-a)*(∫ u in Icc a b,S (F u))≤_
    exact (mul_le_mul hlenD hsumI (integral_nonneg fun u=>Finset.sum_nonneg fun _ _=>sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hEq (u : ℝ) (hu : u∈Icc a b) (i : Fin N) :
      exteriorStepRow χ δ σ d f u (fun j=>φ u b (Z j)) J i=R u i := by
    have hu' : u∈Icc 0 T := ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩
    unfold R row F Y
    rw [tpClamp_of_mem hu']
  have hIntEq (i : Fin N) : (∫ u in Icc a b,‖exteriorStepRow χ δ σ d f u (fun j=>φ u b (Z j)) J i‖)=
      ∫ u in Icc a b,‖R u i‖ := setIntegral_congr_fun measurableSet_Icc fun u hu=>congrArg norm (hEq u hu i)
  refine ⟨fun i => (hIntEq i).le.trans (hrowI i),?_⟩
  change (∑ i,(∫ u in Icc a b,‖exteriorStepRow χ δ σ d f u (fun j=>φ u b (Z j)) J i‖)^2)≤_
  exact (Finset.sum_congr rfl (fun i _=>congrArg (fun x : ℝ=>x^2) (hIntEq i))).le.trans hsq

end RepulsiveChaos.RestartRest
