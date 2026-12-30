module

public import RieszChaos.ProofsB.Dense.PerturbFamilyWithPhaseJets
public import RieszChaos.ProofsB.Dense.PhysicalScoreCaps
public import RieszChaos.ProofsB.Dense.ProfilePicardInput

/-! # Quantitative physical caps for all compatible smooth data -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff

set_option maxHeartbeats 1600000 in
/-- Uniform phase and time score caps use the phase-only jets of the
actual Picard limit with no active parameters. The canonically supplied
smooth solution agrees on its physical interval. -/
theorem dense_canonical_physical_caps (A : ℝ) (hA : 0 ≤ A) :
    ∃ τ K B S L E : ℝ,0 < τ ∧ 0 < K ∧ 0 < B ∧ 0 ≤ S ∧ 0 ≤ L ∧ 0 ≤ E ∧
      ∀ {T : ℝ},0 < T → T ≤ τ → ∀ (X : CbSmoothProfile→FixedDatumRaw),
      (∀ v∈profileOA A,IsSmoothFixedDatum T (X v)) →
      (∀ v∈profileOA A,fixedDatumInitial (X v)=normalizedExpDensity v) →
      ∀ v∈profileOA A,
        let f := fixedDatumProfile (X v)
        (∀ t∈fixedTimeInterval T,∀ x,
          |spatialDensity f t x| ≤ K ∧ ‖rieszField 2 f t x‖ ≤ K ∧
          ‖fderiv ℝ (rieszField 2 f t) x‖ ≤ K) ∧
        (∀ t∈fixedTimeInterval T,∀ z,‖velocityScore f t z‖ ≤ B) ∧
        (∀ t∈fixedTimeInterval T,∀ z w,‖velocityScore f t z-velocityScore f t w‖ ≤ S*phaseDist z w) ∧
        (∀ t∈fixedTimeInterval T,t ≤ 1 → ∀ z w,
          ‖velocityScore f t z-velocityScore f 0 w‖ ≤ L*‖z-w‖+E*(1+‖z‖)*t) := by
  let C := densePicardBounds A
  obtain ⟨τ,K,hτ,hK,H⟩ := dense_perturb_family_with_phase_jets 6 C
  obtain ⟨C₀,P,hC₀,hP,H'⟩ := H 1 le_rfl
  let L := 7+3*C 2
  let B₀ := 3+3*C 1
  have hB₀ : 0 < B₀ := by dsimp [B₀,C,densePicardBounds]; positivity
  have hL : 0 ≤ L := by dsimp [L,C,densePicardBounds]; positivity
  let S := L*(P^2)^2+B₀*P^2
  let E := L*(1+K)+B₀*(1+K)*Real.exp (1+K)
  refine ⟨τ,K,B₀*P,S,L,E,hτ,hK,by positivity,by dsimp [S]; positivity,hL,by dsimp [E]; positivity,?_⟩
  intro T hT hTτ X hData hInit v hv
  dsimp only
  have hv' : v∈profileOA (A+1) := (show cbNorm16 v < A from hv).trans (by linarith)
  let η : ParameterSpace 0 := 0
  let a := (2:ℝ)^(-(31:ℝ))
  let b := densePicardBackground v
  let e : Fin 0→Phase→ℝ := fun _ _=>0
  have hη : η∈doubledParameterBox a 0 := fun i=>Fin.elim0 i
  have hi := dense_picard_input hA hv'
  have hg := dense_picard_initial v η
  obtain ⟨f,φ,hf,_,hφPhase⟩ := H' 2 0 a b e hi
  obtain ⟨h₀,hC,hφ,htr,hpos,hmass,hGc,hGd,hDG,hfield⟩ := hf η hη
  let F := CoulombCutoff.vlasovField (selfField 1 (f η))
  have hFlow : CoulombCutoff.IsTimeDepFlow F (φ η) := (CoulombCutoff.isVlasovCharacteristic_iff 1 _ _).mp hφ
  have hFc : Continuous (Function.uncurry F) := by
    have hh := hGc.comp (show Continuous (fun p : ℝ×Phase=>(p.1,p.2.1)) by fun_prop)
    unfold F CoulombCutoff.vlasovField Function.uncurry
    exact continuous_snd.snd.prodMk hh
  let K' : NNReal := ⟨K,hK.le⟩
  have hLip (t : ℝ) : LipschitzWith K' (selfField 1 (f η) t) := by
    apply lipschitzWith_of_nnNorm_fderiv_le (hGd t)
    intro x
    rw [←NNReal.coe_le_coe,coe_nnNorm,← w1_riesz_coulomb_field]
    change ‖fderiv ℝ (rieszField 2 (f η) t) x‖ ≤ K
    simpa only [mul_one] using (hfield t x).2.2
  have hFrame : DenseShortFrame 2 T (f η) (φ η) := by
    apply dense_short_frame_of_clamped_flow hFc (CoulombCutoff.lipschitzWith_vlasovField hLip) hFlow
    intro t _ z
    unfold F CoulombCutoff.vlasovField RieszChaos.vlasovField
    rw [w1_riesz_coulomb_field]
    rfl
  have hsub : fixedTimeInterval T⊆fixedTimeInterval (τ/1) :=
    Icc_subset_Icc_right (by simpa only [div_one] using hTτ)
  have hEq := dense_profile_agrees (hData v hv) hv (hInit v hv)
    (dense_classical_restrict hC hT (by simpa only [div_one] using hTτ)) hFrame
    (fun t ht z=>(htr t (hsub ht) z).trans (congrFun hg _))
    (fun t _=>hpos t) (fun t _=>hmass t) hK.le hK.le
    (fun t _ x=>(hfield t x).1) (fun t _ x=>(hfield t x).2.1)
  have hCaps := dense_physical_score_caps hT hK.le hL hB₀.le hP
    (w1PerturbDatum 1 b e η) (f η) (φ η) ((w1_perturb_contDiff hi η 1).differentiable (by norm_num))
    (w1_perturb_initial_mass hi η hη 1).2.1 h₀ hφ
    (fun t ht=>htr t (hsub ht)) hGc hGd hDG (fun t x=>(hfield t x).2.1)
    (fun t x=>by simpa only [mul_one] using (hfield t x).2.2)
    (fun z=>by norm_num [B₀,C] at ⊢; simpa only [show (2:ℝ)+|1|=3 by norm_num] using (w1_perturb_log_bounds hi η hη 1 z).1)
    (fun z w=>by norm_num [L,C] at ⊢; simpa only [show (6:ℝ)+1^2=7 by norm_num] using w1_perturb_log_gradient_lipschitz hi η hη 1 z w)
    (fun t ht=>hφPhase t (hsub ht) η hη)
  have hsEq (t : ℝ) (ht : t∈fixedTimeInterval T) : velocityScore (f η) t=velocityScore (fixedDatumProfile (X v)) t := by
    unfold velocityScore
    simp only [hEq t ht]
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht x
    have hrho : spatialDensity (f η) t=spatialDensity (fixedDatumProfile (X v)) t := by
      unfold spatialDensity
      simp only [hEq t ht]
    have he : rieszField 2 (f η) t=rieszField 2 (fixedDatumProfile (X v)) t := by
      unfold rieszField
      simp only [hrho]
    rw [← hrho,← he]
    simpa only [mul_one] using hfield t x
  · intro t ht z
    rw [← hsEq t ht]
    exact hCaps.1 t ht z
  · intro t ht z w
    rw [← hsEq t ht]
    exact hCaps.2.1 t ht z w
  · intro t ht ht₁ z w
    rw [← hsEq t ht,← hsEq 0 ⟨le_rfl,hT.le⟩]
    exact hCaps.2.2 t ht ht₁ z w

end RieszChaos.ProofsB
