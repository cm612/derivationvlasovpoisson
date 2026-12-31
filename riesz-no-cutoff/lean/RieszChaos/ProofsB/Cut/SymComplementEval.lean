module
public import RieszChaos.ProofsB.Cut.SymMidTrial
public import RieszChaos.ProofsB.Mid.MidPhysicalComplement
public import RieszChaos.ProofsB.Mid.MidComplementReindex
public import RieszChaos.ProofsB.Mid.MidComplementForceSplit
public import RieszChaos.ProofsB.Mid.MidE2MarkedEval
public import RieszChaos.ProofsB.Mid.MidTripleNormScale
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory Finset Set
open scoped InnerProductSpace
noncomputable def cut_sym_complement_inner (D : CutTrial) (R : ℕ → ℝ) {N : ℕ}
    (sc : MidScales) (s : ℝ) (sourceJ : Bool) (X : Config N) : ℝ :=
  let p := cut_sym_p D R N (sc.r N) (sc.h N) s
  let G (i j : Phase) := midRieszCLM (midMarkedGradient p sourceJ i j)
  let A := n2A 2 D.g D.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s D.flow.Φ
  let I := midInnerForce 2 (sc.e N) (vlasovMeasure D.g s)
  ((N:ℝ)^2)⁻¹*midTripleSum (fun i j m=>∑ k∈univ \ {i,j,m},
    ⟪G ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-G (X i) (X j),I (if sourceJ then X j else X i) (X m)⟫_ℝ)

noncomputable def cut_sym_complement_outer (D : CutTrial) (R : ℕ → ℝ) {N : ℕ}
    (sc : MidScales) (s : ℝ) (sourceJ : Bool) (X : Config N) : ℝ :=
  let p := cut_sym_p D R N (sc.r N) (sc.h N) s
  let G (i j : Phase) := midRieszCLM (midMarkedGradient p sourceJ i j)
  let A := n2A 2 D.g D.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s D.flow.Φ
  let O := midOuterForce 2 (sc.e N) (vlasovMeasure D.g s)
  ((N:ℝ)^2)⁻¹*(∑ q : Fin 4→Fin N,beTuple (fun z=>midOuterKernel N A G O sourceJ (z 0) (z 1) (z 2) (z 3)) q X)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 770000 in
theorem cut_sym_complement_eval (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R) {N : ℕ}
    (sc : MidScales) {s : ℝ} (hs : s∈profileTimeInterval D.T) (sourceJ : Bool) (X : Config N) :
    let α : ℝ := 2
    let f := D.g
    let Φ := D.flow.Φ
    let χ := D.χ
    let p := cut_sym_p D R N (sc.r N) (sc.h N) s
    let g := midMarkedGradient p sourceJ
    let A := n2A α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ
    let I := midInnerForce α (sc.e N) (vlasovMeasure f s)
    let O := midOuterForce α (sc.e N) (vlasovMeasure f s)
    let G (i j : Phase) := midRieszCLM (g i j)
    cut_sym_part D R sc s (if sourceJ then 5 else 4) X=
      ((N:ℝ)^2)⁻¹*midTripleSum (fun i j m=>∑ k∈univ \ {i,j,m},
        ⟪G ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-G (X i) (X j),I (if sourceJ then X j else X i) (X m)⟫_ℝ)+
      ((N:ℝ)^2)⁻¹*(∑ q : Fin 4→Fin N,beTuple (fun z=>midOuterKernel N A G O sourceJ (z 0) (z 1) (z 2) (z 3)) q X) := by
  intro α f Φ χ p g A I O G
  let V (i j k m : Fin N) := (g ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-g (X i) (X j))
    (rieszKernel α (position (if sourceJ then X j else X i)-position (X m))-rieszField α f s (position (if sourceJ then X j else X i)))
  let VI (i j k m : Fin N) := (g ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-g (X i) (X j)) (I (if sourceJ then X j else X i) (X m))
  let VO (i j k m : Fin N) := (g ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-g (X i) (X j)) (O (if sourceJ then X j else X i) (X m))
  have heV (i j k m : Fin N) : V i j k m=VI i j k m+VO i j k m := by
    unfold V VI VO
    rw [mid_complement_force_split (by constructor <;> norm_num : IsRieszExponent 2) h.base h.frame hs,map_add]
  have hPart : cut_sym_part D R sc s (if sourceJ then 5 else 4) X=
      ((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>∑ m∈univ \ {i,j,k},V i j k m) := by
    cases sourceJ
    · unfold cut_sym_part midShiftedDensityParts
      change (N:ℝ)⁻¹*midTripleSum (fun i j k=>(N:ℝ)⁻¹*(∑ m∈univ \ {i,j,k},V i j k m))=_
      rw [mid_triple_sum_scale]; ring
    · unfold cut_sym_part midShiftedDensityParts
      change (N:ℝ)⁻¹*midTripleSum (fun i j k=>(N:ℝ)⁻¹*(∑ m∈univ \ {i,j,k},V i j k m))=_
      rw [mid_triple_sum_scale]; ring
  have hSum : midTripleSum (fun i j k=>∑ m∈univ \ {i,j,k},V i j k m)=
      midTripleSum (fun i j k=>∑ m∈univ \ {i,j,k},VI i j k m)+midTripleSum (fun i j k=>∑ m∈univ \ {i,j,k},VO i j k m) := by
    unfold midTripleSum
    simp_rw [←sum_add_distrib]
    refine sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>sum_congr rfl (fun k _=>?_)))
    split_ifs
    · simp_rw [heV,sum_add_distrib]
    · simp
  have hI : midTripleSum (fun i j k=>∑ m∈univ \ {i,j,k},VI i j k m)=
      midTripleSum (fun i j m=>∑ k∈univ \ {i,j,m},⟪G ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-G (X i) (X j),I (if sourceJ then X j else X i) (X m)⟫_ℝ) := by
    rw [mid_force_reindex]
    congr 1
    funext i j m
    apply sum_congr rfl
    intro k hk
    unfold VI G
    rw [inner_sub_left,mid_riesz_apply,mid_riesz_apply]
    rfl
  have hO : midTripleSum (fun i j k=>∑ m∈univ \ {i,j,k},VO i j k m)=
      ∑ q : Fin 4→Fin N,beTuple (fun z=>midOuterKernel N A G O sourceJ (z 0) (z 1) (z 2) (z 3)) q X := by
    rw [mid_complement_tuple_sum]
    apply sum_congr rfl
    intro q hq
    unfold beTuple
    split_ifs
    · exact (mid_N7_covector_kernel N A O g sourceJ (X (q 0)) (X (q 1)) (X (q 2)) (X (q 3))).symm
    · rfl
  rw [hPart,hSum,hI,hO,mul_add]
theorem cut_sym_complement_eq (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R) {N : ℕ}
    (sc : MidScales) {s : ℝ} (hs : s∈profileTimeInterval D.T) (sourceJ : Bool) (X : Config N) :
    cut_sym_part D R sc s (if sourceJ then 5 else 4) X =
      cut_sym_complement_inner D R sc s sourceJ X + cut_sym_complement_outer D R sc s sourceJ X :=
  cut_sym_complement_eval D R h sc hs sourceJ X

end RieszChaos.ProofsB
