module
public import RieszChaos.ProofsB.Mid.MidPhysicalE2Parts
public import RieszChaos.ProofsB.Mid.MidComplementReindex
public import RieszChaos.ProofsB.Cut.MixComplementField
public import RieszChaos.ProofsB.Mid.MidPhysicalComplement
public import RieszChaos.ProofsB.Mid.MidE2MarkedEval
public import RieszChaos.ProofsB.Mid.MidTripleNormScale
public import RieszChaos.ProofsB.Cut.MixSymbolKernel
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory Finset Set
open scoped InnerProductSpace

set_option maxHeartbeats 770000 in
set_option backward.isDefEq.respectTransparency false in
/-- The complementary four-label contribution in the two distinct
physical force kernels, after splitting at e. Exact matching to
N6's group and N7's injective tuple statistic. -/
theorem cut_mix_complement_eval (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {N : ℕ} (hN : 1 ≤ N) (sc : MidScales) {s : ℝ} (hs : s ∈ Icc 0 D.T)
    (sourceJ : Bool) (X : Config N) :
    let α := D.α
    let f := D.F N
    let Φ := D.flow.Φ
    let χ := D.χ
    let p := cut_mix_p D (sc.h N) (sc.r N) N s
    let g := midMarkedGradient p sourceJ
    let A := n2A α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ
    let I := midInnerForce α (sc.e N) (vlasovMeasure f s)
    let O := midOuterForce α (sc.e N) (vlasovMeasure f s)
    let G (i j : Phase) := midRieszCLM (g i j)
    cut_mix_E2Part D sc s (if sourceJ then 5 else 4) X=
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
    rw [cut_mix_complement_force_split D hm hN (profileTimeInterval_subset hs),map_add]
  have hPart : cut_mix_E2Part D sc s (if sourceJ then 5 else 4) X=
      ((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>∑ m∈univ \ {i,j,k},V i j k m) := by
    cases sourceJ
    · unfold cut_mix_E2Part midShiftedDensityParts
      change (N:ℝ)⁻¹*midTripleSum (fun i j k=>(N:ℝ)⁻¹*(∑ m∈univ \ {i,j,k},V i j k m))=_
      rw [mid_triple_sum_scale]; ring
    · unfold cut_mix_E2Part midShiftedDensityParts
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
end RieszChaos.ProofsB
