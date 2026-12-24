module
public import RepulsiveChaos.Restart.Rest.Primitive.PrimitiveRegularity
public import RepulsiveChaos.Restart.Rest.Step.PairSums
public import RepulsiveChaos.Restart.Defs
public import RepulsiveChaos.Step.Comparison.Defs

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical

/-- The omitted remainder used by the IP3 writer, with the exact same
ordering and exclusion predicate. -/
noncomputable def remainingStepWork {N : ℕ} (χ : ℝ→ℝ) (s : PhysicalStep N) (S : Finset (Fin N)) : ℝ :=
  charge N * ∫ u in Icc s.a s.b, (∑ i : Fin N,∑ j∈Finset.univ.filter (fun j=>i < j),
    if (i∈S ∧ j∈S) ∨ (i∈largeLabels s.tuning (physical s) s.a s.b ∧
      j∈componentLabels (physical s) s.a s.b (stepSide s.tuning N) i) then 0 else
      centredScore s.f (nearForce χ s.δ s.σ N) u (physical s u i) (physical s u j))

noncomputable def largeCentredStepWork {N : ℕ} (χ : ℝ→ℝ) (s : PhysicalStep N) : ℝ :=
  charge N * ∫ u in Icc s.a s.b, ∑ i∈largeLabels s.tuning (physical s) s.a s.b,
    ∑ j∈(componentLabels (physical s) s.a s.b (stepSide s.tuning N) i).filter (fun j=>i < j),
      centredScore s.f (nearForce χ s.δ s.σ N) u (physical s u i) (physical s u j)

/-- Partition all unordered pairs by two disjoint classes and their
complement. Only disjointness of the first labels is needed. -/
theorem finite_pair_partition {N : ℕ} (S L : Finset (Fin N)) (J : Fin N→Finset (Fin N))
    (hdis : Disjoint S L) (F : Fin N→Fin N→ℝ) :
    (∑ i : Fin N,∑ j∈Finset.univ.filter (fun j=>i < j),F i j)=
      (∑ i∈S,∑ j∈S.filter (fun j=>i < j),F i j)+
      (∑ i∈L,∑ j∈(J i).filter (fun j=>i < j),F i j)+
      (∑ i : Fin N,∑ j∈Finset.univ.filter (fun j=>i < j),
        if (i∈S ∧ j∈S) ∨ (i∈L ∧ j∈J i) then 0 else F i j) := by
  have hS : (∑ i∈S,∑ j∈S.filter (fun j=>i < j),F i j)=
      ∑ i,∑ j,if i∈S ∧ j∈S ∧ i < j then F i j else 0 := by
    rw [sum_finset_eq_indicator S]
    refine Finset.sum_congr rfl fun i _=>?_
    by_cases hi : i∈S
    · rw [if_pos hi,sum_finset_eq_indicator]
      refine Finset.sum_congr rfl fun j _=>?_
      simp [hi]
    · simp [hi]
  have hL : (∑ i∈L,∑ j∈(J i).filter (fun j=>i < j),F i j)=
      ∑ i,∑ j,if i∈L ∧ j∈J i ∧ i < j then F i j else 0 := by
    rw [sum_finset_eq_indicator L]
    refine Finset.sum_congr rfl fun i _=>?_
    by_cases hi : i∈L
    · rw [if_pos hi,sum_finset_eq_indicator]
      refine Finset.sum_congr rfl fun j _=>?_
      simp [hi]
    · simp [hi]
  rw [hS,hL]
  simp only [Finset.sum_filter]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  by_cases hi : i∈S <;> by_cases hj : j∈S <;> by_cases hL : i∈L <;> by_cases hJ : j∈J i <;> by_cases hij : i < j <;>
    simp [hi,hj,hL,hJ,hij] <;> exact ((Finset.disjoint_left.mp hdis) hi hL).elim

set_option maxHeartbeats 600000 in
/-- Deterministic work partition, with the large class still centred. -/
theorem step_score_partition {N : ℕ} (T pad Cd cd : ℝ) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (s : PhysicalStep N) (hs : s.Valid T pad Cd cd) (S : Finset (Fin N)) (C : ℝ) (K : ℕ)
    (hGeom : GeometricStepOutput s S C K) :
    (∫ u in Icc s.a s.b,scoreSum s.f (nearForce χ s.δ s.σ N) u (physical s u))=
      charge N*(∑ i∈S,∑ j∈S.filter (fun j=>i < j),
        ∫ u in Icc s.a s.b,centredScore s.f (nearForce χ s.δ s.σ N) u (physical s u i) (physical s u j))+
      largeCentredStepWork χ s+remainingStepWork χ s S := by
  obtain ⟨hN,hδ,hδ',hσ,hσ',ht,hf,hφ,hinit,ha,hb,hlen⟩ := hs
  let L := largeLabels s.tuning (physical s) s.a s.b
  let J := componentLabels (physical s) s.a s.b (stepSide s.tuning N)
  let F := fun u i j=>centredScore s.f (nearForce χ s.δ s.σ N) u (physical s u i) (physical s u j)
  have hd : Disjoint S L := hGeom.2.2.1.2.1
  have htime (u : ℝ) (hu : u∈Icc s.a s.b) : u∈Icc 0 T := ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩
  have hX (i : Fin N) : ContinuousOn (fun u=>physical s u i) (Icc s.a s.b) :=
    ((continuous_apply i).comp (particleFlow_cont_all s.δ s.σ s.initial)).continuousOn
  have hc := near_score_continuousOn s.δ s.σ T pad Cd cd χ hχ hδ hσ (by linarith) N (by omega) s.f hf
  have hFc (i j : Fin N) : ContinuousOn (fun u=>F u i j) (Icc s.a s.b) :=
    pair_observable_along (Icc 0 T) (centredScore s.f (nearForce χ s.δ s.σ N)) hc
      (fun u=>physical s u i) (fun u=>physical s u j) (hX i) (hX j) htime
  have hFi (i j : Fin N) : IntegrableOn (fun u=>F u i j) (Icc s.a s.b) := (hFc i j).integrableOn_Icc
  let E := fun u i j=>if (i∈S ∧ j∈S) ∨ (i∈L ∧ j∈J i) then 0 else F u i j
  have hEi (i j : Fin N) : IntegrableOn (fun u=>E u i j) (Icc s.a s.b) := by unfold E;split_ifs <;> first | exact integrableOn_const | exact hFi i j
  let fS := fun u=>∑ i∈S,∑ j∈S.filter (fun j=>i < j),F u i j
  let fL := fun u=>∑ i∈L,∑ j∈(J i).filter (fun j=>i < j),F u i j
  let fE := fun u=>∑ i : Fin N,∑ j∈Finset.univ.filter (fun j=>i < j),E u i j
  have hsi : IntegrableOn fS (Icc s.a s.b) := integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>hFi i j
  have hli : IntegrableOn fL (Icc s.a s.b) := integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>hFi i j
  have hei : IntegrableOn fE (Icc s.a s.b) := integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>hEi i j
  have hpt (u : ℝ) : scoreSum s.f (nearForce χ s.δ s.σ N) u (physical s u)=charge N*(fS u+fL u+fE u) := by
    unfold scoreSum pairSum fS fL fE F E
    exact congrArg (fun x=>charge N*x) (finite_pair_partition S L J hd _)
  simp_rw [hpt]
  rw [integral_const_mul]
  have h1 := integral_add (hsi.add hli) hei
  have h2 := integral_add hsi hli
  simp only [Pi.add_apply] at h1 h2
  rw [h1,h2]
  have hS : (∫ u in Icc s.a s.b,fS u)=∑ i∈S,∑ j∈S.filter (fun j=>i < j),∫ u in Icc s.a s.b,F u i j := by
    unfold fS
    rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ fun j _=>hFi i j)]
    simp_rw [integral_finsetSum _ (fun j _=>hFi _ j)]
  rw [hS]
  unfold largeCentredStepWork remainingStepWork fL fE E L J F
  ring

set_option maxHeartbeats 600000 in
/-- If the uniform centring bound is H per pair, the raw and centred
large works differ by at most H times the number of large centres
times the step length. Use the full N sources and qN=1. -/
theorem large_centring_error {N : ℕ} (T pad Cd cd : ℝ) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (s : PhysicalStep N) (hs : s.Valid T pad Cd cd) (H : ℝ) (hH : 0≤H)
    (hBound : ∀ u∈Icc 0 T,∀ z z',|centredScore s.f (nearForce χ s.δ s.σ N) u z z'-
      pairScore s.f (nearForce χ s.δ s.σ N) u z z'|≤H) :
    |largeCentredStepWork χ s-largeStepWork χ s|≤
      H*((largeLabels s.tuning (physical s) s.a s.b).card:ℝ)*(s.b-s.a) := by
  obtain ⟨hN,hδ,hδ',hσ,hσ',ht,hf,hφ,hinit,ha,hb,hlen⟩ := hs
  let L := largeLabels s.tuning (physical s) s.a s.b
  let J := fun i=>(componentLabels (physical s) s.a s.b (stepSide s.tuning N) i).filter (fun j=>i < j)
  let K := nearForce χ s.δ s.σ N
  let F := fun u i j=>centredScore s.f K u (physical s u i) (physical s u j)
  let G := fun u i j=>pairScore s.f K u (physical s u i) (physical s u j)
  have htime (u : ℝ) (hu : u∈Icc s.a s.b) : u∈Icc 0 T := ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩
  obtain ⟨hK,ho,M,hM,hKb⟩ := nearForce_properties s.δ s.σ χ hχ N (by omega) hδ hσ (by linarith)
  have hX (i : Fin N) : ContinuousOn (fun u=>physical s u i) (Icc s.a s.b) :=
    ((continuous_apply i).comp (particleFlow_cont_all s.δ s.σ s.initial)).continuousOn
  have hFc (i j : Fin N) : ContinuousOn (fun u=>F u i j) (Icc s.a s.b) :=
    pair_observable_along (paddedWindow T pad) (centredScore s.f K) (tp_centredScore_jointCont (K:=K) hf hK ho hKb hM)
      (fun u=>physical s u i) (fun u=>physical s u j) (hX i) (hX j) (fun u hu=>stop_padded hf (htime u hu))
  have hGc (i j : Fin N) : ContinuousOn (fun u=>G u i j) (Icc s.a s.b) :=
    pair_observable_along (paddedWindow T pad) (pairScore s.f K) (tp_pairScore_joint (K:=K) hK hf)
      (fun u=>physical s u i) (fun u=>physical s u j) (hX i) (hX j) (fun u hu=>stop_padded hf (htime u hu))
  have hFi : IntegrableOn (fun u=>∑ i∈L,∑ j∈J i,F u i j) (Icc s.a s.b) :=
    integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>(hFc i j).integrableOn_Icc
  have hGi : IntegrableOn (fun u=>∑ i∈L,∑ j∈J i,G u i j) (Icc s.a s.b) :=
    integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>(hGc i j).integrableOn_Icc
  have hI : IntegrableOn (fun u=>|(∑ i∈L,∑ j∈J i,F u i j)-(∑ i∈L,∑ j∈J i,G u i j)|) (Icc s.a s.b) :=
    (hFi.sub hGi).abs
  have hpt (u : ℝ) (hu : u∈Icc s.a s.b) :
      |(∑ i∈L,∑ j∈J i,F u i j)-(∑ i∈L,∑ j∈J i,G u i j)|≤(L.card:ℝ)*(N:ℝ)*H := by
    rw [← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hh (i : Fin N) : |∑ j∈J i,(F u i j-G u i j)|≤(N:ℝ)*H := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _=>hBound u (htime u hu) _ _).trans ?_)
      rw [Finset.sum_const,nsmul_eq_mul]
      have h : ((J i).card:ℝ)≤N := by exact_mod_cast (show (J i).card≤N by simpa using (J i).card_le_univ)
      exact mul_le_mul_of_nonneg_right h hH
    refine (Finset.sum_le_sum fun i _=>hh i).trans_eq ?_
    simp [mul_assoc]
  have hq : 0≤charge N := by unfold charge;positivity
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  change |charge N*(∫ u in Icc s.a s.b,∑ i∈L,∑ j∈J i,F u i j)-
      charge N*(∫ u in Icc s.a s.b,∑ i∈L,∑ j∈J i,G u i j)|≤_
  rw [← mul_sub,abs_mul,abs_of_nonneg hq,← integral_sub hFi hGi]
  rw [← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm (μ:=volume.restrict (Icc s.a s.b)) (fun u=> (∑ i∈L,∑ j∈J i,F u i j)-(∑ i∈L,∑ j∈J i,G u i j))) hq).trans ?_
  simp only [Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on hI integrableOn_const measurableSet_Icc hpt) hq).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hb.1),smul_eq_mul]
  unfold charge
  field_simp
  ring

end RepulsiveChaos.RestartRest
