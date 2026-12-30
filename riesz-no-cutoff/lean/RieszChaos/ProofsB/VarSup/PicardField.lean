module

public import RieszChaos.ProofsB.VarSup.PicardConvolution
public import RieszChaos.ProofsB.VarSup.PicardLinear

@[expose] public section

namespace RieszChaos.ProofsB.VarSupPicard

open Set MeasureTheory Finset
open scoped ContDiff

set_option maxHeartbeats 500000 in
/-- Joint marginal jets inherit the bound at the same derivative order. -/
theorem joint_density_jets_uniform (r : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (s : Set P),IsOpen s→∀ (f : P×Phase→ℝ) (A : ℕ→ℝ),
      ContDiffOn ℝ r f (s×ˢ univ) →
      (∀ j≤r,0≤A j) →
      (∀ j≤r,∀ p : P×Phase,p.1∈s→japaneseBracket p.2^10*‖iteratedFDeriv ℝ j f p‖≤A j) →
      ContDiffOn ℝ r (fun q : P×Pos=>∫ v : Pos,f (q.1,q.2,v)) (s×ˢ univ) ∧
      ∀ j≤r,∀ q : P×Pos,q.1∈s→
        ‖iteratedFDeriv ℝ j (fun q : P×Pos=>∫ v : Pos,f (q.1,q.2,v)) q‖≤C*A j*PosWeight q.2 := by
  let I := ∫ v : Pos,PosWeight v
  have hI : 0≤I := integral_nonneg pos_weight_nonneg
  refine ⟨256*I,by positivity,?_⟩
  intro P _ _ s hs f A hf hA hb
  let S := s×ˢ (univ : Set Phase)
  let U := s×ˢ (univ : Set Pos)
  have hS : IsOpen S := hs.prod isOpen_univ
  have hU : IsOpen U := hs.prod isOpen_univ
  have hp (j : ℕ) (hj : j≤r) (q : P×Pos) (hq : q∈U) (v : Pos) :
      ‖iteratedFDeriv ℝ j (fun p : P×Pos=>f (p.1,p.2,v)) q‖≤256*A j*PosWeight q.2*PosWeight v := by
    refine (joint_partial_norm_le hs hf hj v q hq.1).trans ?_
    have h := hb j hj (q.1,q.2,v) hq.1
    have hh : ‖iteratedFDeriv ℝ j f (q.1,q.2,v)‖≤A j*(japaneseBracket (q.2,v)^10)⁻¹ := by
      rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (japaneseBracket_pos _) _),mul_comm]
      exact h
    exact hh.trans ((mul_le_mul_of_nonneg_left (phase_weight_product q.2 v) (hA j hj)).trans_eq (by ring))
  have hmeas (j : ℕ) (hj : j≤r) (q : P×Pos) (hq : q∈U) :
      AEStronglyMeasurable (fun v : Pos=>iteratedFDeriv ℝ j (fun p : P×Pos=>f (p.1,p.2,v)) q) volume := by
    have hc' : ContinuousOn (iteratedFDeriv ℝ j f) S :=
      (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hS.uniqueDiffOn).congr
        (iteratedFDerivWithin_of_isOpen j hS).symm
    have hM : MapsTo (fun v : Pos=>(q.1,q.2,v)) univ S := fun _ _=>⟨hq.1,mem_univ _⟩
    have hcont : Continuous (fun v : Pos=>iteratedFDeriv ℝ j f (q.1,q.2,v)) :=
      continuousOn_univ.mp (hc'.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn hM)
    have hcl := (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin j=>(jointInsert : (P×Pos)→L[ℝ] (P×Phase)))).continuous.comp hcont
    exact (hcl.congr fun v=>(joint_partial_eq hs hf hj v q hq.1).symm).aestronglyMeasurable
  have hslice (v : Pos) : ContDiffOn ℝ r (fun q : P×Pos=>f (q.1,q.2,v)) U := by
    exact hf.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun q hq=>⟨hq.1,mem_univ _⟩)
  obtain ⟨hc,hformula⟩ := contDiffOn_integral_of_dom (U:=U) hU (F:=fun q v=>f (q.1,q.2,v))
    (n:=r) (ae_of_all _ hslice) hmeas
    (fun j hj=>⟨fun v=>256*A j*PosWeight v,pos_weight_integrable.const_mul _,
      ae_of_all _ fun v q hq=>(hp j hj q hq v).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (mul_nonneg (by norm_num) (hA j hj)) (pos_weight_le_one q.2))
          (pos_weight_nonneg v))⟩)
  refine ⟨hc,?_⟩
  intro j hj q hq
  rw [hformula j hj q ⟨hq,mem_univ _⟩]
  calc
    _ ≤ ∫ v : Pos,‖iteratedFDeriv ℝ j (fun p : P×Pos=>f (p.1,p.2,v)) q‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : Pos,256*A j*PosWeight q.2*PosWeight v :=
      integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _)
        (pos_weight_integrable.const_mul _) (ae_of_all _ fun v=>hp j hj q ⟨hq,mem_univ _⟩ v)
    _ = _ := by rw [integral_const_mul]; unfold I; ring

set_option maxHeartbeats 500000 in
/-- Joint regularity and derivative bounds of the Riesz self-field at a fixed time. -/
theorem uncut_selfField_each_time {α : ℝ} (hα : 2 < α ∧ α < 3) (r : ℕ) :
    ∃ C : ℝ,0≤C ∧
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      (s : Set P) (_hs : IsOpen s) (f : P→ℝ→Phase→ℝ) (t : ℝ) (A : ℕ→ℝ),
      ContDiffOn ℝ r (fun q : P×Phase=>f q.1 t q.2) (s×ˢ univ) →
      (∀ j≤r,0≤A j) →
      (∀ j≤r,∀ p : P×Phase,p.1∈s→japaneseBracket p.2^10*‖iteratedFDeriv ℝ j
        (fun q : P×Phase=>f q.1 t q.2) p‖≤A j) →
      (ContDiffOn ℝ r (fun p : P×Pos=>rieszField α (f p.1) t p.2) (s×ˢ univ)) ∧
      ∀ j≤r,∀ p : P×Pos,p.1∈s→‖iteratedFDeriv ℝ j
        (fun q : P×Pos=>rieszField α (f q.1) t q.2) p‖≤C*A j := by
  obtain ⟨D,hD,hDdata⟩ := joint_density_jets_uniform r
  obtain ⟨K,hK,hKdata⟩ := uncut_kernel_jets_uniform hα r
  refine ⟨K*D,mul_nonneg hK hD,?_⟩
  intro P _ _ s hs f t A hf hA hb
  let F := fun (q : P×Phase)=>f q.1 t q.2
  let g := fun (q : P×Pos)=>∫ v : Pos,F (q.1,q.2,v)
  have hg := hDdata s hs F A hf hA hb
  have hKreg := hKdata s hs g (fun j=>D*A j) hg.1
      (fun j hj=>mul_nonneg hD (hA j hj)) (fun j hj p hp=>hg.2 j hj p hp)
  have he : (fun p : P×Pos=>rieszField α (f p.1) t p.2)=uncutJointKernelConv α g := by
    funext p
    unfold rieszField RieszChaos.spatialDensity uncutJointKernelConv g F
    rw [←integral_sub_left_eq_self (fun y : Pos=>(∫ v : Pos,f p.1 t (y,v)) • rieszKernel α (p.2-y)) volume p.2]
    simp only [sub_sub_cancel]
  refine ⟨he.symm ▸ hKreg.1,?_⟩
  intro j hj p hp
  rw [he]
  exact (hKreg.2 j hj p hp).trans_eq (by ring)

set_option maxHeartbeats 500000 in
/-- Joint regularity and time continuity of the Riesz self-field derivatives. -/
theorem uncut_timed_selfField_jets {α : ℝ} (hα : 2 < α ∧ α < 3) (r : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      (s : Set P) (_hs : IsOpen s) (f : P→ℝ→Phase→ℝ) (A : ℕ→ℝ),
      (∀ t,ContDiffOn ℝ r (fun q : P×Phase=>f q.1 t q.2) (s×ˢ univ)) →
      (∀ j≤r,ContinuousOn (fun q : ℝ×(P×Phase)=>iteratedFDeriv ℝ j
        (fun p : P×Phase=>f p.1 q.1 p.2) q.2) (univ×ˢ (s×ˢ univ))) →
      (∀ j≤r,0≤A j) →
      (∀ j≤r,∀ t (p : P×Phase),p.1∈s→japaneseBracket p.2^10*‖iteratedFDeriv ℝ j
        (fun q : P×Phase=>f q.1 t q.2) p‖≤A j) →
      (∀ t,ContDiffOn ℝ r (fun p : P×Pos=>rieszField α (f p.1) t p.2) (s×ˢ univ)) ∧
      (∀ j≤r,ContinuousOn (fun q : ℝ×(P×Pos)=>iteratedFDeriv ℝ j
        (fun p : P×Pos=>rieszField α (f p.1) q.1 p.2) q.2) (univ×ˢ (s×ˢ univ))) ∧
      ∀ j≤r,∀ t (p : P×Pos),p.1∈s→‖iteratedFDeriv ℝ j
        (fun q : P×Pos=>rieszField α (f q.1) t q.2) p‖≤C*A j := by
  obtain ⟨D,hD,hDdata⟩ := joint_density_jets_uniform r
  obtain ⟨K,hK,hKdata⟩ := uncut_kernel_jets_uniform hα r
  refine ⟨K*D,mul_nonneg hK hD,?_⟩
  intro P _ _ s hs f A hf hfc hA hb
  let F := fun (t : ℝ) (q : P×Phase)=>f q.1 t q.2
  let g := fun (t : ℝ) (q : P×Pos)=>∫ v : Pos,F t (q.1,q.2,v)
  have hg (t : ℝ) := hDdata s hs (F t) A (hf t) hA (fun j hj p hp=>hb j hj t p hp)
  have hG : ∀ t,ContDiffOn ℝ r (g t) (s×ˢ univ) := fun t=>(hg t).1
  have hGc := timed_density_jet r s hs F A hf hfc hA hb
  have hGb : ∀ j≤r,∀ t (p : P×Pos),p.1∈s→‖iteratedFDeriv ℝ j (g t) p‖≤D*A j*PosWeight p.2 :=
    fun j hj t p hp=>(hg t).2 j hj p hp
  have hKreg (t : ℝ) := hKdata s hs (g t) (fun j=>D*A j) (hG t)
      (fun j hj=>mul_nonneg hD (hA j hj)) (fun j hj p hp=>hGb j hj t p hp)
  have hKc := uncut_timed_kernel_jet hα r s hs g (fun j=>D*A j) hG hGc
    (fun j hj=>mul_nonneg hD (hA j hj)) hGb
  have he (t : ℝ) : (fun p : P×Pos=>rieszField α (f p.1) t p.2)=uncutJointKernelConv α (g t) := by
    funext p
    unfold rieszField RieszChaos.spatialDensity uncutJointKernelConv g F
    rw [←integral_sub_left_eq_self (fun y : Pos=>(∫ v : Pos,f p.1 t (y,v)) • rieszKernel α (p.2-y)) volume p.2]
    simp only [sub_sub_cancel]
  refine ⟨fun t=>(he t).symm ▸ (hKreg t).1,?_,?_⟩
  · intro j hj
    simpa only [he] using hKc j hj
  · intro j hj t p hp
    rw [he]
    exact ((hKreg t).2 j hj p hp).trans_eq (by ring)

set_option maxHeartbeats 500000 in
/-- Regularity and time continuity of the spatial derivatives of the Riesz self-field. -/
theorem uncut_phase_field {α : ℝ} (hα : 2 < α ∧ α < 3) (r : ℕ) :
    ∃ C : ℝ,0≤C ∧
      ∀ (f : ℝ→Phase→ℝ) (A : ℕ→ℝ),
      (∀ t,ContDiff ℝ r (f t)) →
      (∀ j≤r,Continuous (fun q : ℝ×Phase=>iteratedFDeriv ℝ j (f q.1) q.2)) →
      (∀ j≤r,0≤A j) →
      (∀ j≤r,∀ t z,japaneseBracket z^10*‖iteratedFDeriv ℝ j (f t) z‖≤A j) →
      (∀ t,ContDiff ℝ r (rieszField α f t)) ∧
      (∀ j≤r,Continuous (fun q : ℝ×Pos=>iteratedFDeriv ℝ j (rieszField α f q.1) q.2)) ∧
      ∀ j≤r,∀ t x,‖iteratedFDeriv ℝ j (rieszField α f t) x‖≤C*A j := by
  obtain ⟨C,hC,H⟩ := uncut_timed_selfField_jets hα r
  refine ⟨C,hC,?_⟩
  intro f A hf hfc hA hb
  let L := ContinuousLinearMap.snd ℝ ℝ Phase
  let M := ContinuousLinearMap.id ℝ ℝ
  let g := fun (_ : ℝ)=>f
  have hL : ‖L‖≤1 := ContinuousLinearMap.norm_snd_le _ _ _
  have hM : ‖M‖≤1 := by rw [ContinuousLinearMap.norm_id]
  have hg := timed_linear_jets r univ isOpen_univ f (fun t=>(hf t).contDiffOn)
    (fun j hj=>(hfc j hj).continuousOn) L M hL hM
  dsimp only at hg
  simp only [Set.preimage_univ,univ_prod_univ] at hg
  have hgreg (t : ℝ) : ContDiffOn ℝ r (fun p : ℝ×Phase=>g p.1 t p.2) (univ×ˢ univ) := by
    simpa [g,L,M] using hg.1 t
  have hgc (j : ℕ) (hj : j≤r) : ContinuousOn (fun q : ℝ×(ℝ×Phase)=>iteratedFDeriv ℝ j
      (fun p : ℝ×Phase=>g p.1 q.1 p.2) q.2) (univ×ˢ (univ×ˢ univ)) := by
    simpa [g,L,M] using hg.2.1 j hj
  have hgb (j : ℕ) (hj : j≤r) (t : ℝ) (p : ℝ×Phase) (_ : p.1∈univ) :
      japaneseBracket p.2^10*‖iteratedFDeriv ℝ j (fun q : ℝ×Phase=>g q.1 t q.2) p‖≤A j := by
    have H' : ‖iteratedFDeriv ℝ j (fun q : ℝ×Phase=>g q.1 t q.2) p‖≤‖iteratedFDeriv ℝ j (f t) p.2‖ := by
      simpa [g,L,M] using hg.2.2 j hj t p (mem_univ _)
    exact (mul_le_mul_of_nonneg_left H' (by positivity)).trans (hb j hj t p.2)
  obtain ⟨hG,hGc,hGb⟩ := H (univ : Set ℝ) isOpen_univ g A hgreg hgc hA hgb
  let L' := ContinuousLinearMap.inr ℝ ℝ Pos
  let M' := ContinuousLinearMap.id ℝ Pos
  have hL' : ‖L'‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x; change ‖((0:ℝ),x)‖≤1*‖x‖; simp [Prod.norm_def]
  have hM' : ‖M'‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x; change ‖x‖≤1*‖x‖; rw [one_mul]
  have H' := timed_linear_jets r (univ×ˢ (univ : Set Pos)) (isOpen_univ.prod isOpen_univ)
    (fun t (p : ℝ×Pos)=>rieszField α (g p.1) t p.2) hG hGc L' M' hL' hM'
  dsimp only at H'
  simp only [univ_prod_univ,Set.preimage_univ] at H'
  refine ⟨?_,?_,?_⟩
  · intro t
    apply contDiffOn_univ.mp
    simpa [g,L',M'] using H'.1 t
  · intro j hj
    apply continuousOn_univ.mp
    simpa [g,L',M'] using H'.2.1 j hj
  · intro j hj t x
    have h1 := H'.2.2 j hj t x (mem_univ _)
    exact (by simpa [g,L',M'] using h1 : ‖iteratedFDeriv ℝ j (rieszField α f t) x‖≤
      ‖iteratedFDeriv ℝ j (fun p : ℝ×Pos=>rieszField α (g p.1) t p.2) (0,x)‖).trans
      (hGb j hj t (0,x) (mem_univ _))

end RieszChaos.ProofsB.VarSupPicard
