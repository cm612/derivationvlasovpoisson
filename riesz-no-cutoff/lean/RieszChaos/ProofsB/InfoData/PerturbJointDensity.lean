module
public import RieszChaos.ProofsB.InfoData.PerturbDensityJets

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Finset
open scoped ContDiff

section Joint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Linear insertion of a zero velocity, keeping the rescaled parameter
and the spatial point. -/
noncomputable def w1_jointInsert : (P×Pos)→L[ℝ] (P×Phase) :=
  (ContinuousLinearMap.fst ℝ P Pos).prod
    ((ContinuousLinearMap.snd ℝ P Pos).prod (0 : (P×Pos)→L[ℝ] Pos))

theorem w1_jointInsert_norm : ‖(w1_jointInsert : (P×Pos)→L[ℝ] (P×Phase))‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change ‖(p.1,p.2,(0:Pos))‖≤1*‖p‖
  simp [Prod.norm_def]

/-- Partial velocity integration slice in joint parameter and position
variables, with exact restriction of the full phase derivative. -/
theorem w1_joint_partial_eq {s : Set P} (hs : IsOpen s) {f : P×Phase→ℝ}
    {r : ℕ} (hf : ContDiffOn ℝ r f (s×ˢ univ)) {j : ℕ} (hj : j≤r)
    (v : Pos) (p : P×Pos) (hp : p.1∈s) :
    iteratedFDeriv ℝ j (fun q : P×Pos=>f (q.1,q.2,v)) p =
      (iteratedFDeriv ℝ j f (p.1,p.2,v)).compContinuousLinearMap
        (fun _ : Fin j=>(w1_jointInsert : (P×Pos)→L[ℝ] (P×Phase))) := by
  let L : (P×Pos)→L[ℝ] (P×Phase) := w1_jointInsert
  let a : P×Phase := (0,0,v)
  let S := s×ˢ (univ : Set Phase)
  let U := s×ˢ (univ : Set Pos)
  let g := fun q : P×Phase=>f (a+q)
  have hS : IsOpen S := hs.prod isOpen_univ
  have hU : IsOpen U := hs.prod isOpen_univ
  have hmap : MapsTo (fun q : P×Phase=>a+q) S S := by intro q hq; exact ⟨by simpa [a] using hq.1,mem_univ _⟩
  have hg : ContDiffOn ℝ r g S := hf.comp (contDiff_const.add contDiff_id).contDiffOn hmap
  have hpre : L ⁻¹' S=U := by ext q; simp [L,w1_jointInsert,S,U]
  have hp' : L p∈S := by change L p ∈ S; rw [←Set.mem_preimage,hpre]; exact ⟨hp,mem_univ _⟩
  have he : (fun q : P×Pos=>f (q.1,q.2,v))=g ∘ L := by
    funext q
    unfold g L w1_jointInsert a
    simp
  rw [he,←iteratedFDerivWithin_of_isOpen j hU (show p∈U from ⟨hp,mem_univ _⟩),←hpre]
  rw [L.iteratedFDerivWithin_comp_right hg hS.uniqueDiffOn (hpre ▸ hU.uniqueDiffOn) hp' (by exact_mod_cast hj)]
  rw [iteratedFDerivWithin_of_isOpen j hS hp']
  change (iteratedFDeriv ℝ j (fun q=>f (a+q)) (L p)).compContinuousLinearMap _=_
  rw [iteratedFDeriv_comp_add_left]
  have he' : a+L p=(p.1,p.2,v) := by simp [a,L,w1_jointInsert]
  rw [he']

theorem w1_joint_partial_norm_le {s : Set P} (hs : IsOpen s) {f : P×Phase→ℝ}
    {r : ℕ} (hf : ContDiffOn ℝ r f (s×ˢ univ)) {j : ℕ} (hj : j≤r)
    (v : Pos) (p : P×Pos) (hp : p.1∈s) :
    ‖iteratedFDeriv ℝ j (fun q : P×Pos=>f (q.1,q.2,v)) p‖≤
      ‖iteratedFDeriv ℝ j f (p.1,p.2,v)‖ := by
  rw [w1_joint_partial_eq hs hf hj v p hp]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h : ∏ _ : Fin j,‖(w1_jointInsert : (P×Pos)→L[ℝ] (P×Phase))‖≤1 := by
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) w1_jointInsert_norm
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (norm_nonneg (iteratedFDeriv ℝ j f (p.1,p.2,v)))

set_option maxHeartbeats 2000000 in
/-- Joint marginal jets inherit a weighted bound at the exact same
order, with a constant independent of the parameter dimension and
of all other jet orders. -/
theorem w1_joint_density_jets (r : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (s : Set P),IsOpen s→∀ (f : P×Phase→ℝ) (A : ℕ→ℝ),
      ContDiffOn ℝ r f (s×ˢ univ) →
      (∀ j≤r,0≤A j) →
      (∀ j≤r,∀ p : P×Phase,p.1∈s→japaneseBracket p.2^10*‖iteratedFDeriv ℝ j f p‖≤A j) →
      ContDiffOn ℝ r (fun q : P×Pos=>∫ v : Pos,f (q.1,q.2,v)) (s×ˢ univ) ∧
      ∀ j≤r,∀ q : P×Pos,q.1∈s→
        ‖iteratedFDeriv ℝ j (fun q : P×Pos=>∫ v : Pos,f (q.1,q.2,v)) q‖≤C*A j*w1PosWeight q.2 := by
  let I := ∫ v : Pos,w1PosWeight v
  have hI : 0≤I := integral_nonneg w1_pos_weight_nonneg
  refine ⟨256*I,by positivity,?_⟩
  intro s hs f A hf hA hb
  let S := s×ˢ (univ : Set Phase)
  let U := s×ˢ (univ : Set Pos)
  have hS : IsOpen S := hs.prod isOpen_univ
  have hU : IsOpen U := hs.prod isOpen_univ
  have hp (j : ℕ) (hj : j≤r) (q : P×Pos) (hq : q∈U) (v : Pos) :
      ‖iteratedFDeriv ℝ j (fun p : P×Pos=>f (p.1,p.2,v)) q‖≤256*A j*w1PosWeight q.2*w1PosWeight v := by
    refine (w1_joint_partial_norm_le hs hf hj v q hq.1).trans ?_
    have h := hb j hj (q.1,q.2,v) hq.1
    have hh : ‖iteratedFDeriv ℝ j f (q.1,q.2,v)‖≤A j*(japaneseBracket (q.2,v)^10)⁻¹ := by
      rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (japaneseBracket_pos _) _),mul_comm]
      exact h
    exact hh.trans ((mul_le_mul_of_nonneg_left (w1_phase_weight_product q.2 v) (hA j hj)).trans_eq (by ring))
  have hmeas (j : ℕ) (hj : j≤r) (q : P×Pos) (hq : q∈U) :
      AEStronglyMeasurable (fun v : Pos=>iteratedFDeriv ℝ j (fun p : P×Pos=>f (p.1,p.2,v)) q) volume := by
    have hc' : ContinuousOn (iteratedFDeriv ℝ j f) S :=
      (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hS.uniqueDiffOn).congr
        (iteratedFDerivWithin_of_isOpen j hS).symm
    have hM : MapsTo (fun v : Pos=>(q.1,q.2,v)) univ S := fun _ _=>⟨hq.1,mem_univ _⟩
    have hcont : Continuous (fun v : Pos=>iteratedFDeriv ℝ j f (q.1,q.2,v)) :=
      continuousOn_univ.mp (hc'.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn hM)
    have hcl := (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin j=>(w1_jointInsert : (P×Pos)→L[ℝ] (P×Phase)))).continuous.comp hcont
    exact (hcl.congr fun v=>(w1_joint_partial_eq hs hf hj v q hq.1).symm).aestronglyMeasurable
  have hslice (v : Pos) : ContDiffOn ℝ r (fun q : P×Pos=>f (q.1,q.2,v)) U := by
    exact hf.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun q hq=>⟨hq.1,mem_univ _⟩)
  obtain ⟨hc,hformula⟩ := contDiffOn_integral_of_dom (U:=U) hU (F:=fun q v=>f (q.1,q.2,v))
    (n:=r) (ae_of_all _ hslice) hmeas
    (fun j hj=>⟨fun v=>256*A j*w1PosWeight v,w1_pos_weight_integrable.const_mul _,
      ae_of_all _ fun v q hq=>(hp j hj q hq v).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (mul_nonneg (by norm_num) (hA j hj)) (w1_pos_weight_le_one q.2))
          (w1_pos_weight_nonneg v))⟩)
  refine ⟨hc,?_⟩
  intro j hj q hq
  rw [hformula j hj q ⟨hq,mem_univ _⟩]
  calc
    _ ≤ ∫ v : Pos,‖iteratedFDeriv ℝ j (fun p : P×Pos=>f (p.1,p.2,v)) q‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : Pos,256*A j*w1PosWeight q.2*w1PosWeight v :=
      integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _)
        (w1_pos_weight_integrable.const_mul _) (ae_of_all _ fun v=>hp j hj q ⟨hq,mem_univ _⟩ v)
    _ = _ := by rw [integral_const_mul]; unfold I; ring

end Joint
end RieszChaos.ProofsB
