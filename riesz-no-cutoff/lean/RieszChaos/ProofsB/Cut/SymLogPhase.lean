module
public import RieszChaos.ProofsB.Cut.SymEndpoint
public import RieszChaos.ProofsB.Cut.SymLogVelocity
public import RieszChaos.ProofsB.Mid.MidCenterImpulse

@[expose] public section
namespace RieszChaos.ProofsB
open Set

set_option maxHeartbeats 690000 in
theorem cut_sym_log_initial {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C ≥ 0, ∀ z w : Phase, |Real.log (f 0 z) - Real.log (f 0 w)| ≤ C*‖z-w‖ := by
  obtain ⟨K,hK,H⟩ := cut_tri_independent_remainder hf hframe.characteristics hf.hT.le
  obtain ⟨M,hM,hvel⟩ := cut_sym_log_velocity hf
  obtain ⟨B,hB,hflow⟩ := mid_flow_lip hf hframe
  let u := (2*K+1)⁻¹
  have hu : 0 < u := by unfold u; positivity
  have h1 : u ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hK' : K*u^3 ≤ u/2 := by
    have hk : K*u ≤ 1/2 := by
      unfold u
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    calc
      K*u^3 = K*u*u*u := by ring
      _ ≤ 1/2*u*1 := by gcongr
      _ = _ := by ring
  have hzero : (0:ℝ) ∈ profileTimeInterval T := ⟨le_rfl,by linarith [hf.hT]⟩
  have ht : u ∈ profileTimeInterval T := ⟨hu.le,by linarith [hf.hT]⟩
  have hΦ := hflow 0 hzero u ht
  let L := (2/u)*B
  refine ⟨M*L+M*(B*(L+1)),by unfold L; positivity,?_⟩
  intro z w
  let X := fun v : Pos => position (Φ u 0 (z.1,v))
  have hX (v v' : Pos) : ‖X v-X v'-u • (v-v')‖ ≤ u/2*‖v-v'‖ := by
    have hi := H 0 ⟨le_rfl,hf.hT.le⟩ u ⟨hu.le,h1⟩ (z.1,v) (z.1,v')
    simp only [independentPath,zero_add,position,velocity,sub_self,norm_zero,mul_zero,zero_add] at hi
    exact hi.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hK' (norm_nonneg _))
  obtain ⟨v,he,hv⟩ := cut_sym_endpoint hu X hX z.2 (position (Φ u 0 w))
  let q : Phase := (z.1,v)
  have hq : ‖q-z‖ ≤ L*‖z-w‖ := by
    have ht' : ‖X z.2-position (Φ u 0 w)‖ ≤ B*‖z-w‖ :=
      (norm_fst_le (Φ u 0 z-Φ u 0 w)).trans (hΦ z w)
    rw [Prod.norm_def]
    simp only [q,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_right (norm_nonneg _)]
    exact hv.trans ((mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 2/u)).trans_eq
      (mul_assoc _ _ _).symm)
  have hqw : ‖q-w‖ ≤ (L+1)*‖z-w‖ := by
    have h := dist_triangle q z w
    simp only [dist_eq_norm] at h
    linarith
  have hf0 (p : Phase) : f u (Φ u 0 p) = f 0 p := by
    rw [cut_sym_density_transport hf hframe ht,
      hframe.characteristics.composition 0 hzero u ht 0 hzero,
      hframe.characteristics.identity 0 hzero]
  have hfirst := hvel 0 hzero z q rfl
  have hsecond := hvel u ht (Φ u 0 q) (Φ u 0 w) he
  rw [hf0,hf0] at hsecond
  rw [norm_sub_rev z q] at hfirst
  refine (abs_sub_le _ (Real.log (f 0 q)) _).trans ?_
  refine (add_le_add (hfirst.trans (mul_le_mul_of_nonneg_left hq hM))
    (hsecond.trans (mul_le_mul_of_nonneg_left ((hΦ q w).trans
      (mul_le_mul_of_nonneg_left hqw hB)) hM))).trans_eq ?_
  ring

end RieszChaos.ProofsB
