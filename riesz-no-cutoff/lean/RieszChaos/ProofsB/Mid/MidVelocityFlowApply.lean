module

public import RieszChaos.ProofsB.Mid.MidVelocityJacobian

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Uniform application of the physical flow derivative in a purely
velocity direction; follows from the two co-moving Jacobian rows. -/
theorem mid_velocity_flow_apply {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈profileTimeInterval T,∀ u : ℝ,0≤u→u≤1→s+u≤T+1→∀ p : Phase,∀ v : Pos,
      ‖fderiv ℝ (fun z : Phase=>Φ (s+u) s z) p (0,v)‖≤C*‖v‖ := by
  obtain ⟨C,hC,H⟩ := mid_velocity_jacobian hbase hframe
  refine ⟨C,hC,?_⟩
  intro s hs u hu hu1 ht p v
  have ht' : s+u∈profileTimeInterval T := ⟨by linarith [hs.1],ht⟩
  have hΦ := (msh_Phi_contDiff hframe ht' hs).differentiable (by norm_num)
  let F := fderiv ℝ (fun z : Phase=>Φ (s+u) s z) p
  let X := fderiv ℝ (fun a : Pos=>(Φ (s+u) s (p.1,a)).1) p.2
  let V := fderiv ℝ (fun a : Pos=>(Φ (s+u) s (p.1,a)).2) p.2
  have h1 := ((hΦ p).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fst
  have h2 := ((hΦ p).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).snd
  change HasFDerivAt (fun a : Pos=>(Φ (s+u) s (p.1,a)).1) _ p.2 at h1
  change HasFDerivAt (fun a : Pos=>(Φ (s+u) s (p.1,a)).2) _ p.2 at h2
  have e1 : X v=(F (0,v)).1 := by
    unfold X
    rw [h1.fderiv]
    rfl
  have e2 : V v=(F (0,v)).2 := by
    unfold V
    rw [h2.fderiv]
    rfl
  obtain ⟨hX,hV⟩ := H s hs u hu hu1 ht p.1 p.2
  change ‖F (0,v)‖≤_
  rw [Prod.norm_def,←e1,←e2]
  exact max_le ((X.le_opNorm v).trans (mul_le_mul_of_nonneg_right (hX.trans (mul_le_of_le_one_right hC hu1)) (norm_nonneg _)))
    ((V.le_opNorm v).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _)))

end RieszChaos.ProofsB
