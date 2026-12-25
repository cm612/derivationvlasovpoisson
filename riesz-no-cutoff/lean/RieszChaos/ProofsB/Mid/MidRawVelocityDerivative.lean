module

public import RieszChaos.ProofsB.Mid.MidAnnulusChain
public import RieszChaos.ProofsB.Mid.MidVelocityJacobian
public import RieszChaos.ProofsB.N2.N2Defs

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Pointwise derivative of the actual pulled-back raw annular
force in the first starting velocity. The spatial term carries u
and the velocity-cutoff term has the exact low-relative-speed support. -/
theorem mid_raw_velocity_derivative_left {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈profileTimeInterval T,∀ u : ℝ,0≤u→u≤1→s+u≤T+1→
      ∀ c B ν : ℝ,0<c→c≤B→0<ν→∀ x v : Pos,∀ p : Phase,
      let Y := relPos Φ (s+u) s (x,v) p
      let W := relVel Φ (s+u) s (x,v) p
      ‖fderiv ℝ (fun w : Pos=>rawKernel α χ B c ν Φ (s+u) s (x,w) p) v‖≤
        (if c≤‖Y‖ ∧ ‖Y‖≤2*B then C*u*‖Y‖^(-(1+α)) else 0)+
        (if c≤‖Y‖ ∧ ‖Y‖≤2*B ∧ ν≤‖W‖ ∧ ‖W‖≤2*ν then C/ν*‖Y‖^(-α) else 0) := by
  obtain ⟨C,hC,H⟩ := mid_annulus_chain_bound hα hχ
  obtain ⟨K,hK,HK⟩ := mid_velocity_jacobian hbase hframe
  refine ⟨C*K,by positivity,?_⟩
  intro s hs u hu hu1 hT c B ν hc hcB hν x v p Y W
  have ht : s+u∈profileTimeInterval T := ⟨by linarith [hs.1],hT⟩
  let F (w : Pos) := Φ (s+u) s (x,w)
  have hF : ContDiff ℝ 1 F := (msh_Phi_contDiff hframe ht hs).comp (contDiff_const.prodMk contDiff_id)
  let Y' (w : Pos) := relPos Φ (s+u) s (x,w) p
  let W' (w : Pos) := relVel Φ (s+u) s (x,w) p
  have hY : DifferentiableAt ℝ Y' v := (hF.differentiable one_ne_zero v).fst.sub (differentiableAt_const _)
  have hW : DifferentiableAt ℝ W' v := (hF.differentiable one_ne_zero v).snd.sub (differentiableAt_const _)
  have h1 : fderiv ℝ Y' v=fderiv ℝ (fun w : Pos=>(Φ (s+u) s (x,w)).1) v := by
    have hd := ((hF.differentiable one_ne_zero v).fst.hasFDerivAt.sub_const (Φ (s+u) s p).1).fderiv
    exact hd
  have h2 : fderiv ℝ W' v=fderiv ℝ (fun w : Pos=>(Φ (s+u) s (x,w)).2) v := by
    have hd := ((hF.differentiable one_ne_zero v).snd.hasFDerivAt.sub_const (Φ (s+u) s p).2).fderiv
    exact hd
  have hraw : (fun w : Pos=>rawKernel α χ B c ν Φ (s+u) s (x,w) p)=
      (fun w=>(1-χ (‖W' w‖/ν)) • midAnnulusSpace α χ c B (Y' w)) := by
    funext w
    rw [rawKernel,cutFactor,mid_annulus_space_eq hc hcB,smul_smul,mul_comm]
  rw [hraw]
  have HH := H c B ν hc hcB hν Y' W' v hY hW
  rw [h1,h2] at HH
  refine HH.trans (add_le_add ?_ ?_)
  · change (if c≤‖Y‖ ∧ ‖Y‖≤2*B then C*‖Y‖^(-(1+α))*‖fderiv ℝ (fun w : Pos=>(Φ (s+u) s (x,w)).1) v‖ else 0)≤_
    split_ifs
    · exact (mul_le_mul_of_nonneg_left (HK s hs u hu hu1 hT x v).1 (by positivity)).trans_eq (by ring)
    · rfl
  · change (if c≤‖Y‖ ∧ ‖Y‖≤2*B ∧ ν≤‖W‖ ∧ ‖W‖≤2*ν then C/ν*‖Y‖^(-α)*‖fderiv ℝ (fun w : Pos=>(Φ (s+u) s (x,w)).2) v‖ else 0)≤_
    split_ifs
    · exact (mul_le_mul_of_nonneg_left (HK s hs u hu hu1 hT x v).2 (by positivity)).trans_eq (by ring)
    · rfl

end RieszChaos.ProofsB
