module

public import RieszChaos.ProofsB.Mid.MidRawVelocityDerivative

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs Set
set_option backward.isDefEq.respectTransparency false

/-- Actual raw annular kernel is differentiable in the starting
velocity, including the cutoff transition and zero relative speed. -/
theorem mid_raw_velocity_differentiable {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {s r B c ν : ℝ}
    (hs : s∈profileTimeInterval T) (hr : r∈profileTimeInterval T)
    (hc : 0<c) (hcB : c≤B) (hν : 0<ν) (x : Pos) (p : Phase) :
    Differentiable ℝ (fun v : Pos=>rawKernel α χ B c ν Φ r s (x,v) p) := by
  let F (v : Pos) := Φ r s (x,v)
  have hF : ContDiff ℝ 1 F := (msh_Phi_contDiff hframe hr hs).comp (contDiff_const.prodMk contDiff_id)
  let Y (v : Pos) := relPos Φ r s (x,v) p
  let W (v : Pos) := relVel Φ r s (x,v) p
  have hY : Differentiable ℝ Y := fun v=>(hF.differentiable one_ne_zero v).fst.sub (differentiableAt_const _)
  have hW : Differentiable ℝ W := fun v=>(hF.differentiable one_ne_zero v).snd.sub (differentiableAt_const _)
  let g (v : Pos) := 1-χ (‖v‖/ν)
  let K := midAnnulusSpace α χ c B
  have hg : Differentiable ℝ g := mid_velocity_cutoff_differentiable hχ hν
  have hK : Differentiable ℝ K := by
    intro y
    unfold K midAnnulusSpace
    exact ((rk_regKernel_contDiff hα hχ hc).differentiable one_ne_zero _).sub
      ((rk_regKernel_contDiff hα hχ (hc.trans_le hcB)).differentiable one_ne_zero _)
  have he : (fun v : Pos=>rawKernel α χ B c ν Φ r s (x,v) p)=(fun v=>g (W v) • K (Y v)) := by
    funext v
    unfold g W K Y
    rw [rawKernel,cutFactor,mid_annulus_space_eq hc hcB,smul_smul,mul_comm]
  rw [he]
  exact (hg.comp hW).smul (hK.comp hY)

end RieszChaos.ProofsB
