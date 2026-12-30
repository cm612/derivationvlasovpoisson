module
public import RieszChaos.ProofsB.Mid.MidAnnulusChain
public import RieszChaos.ProofsB.Mid.MidImpulseLip
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
/-- The velocity cutoff is C¹ including zero, where it is locally
constant, hence the physical raw annulus is jointly C¹. -/
theorem mid_annulus_raw_reg {α c B ν : ℝ} {χ : ℝ→ℝ} (hα : 1<α)
    (hχ : SmoothCutoff χ) (hc : 0<c) (hcB : c≤B) (hν : 0<ν) :
    ContDiff ℝ 1 (fun q : Phase×Phase=>midAnnulusRaw α χ c B ν q.1 q.2) := by
  have hvel : ContDiff ℝ 1 (fun W : Pos=>1-χ (‖W‖/ν)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro W
    by_cases hW : W=0
    · subst W
      have he : (fun W : Pos=>1-χ (‖W‖/ν)) =ᶠ[𝓝 (0:Pos)] fun _=>(0:ℝ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖(0:Pos)‖<ν by simpa)] with w hw
        rw [hχ.eq_one _ (by positivity) ((div_le_one hν).2 hw.le),sub_self]
      exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq he
    · have hpos : 0<‖W‖/ν := div_pos (norm_pos_iff.mpr hW) hν
      have hD := hχ.contDiffOn.contDiffAt (Ici_mem_nhds hpos)
      exact contDiffAt_const.sub ((hD.comp W ((contDiffAt_norm ℝ hW).div_const ν)).of_le (by exact_mod_cast le_top))
  have hsp : ContDiff ℝ 1 (midAnnulusSpace α χ c B) :=
    (rk_regKernel_contDiff hα hχ hc).sub (rk_regKernel_contDiff hα hχ (hc.trans_le hcB))
  have hv := hvel.comp ((contDiff_fst.snd).sub contDiff_snd.snd : ContDiff ℝ 1 (fun q : Phase×Phase=>q.1.2-q.2.2))
  have hx := hsp.comp ((contDiff_fst.fst).sub contDiff_snd.fst : ContDiff ℝ 1 (fun q : Phase×Phase=>q.1.1-q.2.1))
  convert hv.smul hx using 1
  funext q
  exact mid_annulus_raw_factor hc hcB q.1 q.2
end RieszChaos.ProofsB
