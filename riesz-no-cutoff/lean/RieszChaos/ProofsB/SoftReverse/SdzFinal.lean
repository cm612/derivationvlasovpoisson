module

public import RieszChaos.ProofsB.SoftReverse.Sdvc3Input
public import RieszChaos.ProofsB.SoftReverse.Sdvd5Main
public import RieszChaos.ProofsB.SoftReverse.Sdvd2Rem
public import RieszChaos.ProofsB.SoftReverse.Sdvd1Tail
public import RieszChaos.ProofsB.SoftReverse.Sdme9Rev
public import RieszChaos.ProofsB.SoftReverse.Sdpg3Main
public import RieszChaos.ProofsB.SoftReverse.Sdsb5NoStop
public import RieszChaos.ProofsB.SoftReverse.Sdwf9Main
public import RieszChaos.ProofsB.SoftReverse.Sds2Main
public import RieszChaos.ProofsB.SoftReverse.Sde7Main

/-! # `theo:soft`: the dynamical input

`SfcDynamics` (forward input and reversed input of the soft regime), with no hypothesis left. -/

@[expose] public section

namespace RieszChaos.ProofsB

open RieszChaos

/-- The supremum in time of the error term of the likelihood expansion, in `L²`. -/
theorem sdz_sup : SdvSupStmt := by
  refine sds_sup_L2 fun C => ?_
  obtain ⟨C', hC'0, hC'⟩ := sde_err_L2 C
  refine ⟨C', hC'0, ?_⟩
  intro d T χ g Φ h N hN s hs Q hsym hQ ⟨M, hM⟩ ⟨L, hL⟩ hcent
  have key := hC' d T χ g Φ h N hN s hs Q hsym hQ
    ⟨max M L, fun a b => (hM a b).trans (le_max_left _ _),
      fun p => (hL p.1 p.2).trans (le_max_right _ _)⟩ hcent
  have e1 : (-(1 : ℝ) / 2) = (-1 / 2 : ℝ) := by norm_num
  have e2 : d ^ (-(2 : ℝ)) = d ^ (-2 : ℤ) := by
    rw [← Real.rpow_intCast]; norm_num
  simpa only [e1, e2] using key

/-- The dynamical input of `theo:soft`. -/
theorem sdz_dynamics : SfcDynamics :=
  sdvc_dynamics (sdwf_forward sdz_sup)
    (sdvd_rem (sdvd_dev sdz_sup sdme_meas) (sdsb_nostop_stmt sdz_sup))
    (sdvd_tail (sdsb_tail_stmt (sdsb_nostop_stmt sdz_sup))) sdpg_comparison

end RieszChaos.ProofsB
