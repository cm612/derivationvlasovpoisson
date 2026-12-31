module

public import RieszChaos.ProofsB.MaxwellLayer.MxzD6
public import RieszChaos.ProofsB.MaxwellLayer.MxzB
public import RieszChaos.ProofsB.MaxwellLayer.MxzC
public import RieszChaos.ProofsB.MaxwellLayer.MxzG
public import RieszChaos.ProofsB.MaxwellLayer.MxuE
public import RieszChaos.ProofsB.MaxwellLayer.MxuF
public import RieszChaos.ProofsB.MaxwellLayer.MxuD
public import RieszChaos.ProofsB.MaxwellLayer.MxuJ
public import RieszChaos.ProofsB.MaxwellLayer.MxoE
public import RieszChaos.ProofsB.MaxwellLayer.MxeL
public import RieszChaos.ProofsB.MaxwellLayer.MxeN3
public import RieszChaos.ProofsB.MaxwellLayer.MxkC2
public import RieszChaos.ProofsB.MaxwellLayer.MxkE8
public import RieszChaos.ProofsB.MaxwellLayer.MxtD
public import RieszChaos.ProofsB.MaxwellLayer.MxtB
public import RieszChaos.ProofsB.MaxwellLayer.MxrC2
public import RieszChaos.ProofsB.MaxwellLayer.MxrH2

/-! # The initial layer for Maxwellian velocities -/

set_option autoImplicit false

@[expose] public section

namespace RieszChaos.ProofsB.Mxw

/-- The estimate of the initial layer (`eq:maxwell`). -/
theorem mxw_target : Target :=
  mxz_target_of_seq mxt_profile (mxz_seq mxt_profile (mxt_taylor (mxr_rem mxr_log mxr_density))
    (mxu_uniform_of mxu_good_add mxu_good_smul mxu_good_crude mxu_good_fixed mxu_series_adm)
    (mxz_one mxz_split mxz_split_field mxz_trunc mxt_profile mxk_c mxk_velocity mxe_energy'
      mxe_moments mxo_overlap))

end RieszChaos.ProofsB.Mxw
