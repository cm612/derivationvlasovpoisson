module
public import RieszChaos.ProofsB.InfoData.VariantPulledJoint
public import RieszChaos.ProofsB.InfoData.VariantEncounterCount

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

/-- The actual integrated symmetrised kernel is jointly measurable, not
an arbitrary representative on a null set. -/
theorem w1_variant_J_kernel_measurable (K : ℝ→Phase→Phase→ℝ)
    (hK : Measurable (fun p : ℝ×(Phase×Phase)=>K p.1 p.2.1 p.2.2))
    {t : ℝ} (ht : 0≤t) :
    Measurable (fun p : Phase×Phase=>J_kernel K t p.1 p.2) := by
  have hS : Measurable (fun p : ℝ×(Phase×Phase)=>bKernel K p.1 p.2.1 p.2.2) :=
    hK.add (hK.comp (measurable_fst.prodMk (measurable_swap.comp measurable_snd)))
  have hm : StronglyMeasurable (fun p : (Phase×Phase)×ℝ=>bKernel K p.2 p.1.1 p.1.2) :=
    (hS.comp measurable_swap).stronglyMeasurable
  have hI := hm.integral_prod_right' (ν:=volume.restrict (Ioc 0 t))
  unfold J_kernel
  simp_rw [intervalIntegral.integral_of_le ht]
  exact hI.measurable

end RieszChaos.ProofsB
