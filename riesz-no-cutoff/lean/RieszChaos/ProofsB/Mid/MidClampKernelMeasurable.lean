module
public import RieszChaos.ProofsB.MicLagTri
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set
set_option backward.isDefEq.respectTransparency false
/-- Extend a regular kernel to all times by the existing transport
clamp; the resulting observable is globally measurable. -/
theorem mid_clamp_kernel_measurable {E F : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] {T : ℝ} (hT : 0<T)
    [SecondCountableTopology E] [SecondCountableTopology F]
    (K : ℝ×E→F) (hK : ContinuousOn K (profileTimeInterval T ×ˢ (univ : Set E))) :
    Measurable (fun q : ℝ×E=>K (micClamp T q.1,q.2)) := by
  have hm : Continuous (fun q : ℝ×E=>(micClamp T q.1,q.2)) :=
    ((micClamp_continuous T).comp continuous_fst).prodMk continuous_snd
  exact (hK.comp_continuous hm (fun q=>⟨micClamp_mem hT _,mem_univ _⟩)).measurable
end RieszChaos.ProofsB
