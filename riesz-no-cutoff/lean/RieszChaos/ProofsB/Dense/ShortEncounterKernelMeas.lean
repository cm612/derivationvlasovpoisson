module

public import RieszChaos.ProofsB.InfoGram.ShortPulledJointMeasurable
public import RieszChaos.ProofsB.InfoGram.ShortEncounterCount

/-! # Measurability of the true uncut integrated crossing kernel -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

/-- Integrating the measurably restricted uncut kernel leaves the
actual time integral, including the convention on exceptional pairs. -/
theorem dense_short_encounter_kernel_meas {T t : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (hf : SoftProfileCoulomb T f) (H : SoftVlasovFrameFields T f Φ)
    (hT : 0 < T) (ht : t∈softTimeInterval T) :
    Measurable (fun p : Phase×Phase=>J_kernel (pulledBackKernel 2 f Φ) t p.1 p.2) := by
  let K := pulledBackKernel 2 f Φ
  have hK := infoGram_short_pulled_joint_measurable hf H hT ht.2
  have hM : Measurable (fun p : ℝ×(Phase×Phase)=>(Ioc (0:ℝ) t).indicator
      (fun s=>bKernel K s p.2.1 p.2.2) p.1) := by
    have Hm := hK.add (hK.comp (measurable_fst.prodMk (measurable_swap.comp measurable_snd)))
    convert Hm using 1
    funext p
    by_cases hp : p.1∈Ioc (0:ℝ) t <;>
      simp [Function.comp_def,bKernel,symmetrisedKernel,transposedKernel,hp,K]
  have hJ := (hM.stronglyMeasurable.integral_prod_left' (μ:=volume)).measurable
  convert hJ using 1
  funext p
  dsimp [J_kernel,K]
  rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le ht.1]

end RieszChaos.ProofsB
