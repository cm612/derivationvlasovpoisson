module
public import RieszChaos.ProofsB.Mid.MidForceSplitRows
public import RieszChaos.ProofsB.IndDSplit
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
/-- The exact centered force decomposes into the physical inner and
outer forces at e; the law used in both means is identical. -/
theorem mid_complement_force_split {α T e : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s∈profileTimeInterval T) (i j : Phase) :
    rieszKernel α (position i-position j)-rieszField α f s (position i)=
      midInnerForce α e (vlasovMeasure f s) i j+midOuterForce α e (vlasovMeasure f s) i j := by
  let μ := vlasovMeasure f s
  let K (k : Phase) := rieszKernel α (position i-position k)
  let I (k : Phase) := ind_Kin α e (position i-position k)
  let O (k : Phase) := ind_Kout α e (position i-position k)
  have hK : Integrable K μ := indd_kernel_integrable hα hb hframe hs _
  have hI : Integrable I μ := by
    have hS : MeasurableSet {k : Phase | ‖position i-position k‖ ≤ e} :=
      measurableSet_le (measurable_const.sub measurable_fst).norm measurable_const
    have hEq : I = ({k : Phase | ‖position i-position k‖ ≤ e}:Set Phase).indicator K := by
      funext k
      unfold I ind_Kin K
      by_cases H : ‖position i-position k‖ ≤ e <;> simp [H,Set.indicator_of_mem,Set.indicator_of_notMem]
    rw [hEq]
    exact hK.indicator hS
  have hO : Integrable O μ := hK.sub hI
  have hsplit (k : Phase) : K k=I k+O k := by unfold O ind_Kout I K; abel
  have hE : rieszField α f s (position i)=(∫ k,I k ∂μ)+(∫ k,O k ∂μ) := by
    rw [indd_marginal hα hb hframe hs]
    simp_rw [show (fun k=>rieszKernel α (position i-position k))=(fun k=>I k+O k) from funext hsplit]
    exact integral_add hI hO
  change K j-rieszField α f s (position i)=I j-(∫ y,I y ∂μ)+(O j-∫ y,O y ∂μ)
  rw [hsplit,hE]
  abel
end RieszChaos.ProofsB
