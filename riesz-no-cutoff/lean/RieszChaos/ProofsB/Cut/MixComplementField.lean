module
public import RieszChaos.ProofsB.Mid.MidForceSplitRows
public import RieszChaos.ProofsB.Cut.SwcMixField
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set

set_option maxHeartbeats 650000 in
/-- The exact centered force decomposes into the physical inner and
outer forces at e; the law used in both means is identical. -/
theorem cut_mix_complement_force_split (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {N : ℕ} (hN : 1 ≤ N) {s e : ℝ} (hs : s∈profileTimeInterval D.T) (i j : Phase) :
    rieszKernel D.α (position i-position j)-rieszField D.α (D.F N) s (position i)=
      midInnerForce D.α e (vlasovMeasure (D.F N) s) i j+
        midOuterForce D.α e (vlasovMeasure (D.F N) s) i j := by
  let α := D.α
  let f := D.F N
  let μ := vlasovMeasure f s
  let K (k : Phase) := rieszKernel α (position i-position k)
  let I (k : Phase) := ind_Kin α e (position i-position k)
  let O (k : Phase) := ind_Kout α e (position i-position k)
  obtain ⟨A,hA,Hf⟩ := cut_mix_density_bracket D hm 8
  have hfm := D.meas N hN s hs
  have hfn (z : Phase) := (Hf N s hs z).1
  have hK : Integrable K μ :=
    cut_slice_riesz_row D.hα hfm hfn hA (fun z => (Hf N s hs z).2) (position i)
  have hEμ : (∫ z : Phase, K z ∂μ) = rieszField α f s (position i) :=
    cut_slice_kernel_fubini hfm hfn (fun y => rieszKernel α (position i-y)) hK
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
    rw [← hEμ]
    rw [show K = (fun k => I k+O k) from funext hsplit]
    exact integral_add hI hO
  change K j-rieszField α f s (position i)=I j-(∫ y,I y ∂μ)+(O j-∫ y,O y ∂μ)
  rw [hsplit,hE]
  abel
end RieszChaos.ProofsB
