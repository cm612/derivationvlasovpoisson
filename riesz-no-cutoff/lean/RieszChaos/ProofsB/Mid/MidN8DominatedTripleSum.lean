module
public import RieszChaos.ProofsB.Mid.MidTripleLIntegralNormalized
public import RieszChaos.ProofsB.Mid.MidN8MarkedCoefficient
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
/-- Normalized absolute first norm of any three-mark kernel dominated
by nonnegative j-row coefficient times a two-mark weight. -/
theorem mid_N8_dominated_triple_sum {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0<N)
    (V : Phase→Phase→Phase→ℝ) (G : Phase→Phase→Phase→ℝ≥0∞) (Q : Phase→Phase→ℝ≥0∞)
    (hVm : Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2))
    (hGm : Measurable (fun q : Phase×Phase×Phase=>G q.1 q.2.1 q.2.2))
    (hQm : Measurable (Function.uncurry Q))
    (hdom : ∀ i j k,ENNReal.ofReal |V i j k|≤G i j k*Q i k) (D R : ℝ≥0∞)
    (hGr : ∀ i k,∫⁻ j,G i j k ∂μ≤D) (hQr : ∀ i,∫⁻ k,Q i k ∂μ≤R) :
    (∫⁻ Z : Config N,ENNReal.ofReal |((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V (Z i) (Z j) (Z k))|
      ∂(Measure.pi fun _ : Fin N=>μ))≤(N:ℝ≥0∞)*(D*R) := by
  let H (i j k : Fin N) (Z : Config N) := V (Z i) (Z j) (Z k)
  have hHm (i j k : Fin N) : Measurable (H i j k) := by
    change Measurable ((fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) ∘ (fun Z : Config N=>(Z i,Z j,Z k)))
    exact hVm.comp ((measurable_pi_apply i).prodMk ((measurable_pi_apply j).prodMk (measurable_pi_apply k)))
  have hHr (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
      ∫⁻ Z,ENNReal.ofReal |H i j k Z| ∂(Measure.pi fun _ : Fin N=>μ)≤D*R :=
    (lintegral_mono (fun Z : Config N=>hdom (Z i) (Z j) (Z k))).trans
      (mid_N8_marked_coefficient i j k hij hik hjk G Q hGm hQm D R hGr hQr)
  exact mid_triple_lintegral_normalized hN H hHm (D*R) hHr
end RieszChaos.ProofsB
