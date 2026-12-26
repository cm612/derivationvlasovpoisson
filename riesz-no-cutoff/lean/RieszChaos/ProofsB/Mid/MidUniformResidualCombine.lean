module
public import RieszChaos.ProofsB.Mid.MidPhysicalClosure
public import RieszChaos.ProofsB.Mid.MidPhysicalE2Bound
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Filter MeasureTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
/-- Uniform star bounds of two exact physical terms add without
changing the arbitrary loss exponent. -/
theorem mid_uniform_shell_add {K : Set ℝ} {T : ℝ} {F G : ℝ → ℕ → ℝ → ℝ} {R : ℝ → ℕ → ℝ}
    (hF : UniformShellTimeStarBound K T F R) (hG : UniformShellTimeStarBound K T G R) :
    UniformShellTimeStarBound K T (fun z N s=>F z N s+G z N s) R := by
  intro η hη
  obtain ⟨C,hC,HC⟩ := hF η hη
  obtain ⟨D,hD,HD⟩ := hG η hη
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [HC,HD] with N hc hd z hz s hs
  refine (norm_add_le _ _).trans ((add_le_add (hc z hz s hs) (hd z hz s hs)).trans_eq ?_)
  ring
/-- Actual raw residual combination: the independent physical
first norm and the shifted measurable density bound suffice. -/
theorem mid_physical_residual_of_density {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    {S : (N : ℕ)  →  ℝ  →  Config N  →  Config N} (hS : ∀ N,IsRieszParticleFlow α (S N))
    (hI : UniformShellTimeStarBound K T
      (fun z N s=>configL1Norm f s (fun X=>particleTransportDerivative T (S N) (midPhysicalP α T f Φ χ (sc z)) s X+
        pairKernelAverage (shellSymmetrisedKernel α χ ((sc z).r N) f s) X+midPhysicalW α T f Φ χ (sc z) s X))
      (fun z N=>midRawResidualScale (sc z) N))
    (hD : ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      (∫⁻ X : Config N,ENNReal.ofReal |midPhysicalE2Density α T f Φ χ (sc z) s X| ∂(productLaw f s N)) ≤
        ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|)) :
    (∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,Integrable (fun X=>
      particleTransportDerivative T (S N) (midPhysicalZ α T f Φ χ (sc z)) s X-midPhysicalW α T f Φ χ (sc z) s X) (productLaw f s N)) ∧
    UniformShellTimeStarBound K T
      (fun z N s=>configL1Norm f s (fun X=>particleTransportDerivative T (S N) (midPhysicalP α T f Φ χ (sc z)) s X+
        pairKernelAverage (shellSymmetrisedKernel α χ ((sc z).r N) f s) X+midPhysicalW α T f Φ χ (sc z) s X)+
        configL1Norm f s (fun X=>particleTransportDerivative T (S N) (midPhysicalZ α T f Φ χ (sc z)) s X-midPhysicalW α T f Φ χ (sc z) s X))
      (fun z N=>midRawResidualScale (sc z) N) := by
  obtain ⟨hE₂,hS₂⟩ := mid_physical_E2_bound_of_density hsc hα hb hframe hχ hS hD
  exact ⟨hE₂,mid_uniform_shell_add hI hS₂⟩
end RieszChaos.ProofsB
