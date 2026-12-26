module
public import RieszChaos.ProofsB.Mid.MidIndependentRetainedBalance
public import RieszChaos.ProofsB.Mid.MidRawShiftedResidual
public import RieszChaos.ProofsB.IndDResid
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
/-- Exact first raw residual D_N P+β-T, from the checked independent
transport identity and the retained-force split. No quantitative
bound of the independent term is assumed. -/
theorem mid_independent_actual_residual {α T h r c B ν : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) (hr : 0<r) (hh : 0<h)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    {s : ℝ} (hs : s∈Icc 0 T) (Z : Config N) (hZ : IsCollisionFree Z) :
    let p := shlP T h α χ r f Φ s
    let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
    let R := centredKernel α f χ B c ν Φ s s
    let E (i : Phase) := rieszField α f s (position i)
    let K (i k : Phase) := rieszKernel α (position i-position k)
    particleTransportDerivative T S (mshPClamp T h (shellSymmetrisedKernel α χ r f) Φ) s Z+
      pairKernelAverage (shellSymmetrisedKernel α χ r f s) Z-midRetainedTerm p R Z =
    pairKernelAverage (fun z z'=>h⁻¹*shlHint T h α χ r f Φ s z z') Z+
      ((N:ℝ)^2)⁻¹*(∑ i : Fin N,∑ j : Fin N,if i≠j then g (Z i) (Z j) (K (Z i) (Z j)-2•E (Z i)) else 0)+
      ((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>g (Z i) (Z j) (K (Z i) (Z k)-E (Z i)-R (Z i) (Z k))) := by
  intro p g R E K
  have Hres := indd_residual_cf hα hb hframe hS hχ hr hh hs hZ
  have hG := indd_shlP_differentiable hα hb hframe hχ hr hh hs
  have hge (i j : Phase) (v : Pos) : ind_g T h α χ r f Φ s i j v=g i j v :=
    (indd_partial_apply hG i j v).symm
  simp_rw [hge] at Hres
  rw [Hres]
  have H := mid_independent_retained_balance (fun i j : Fin N=>g (Z i) (Z j)) (fun i=>position (Z i))
    (rieszKernel α) (rieszField α f s) (fun i k=>R (Z i) (Z k))
  change (N:ℝ)⁻¹*∑ i : Fin N,∑ j : Fin N,
    (if i≠j then g (Z i) (Z j) (rieszAcceleration α Z i-E (Z i)) else 0)-midRetainedTerm p R Z=_
    at H
  change pairKernelAverage (fun z z'=>h⁻¹*shlHint T h α χ r f Φ s z z') Z+
    ((N:ℝ)⁻¹*∑ i : Fin N,∑ j : Fin N,(if i≠j then g (Z i) (Z j) (rieszAcceleration α Z i-E (Z i)) else 0))-midRetainedTerm p R Z=_
  linarith only [H]
end RieszChaos.ProofsB
