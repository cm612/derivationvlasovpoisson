module

public import RieszChaos.ProofsB.MshPair
public import RieszChaos.ProofsB.MshKernelFub
public import RieszChaos.ProofsB.MicShellP
public import RieszChaos.Loss.PathLossFieldDefs

/-!
# Unconditional `eq:lag` for the shell average (`MshLag`)

For the shell kernel `β = shellSymmetrisedKernel α χ rr f` and the triangular average
`P_r = micTriKernel T h β Φ r`, every hypothesis of `mic_shell_lag_kernel` is discharged from
`BaseProfile`, `IsVlasovFrame`, the shell lemmas of `MshKernel`/`MshKernelFub` and the
pair-differentiability lemmas of `MshPair`.

The only remaining inputs are:
* `hprob`: unit mass of every time slice on `[0, T+1]`. `BaseProfile` only fixes mass one at
  `t = 0`; for `α = 2` the later-time mass one is `BaseProfile.isProbabilityMeasure_vlasovMeasure`,
  which is used in the corollary `msh_shell_lag_alpha2`;
* `hS`: the Riesz particle flow (structural, not a kernel hypothesis).
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

/-- Unit mass of every time slice on `[0, T+1]`, for a `BaseProfile` and a Vlasov frame (general
`α`), via the pushforward of `f_0 dz` along `Φ_{t,0}`. -/
theorem msh_mass {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) : IsProbabilityMeasure (vlasovMeasure f t) :=
  hbase.isProbabilityMeasure_vlasovMeasure hframe ht

/-- Unconditional `eq:lag` for the shell average. -/
theorem msh_shell_lag {α T h : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hh : 0 < h) (χ : ℝ → ℝ) (hχ : SmoothCutoff χ) (rr : ℝ) (hrr : 0 < rr)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    :
    TransportDifferentiable T S (fun r W =>
        pairKernelAverage (micTriKernel T h (shellSymmetrisedKernel α χ rr f) Φ r) W) ∧
    ∀ {s : ℝ}, s ∈ profileTimeInterval T → ∀ {Z : Config N}, IsCollisionFree Z →
      particleTransportDerivative T S (fun r W =>
          pairKernelAverage (micTriKernel T h (shellSymmetrisedKernel α χ rr f) Φ r) W) s Z =
        pairKernelAverage (micTriDrift T h (shellSymmetrisedKernel α χ rr f) Φ s) Z +
          (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            (if i < j then micForcePair α f (micTriKernel T h (shellSymmetrisedKernel α χ rr f) Φ)
              s Z i j else 0) := by
  have hT : 0 < T := hbase.hT
  have hβc := msh_shell_continuousOn hα hbase hχ hrr
  have hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => shellSymmetrisedKernel α χ rr f t q.1 q.2) w :=
    fun t ht w => msh_shell_differentiableAt hα hbase hχ hrr ht w
  have hβpg := msh_shell_fderiv_continuousOn hα hbase hχ hrr
  have hprob : ∀ t ∈ profileTimeInterval T, IsProbabilityMeasure (vlasovMeasure f t) :=
    fun t ht => msh_mass hbase hframe ht
  exact mic_shell_lag_kernel hT hframe hh χ rr hS hprob hβc hβd
    (fun t ht => msh_shell_separatelyCentred hα hbase hχ hrr ht)
    (fun r hr z => msh_shell_hfub hα hbase hframe hχ hrr hh hr z)
    (fun r hr w => msh_micTri_differentiableAt hT hframe hh hβc hβd hβpg hr w)
    (msh_micTri_fderiv_continuousOn hT hframe hh hβc hβd hβpg)

end RieszChaos.ProofsB
