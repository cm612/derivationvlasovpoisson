module

public import RieszChaos.ProofsB.IndBPair
public import RieszChaos.ProofsB.MshSSC

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-!
# Step 1 of the induction (`IndBDischarge`): `MicroIntegrable` for the clamped shell average

`indb_int_mshPClamp_full` is the second conjunct of `MicroIntegrable` for
`P = mshPClamp T h β Φ` and `Q = β`, with `β = shellSymmetrisedKernel α χ r f`, obtained from
`ind_int_mshPClamp` with all three of its hypotheses discharged:
* `hM'` by `indb_flow_back_fderiv_bound` (backward Jacobian, general exponent);
* `hKi` by `indb_hKi` (pair marginal of `Measure.pi` and the Riesz kernel bound);
* `hQ` by `indb_pairAvg_shell_integrable`.

`indb_microIntegrable_mshPClamp` assembles both conjuncts of `MicroIntegrable`.
-/

/-- **Step 1 (second conjunct).** The transport derivative of the clamped shell average plus
the shell pair average is integrable under the product law; no extra hypotheses. -/
theorem indb_int_mshPClamp_full {α T h r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N} {χ : ℝ → ℝ} {s : ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hS : IsRieszParticleFlow α S) (hχ : SmoothCutoff χ) (hr : 0 < r) (hh : 0 < h)
    (hs : s ∈ profileTimeInterval T) :
    Integrable (fun Z : Config N =>
      particleTransportDerivative T S (mshPClamp (N := N) T h
          (shellSymmetrisedKernel α χ r f) Φ) s Z
        + pairKernelAverage (shellSymmetrisedKernel α χ r f s) Z) (productLaw f s N) := by
  haveI : IsProbabilityMeasure (productLaw f s N) :=
    isProbabilityMeasure_productLaw (hbase.isProbabilityMeasure_vlasovMeasure hframe hs)
  have hM' : ∃ M' : ℝ, ∀ t ∈ profileTimeInterval T, ∀ a : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ 0 t w) a‖ ≤ M' := by
    obtain ⟨M, _, hM⟩ := indb_flow_back_fderiv_bound hbase hframe
    exact ⟨M, hM⟩
  exact ind_int_mshPClamp hα hbase hframe hS hχ hr hh hs hM'
    (fun i k hik => indb_hKi hα.one_lt hα.lt_three hbase hframe hs i k hik)
    (shellSymmetrisedKernel α χ r f)
    (indb_pairAvg_shell_integrable hα hbase hχ hr hs (productLaw f s N))

/-- **Step 1.** `MicroIntegrable` for the clamped shell average `P = mshPClamp T h β Φ` with
kernel `Q = β = shellSymmetrisedKernel α χ r f`, with no extra hypotheses. -/
theorem indb_microIntegrable_mshPClamp {α T h r : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {S : ℝ → Config N → Config N} {χ : ℝ → ℝ} {s : ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hS : IsRieszParticleFlow α S) (hχ : SmoothCutoff χ) (hr : 0 < r) (hh : 0 < h)
    (hs : s ∈ profileTimeInterval T) :
    MicroIntegrable T f S (mshPClamp (N := N) T h (shellSymmetrisedKernel α χ r f) Φ)
      (shellSymmetrisedKernel α χ r f) s := by
  obtain ⟨C, hC0, hC⟩ := msh_shell_bounded hα hbase hχ hr
  have hβc := msh_shell_continuousOn hα hbase hχ hr
  exact ⟨msh_mshPClamp_integrable (N := N) hbase hframe hh hβc hC0 hC hs,
    indb_int_mshPClamp_full hα hbase hframe hS hχ hr hh hs⟩

end RieszChaos.ProofsB
