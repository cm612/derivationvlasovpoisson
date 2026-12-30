module

public import RieszChaos.ProofsB.Lead.SfnE
public import RieszChaos.ProofsB.Lead.SfnA
public import RieszChaos.ProofsB.Lead.SfnB
public import RieszChaos.ProofsB.ExactCoulombIdentityTrace
public import RieszChaos.ProofsB.ECKernelRep

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- **L5(1): uniform Schatten-4 bound of the regularised generator `Td`, and of its adjoint.** -/
theorem lead_S4_Td {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ softTimeInterval T0,
      (∃ h : IsSchatten4 (D.ops.Td N t), schatten4Norm (D.ops.Td N t) h ≤ C) ∧
      (∃ h : IsSchatten4 ((D.ops.Td N t)†), schatten4Norm ((D.ops.Td N t)†) h ≤ C) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ec_isProbabilityMeasure_vlasovMeasure_zero D
  obtain ⟨S, hS0, hS⟩ := sfn_S4_of_rep D.base.limiting D.base.hT0 D.base.cutoff
    (ec_frameFields D) D.frame
  refine ⟨S, hS0, fun N hN t ht => ?_⟩
  have hNpos : 0 < N := by omega
  have hR : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  obtain ⟨h, hb⟩ := hS (softCutoffScale σ N) hR t ht (D.ops.Td N t) (D.ops.Td_rep N t ht)
  refine ⟨⟨h, hb⟩, ?_⟩
  have hadj := sd_isSchatten4_adjoint _ h
  refine ⟨hadj, ?_⟩
  rw [sd_schatten4Norm_adjoint_eq _ h]
  exact hb

/-- **L5(2): uniform operator norm of `Ud`** (re-exported). -/
theorem lead_U_norm' {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ softTimeInterval T0,
      ∀ t ∈ softTimeInterval T0, ‖D.ops.Ud N t s‖ ≤ C :=
  sfn_U_norm D

/-- **L5(3): uniform Schatten-4 bound of `Ud N t 0 - 1` and its adjoint, of order `t`.** -/
theorem lead_S4_U {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ softTimeInterval T0,
      (∃ h : IsSchatten4 (D.ops.Ud N t 0 - 1), schatten4Norm (D.ops.Ud N t 0 - 1) h ≤ C * t) ∧
      (∃ h : IsSchatten4 ((D.ops.Ud N t 0 - 1)†),
        schatten4Norm ((D.ops.Ud N t 0 - 1)†) h ≤ C * t) := by
  obtain ⟨C4, hC4, hT4⟩ := lead_S4_Td D
  obtain ⟨M, hM0, hM⟩ := sfn_U_norm D
  have hT0 : 0 < T0 := D.base.hT0
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  refine ⟨C4 * M, mul_nonneg hC4 hM0, fun N hN t ht => ?_⟩
  have hNpos : 0 < N := by omega
  have hTc : ContinuousOn (D.ops.Td N) (softTimeInterval T0) := ec_Td_continuousOn D hNpos
  have hT4f : ∀ s (hs : s ∈ softTimeInterval T0), IsSchatten4 (D.ops.Td N s) :=
    fun s hs => (hT4 N hN s hs).1.choose
  have hT4b : ∀ s (hs : s ∈ softTimeInterval T0),
      schatten4Norm (D.ops.Td N s) (hT4f s hs) ≤ C4 := fun s hs =>
    (hT4 N hN s hs).1.choose_spec
  have hMb : ∀ s ∈ softTimeInterval T0, ‖D.ops.Ud N s 0‖ ≤ M :=
    fun s hs => hM N hN 0 h0 s hs
  have hprop := D.ops.Ud_prop N
  have key := sfn_duhamel_isSchatten4 T0 hT0 (D.ops.Td N) (D.ops.Ud N) hTc
    (fun s hs t' ht' x => hprop.integral_eq s hs t' ht' x)
    (fun s hs t' ht' x => hprop.integrable s hs t' ht' x)
    hC4 hM0 hT4f hT4b hMb t ht
  obtain ⟨h1, h2⟩ := key
  exact ⟨h1, h2⟩

end RieszChaos.ProofsB
