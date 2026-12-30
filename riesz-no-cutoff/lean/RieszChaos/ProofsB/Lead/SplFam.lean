module

public import RieszChaos.ProofsB.Lead.SplLead
public import RieszChaos.ProofsB.Lead.SfnB
public import RieszChaos.ProofsB.Lead.FamDefs

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- **Lead family.** Uniform constants `M, C, κ` and, for every `δ ∈ (0,1]`, a `LeadFamily`
structure for `Td N` and `Ud N · 0` on `[0, T0]` with remainder size `C δ^κ`. -/
theorem lead_family {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) :
    ∃ M C κ : ℝ, 1 ≤ M ∧ 0 ≤ C ∧ 0 < κ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → softCutoffScale σ N ≤ δ →
        LeadFamily (D.ops.Td N) (fun s => D.ops.Ud N s 0) T0 M K (C * δ ^ κ) := by
  have hT0 : 0 < T0 := D.base.hT0
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hT0mem : T0 ∈ softTimeInterval T0 := ⟨hT0.le, le_rfl⟩
  obtain ⟨Cs, hCs0, hS4⟩ := lead_S4_Td D
  obtain ⟨CU, hCU0, hU⟩ := sfn_U_norm D
  obtain ⟨CX, hCX0, hX⟩ := lead_S4_U D
  obtain ⟨C, hC0, hsplit⟩ := spl_split_quarter D
  have hMT : T0 ≤ T0 + 1 + CU + Cs + CX := by linarith
  have hMCU : CU ≤ T0 + 1 + CU + Cs + CX := by linarith
  have hMCs : Cs ≤ T0 + 1 + CU + Cs + CX := by linarith
  have hMCX : CX ≤ T0 + 1 + CU + Cs + CX := by linarith
  refine ⟨T0 + 1 + CU + Cs + CX, C, (1 : ℝ) / 4, by linarith, hC0, by norm_num, ?_⟩
  intro δ hδ hδ1
  obtain ⟨K, hK0, hK⟩ := hsplit δ hδ hδ1
  refine ⟨K, hK0, fun N hN hdN => ?_⟩
  have hNpos : 0 < N := by omega
  have hTc := ec_Td_continuousOn D hNpos
  have hUd := D.ops.Ud_prop N
  refine ⟨hT0, hMT, by linarith, hK0, mul_nonneg hC0 (Real.rpow_nonneg hδ.le _), hTc, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- continuity of s ↦ Ud N s 0 x
    intro x
    exact (sfn_U_continuousOn_apply T0 hT0 (D.ops.Td N) (D.ops.Ud N) hUd.integrable
      hUd.integral_eq hT0mem x)
  · -- Duhamel equation
    intro s hs x
    exact hUd.integral_eq 0 h0 s hs x
  · -- uniform operator bound
    intro s hs
    exact (hU N hN 0 h0 s hs).trans hMCU
  · -- lower bound via the inverse propagator
    intro s hs x
    have hc := hUd.composition 0 h0 s hs 0 h0
    have hid := hUd.identity 0 h0
    have h1 : D.ops.Ud N 0 s (D.ops.Ud N s 0 x) = x := by
      have := congrArg (fun L : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) =>
        L x) (hc.trans hid)
      simpa using this
    calc ‖x‖ = ‖D.ops.Ud N 0 s (D.ops.Ud N s 0 x)‖ := by rw [h1]
      _ ≤ ‖D.ops.Ud N 0 s‖ * ‖D.ops.Ud N s 0 x‖ := (D.ops.Ud N 0 s).le_opNorm _
      _ ≤ (T0 + 1 + CU + Cs + CX) * ‖D.ops.Ud N s 0 x‖ :=
          mul_le_mul_of_nonneg_right ((hU N hN s hs 0 h0).trans hMCU) (norm_nonneg _)
  · -- Schatten-4 bound of Td
    intro s hs
    obtain ⟨⟨h, hh⟩, _⟩ := hS4 N hN s hs
    exact ⟨h, hh.trans hMCs⟩
  · intro s hs
    obtain ⟨_, ⟨h, hh⟩⟩ := hS4 N hN s hs
    exact ⟨h, hh.trans hMCs⟩
  · -- Schatten-4 bound of Ud N s 0 - 1
    intro s hs
    obtain ⟨⟨h, hh⟩, _⟩ := hX N hN s hs
    exact ⟨h, hh.trans (mul_le_mul_of_nonneg_right hMCX hs.1)⟩
  · intro s hs
    obtain ⟨_, ⟨h, hh⟩⟩ := hX N hN s hs
    exact ⟨h, hh.trans (mul_le_mul_of_nonneg_right hMCX hs.1)⟩
  · -- splitting
    intro s hs
    exact hK N hN hdN s hs

end RieszChaos.ProofsB
