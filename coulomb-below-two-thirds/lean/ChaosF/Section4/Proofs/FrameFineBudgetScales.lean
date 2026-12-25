module
public import ChaosF.Section6.PredDefs
public import RepulsiveChaos.Step.Rest.Scales
public import ChaosF.Section4.Proofs.FrameFineScaleArithmetic

@[expose] public section
namespace ChaosF.Proofs
open Filter
open scoped Topology
open ChaosF.S6

/-- The worst value beta=739/1000 still leaves a strict power
margin for the two aggregate omission scales. -/
theorem frame_fine_omission_rates (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (N : ℕ) (hN : 2≤N) :
    sStar2 E N/scH N≤powScale (-60) N ∧ sStar2 E N/hc' N≤powScale (-60) N := by
  exact frame_fine_scale_arithmetic E.β hE.beta.2 N hN

theorem frame_fine_omission_small (C : ℝ) (hC : 0≤C) (m : ℕ) :
    ∃ n₀ : ℕ, ∀ E : Env,∀ pad Cf cf : ℝ,E.Good pad Cf cf→∀ N≥n₀,2≤N→
    C*logScale N^m*(sStar2 E N/scH N+sStar2 E N/hc' N)≤powScale (-30) N := by
  obtain ⟨n₀,hsmall⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small (2*C) (30*eta) 1 m (by norm_num [eta]) one_pos)
  refine ⟨n₀,?_⟩
  intro E pad Cf cf hE N hN hN2
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hL : 0≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply Real.log_nonneg
    have h : (2:ℝ)≤N := by exact_mod_cast hN2
    linarith
  obtain ⟨h₁,h₂⟩ := frame_fine_omission_rates E hE N hN2
  calc
    _ ≤ C*logScale N^m*(2*powScale (-60) N) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((2*C)*logScale N^m*(N:ℝ)^(-(30*eta)))*powScale (-30) N := by
      have he : (N:ℝ)^(-(30*eta))*powScale (-30) N=powScale (-60) N := by
        unfold powScale; rw [←Real.rpow_add hn]; congr 1 <;> norm_num [eta]
      rw [←he]; ring
    _ ≤ _ := by
      unfold logScale
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hsmall N hN)
        (show 0≤powScale (-30) N by unfold powScale; positivity)

end ChaosF.Proofs
