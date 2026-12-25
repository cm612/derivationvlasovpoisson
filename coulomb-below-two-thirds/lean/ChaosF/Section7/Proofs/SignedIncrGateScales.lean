module

public import ChaosF.Section6.Proofs.GuardScales

@[expose] public section
namespace ChaosF.S7
open Filter S6 ChaosF.Proofs

/-- A logarithmic row budget times (N^{-2ζ}) still fits the
(N^{-ζ}) predictor guard on the positive multiplier gate. -/
theorem signed_incr_gate_scales (Cf C K : ℝ) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      gz 1 N*(2*gz (-3) N+K*(C*logScale N^m)/gz 2 N+4*Cf*scTau N^2) ≤ 1 := by
  obtain ⟨N₆,hN₆⟩ := cap_small_power (2*(eta/50)) (1/6)
    (by unfold eta; norm_num) (by norm_num)
  obtain ⟨N₇,hN₇⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small (K*C) (eta/50) (1/3) m
      (by unfold eta; norm_num) (by norm_num))
  obtain ⟨N₈,hN₈⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small (4*Cf) (200388*eta-eta/50) (1/3) 0
      (by unfold eta; norm_num) (by norm_num))
  refine ⟨max N₆ (max N₇ N₈),?_⟩
  intro N hN hN2
  have hn : 0<N := by omega
  have hn0 : 0<(N:ℝ) := by exact_mod_cast hn
  have hpow : gz (-2) N=(N:ℝ)^(-(2*(eta/50))) := by unfold gz; congr 1; ring
  have hg6 : gz (-2) N ≤ 1/6 := by rw [hpow]; exact hN₆ N (by omega)
  have hpow' : gz (-1) N=(N:ℝ)^(-(eta/50)) := by unfold gz; congr 1; ring
  have h7 : K*(C*logScale N^m)*gz (-1) N ≤ 1/3 := by
    rw [hpow']
    have hh := hN₇ N (by omega)
    simpa [logScale,mul_assoc] using hh
  have hpτ : gz 1 N * scTau N^2=(N:ℝ)^(-(200388*eta-eta/50)) := by
    unfold gz scTau powScale
    rw [←Real.rpow_mul_natCast hn0.le,←Real.rpow_add hn0]
    congr 1
    push_cast
    ring
  have h8 : 4*Cf*(gz 1 N*scTau N^2) ≤ 1/3 := by
    rw [hpτ]
    simpa using hN₈ N (by omega)
  have hA : gz 1 N*gz (-3) N=gz (-2) N := by rw [guard_gz_add N hn]; norm_num
  have hB : gz 1 N/gz 2 N=gz (-1) N := by rw [guard_gz_div N hn]; norm_num
  have he : gz 1 N*(2*gz (-3) N+K*(C*logScale N^m)/gz 2 N+4*Cf*scTau N^2) =
      2*gz (-2) N+K*(C*logScale N^m)*gz (-1) N+4*Cf*(gz 1 N*scTau N^2) := by
    calc
      _ = 2*(gz 1 N*gz (-3) N)+K*(C*logScale N^m)*(gz 1 N/gz 2 N)+4*Cf*(gz 1 N*scTau N^2) := by ring
      _ = _ := by rw [hA,hB]
  rw [he]
  linarith

end ChaosF.S7
