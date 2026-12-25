module

public import ChaosF.Section7.Proofs.SignedIncrAbsoluteScales
public import ChaosF.Section7.Proofs.SignedIncrSuffixScales
public import ChaosF.Section6.Proofs.ProbeNearIdentity

@[expose] public section
namespace ChaosF.S7
open Set Filter S6 ChaosF.Proofs

theorem signed_restore_gz_absorb (N : ℕ) (hN : 2 ≤ N) (β : ℝ) (hβ : BetaRange β) :
    1 ≤ gz 2 N ∧ gz 2 N ≤ scRf N/coreRadius β N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have h₁ : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hgz : gz 2 N=(N:ℝ)^(2*(eta/50)) := by unfold gz; norm_num
  have hR : scRf N=(N:ℝ)^(-0.501919:ℝ) := by norm_num [scRf,powScale,eta]
  rw [hgz,hR,coreRadius,←Real.rpow_sub hn]
  exact ⟨Real.one_le_rpow h₁ (by norm_num [eta]),
    Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num [eta]; have := hβ.1; linarith)⟩

theorem signed_restore_budget_small (C D : ℝ) (m : ℕ) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → 250000/gz 2 N*(C*logScale N^m) ≤ D := by
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small (250000*C) (2*(eta/50)) D m (by norm_num [eta]) hD)
  refine ⟨N₀,?_⟩
  intro N hN hN₂
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have he : (gz 2 N)⁻¹=(N:ℝ)^(-(2*(eta/50))) := by
    unfold gz
    rw [←Real.rpow_neg hn.le]
  calc
    _ = (250000*C)*logScale N^m*(gz 2 N)⁻¹ := by ring
    _ ≤ D := he ▸ h₀ N hN

theorem signed_restore_small_offset_scales (Cf pad : ℝ) (hpad : 0 < pad) (Bs : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      scTau N ≤ min 1 (pad/2) ∧ scBf N ≤ 1 ∧ 8*scRf N ≤ scBf N ∧
      Real.exp (max 1 Cf*scTau N) ≤ 2 ∧
      4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4 ∧
      2*Cf*scTau N ≤ scBf N/4 := by
  obtain ⟨N₁,h₁⟩ := probe_scales Cf 2 (by norm_num) Bs
  obtain ⟨N₂,h₂⟩ := cap_small_power (100194*eta) (min 1 (pad/2))
    (by norm_num [eta]) (lt_min zero_lt_one (by positivity))
  obtain ⟨N₃,h₃⟩ := cap_small_power 0.411919 (1/8) (by norm_num) (by norm_num)
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro N hN hN₂
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hτ : scTau N ≤ min 1 (pad/2) := by
    have he : scTau N = (N:ℝ)^(-(100194*eta)) := by norm_num [scTau,powScale]
    rw [he]
    exact h₂ N (by omega)
  have hb : scBf N=(N:ℝ)^(-0.09:ℝ) := by norm_num [scBf,powScale,eta]
  have hR : scRf N=(N:ℝ)^(-0.501919:ℝ) := by norm_num [scRf,powScale,eta]
  have hbr : scRf N/scBf N≤1/8 := by
    rw [hb,hR,←Real.rpow_sub hn]
    norm_num
    convert h₃ N (by omega) using 1 <;> norm_num
  have ⟨hexp,hgeom,_,hvel⟩ := h₁ N (by omega) hN₂
  exact ⟨hτ,hb ▸ Real.rpow_le_one_of_one_le_of_nonpos hN' (by norm_num : (-0.09:ℝ)≤0),
    by have hh := (div_le_iff₀ (by rw [hb]; positivity : 0<scBf N)).mp hbr; linarith,
    hexp,hgeom,hvel⟩

end ChaosF.S7
