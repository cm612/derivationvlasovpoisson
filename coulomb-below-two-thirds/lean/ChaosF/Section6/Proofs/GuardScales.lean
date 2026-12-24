module
public import ChaosF.Section6.Proofs.GuardRows
public import RepulsiveChaos.Step.Rest.Scales

@[expose] public section
namespace ChaosF.Proofs
open Set Filter
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem guard_gz_add (N : ℕ) (hN : 0 < N) (i j : ℝ) : gz i N*gz j N=gz (i+j) N := by
  unfold gz
  rw [←Real.rpow_add (by exact_mod_cast hN)]
  congr 1
  ring

theorem guard_gz_div (N : ℕ) (hN : 0 < N) (i j : ℝ) : gz i N/gz j N=gz (i-j) N := by
  unfold gz
  rw [←Real.rpow_sub (by exact_mod_cast hN)]
  congr 1
  ring

theorem guard_K (Bs : ℕ → ℝ) : 0  <  (125+8*max 0 (Bs 0)+1000*max 0 (Bs 1)) := by positivity

theorem guards_scales (Cf C : ℝ) (m : ℕ) (Bs : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → Real.exp (max 1 Cf*scTau N) ≤ 2 ∧
      4*scRf N ≤ 2*scYf N ∧ 4*scRf N ≤ 2*scYv N ∧ 4*scRf N ≤ 2*scUv N ∧
      gz 2 N*(2000/gz 4 N) ≤ 1 ∧
      gz 1 N*(2*gz (-3) N+(125+8*max 0 (Bs 0)+1000*max 0 (Bs 1))*(C*logScale N^m)/gz 3 N +4*Cf*scTau N^2) ≤ 1 := by
  obtain ⟨N₁,hN₁⟩ := nc_small_scales Cf
  obtain ⟨N₂,hN₂⟩ := cap_small_power (186919*eta) (1/2) (by unfold eta; norm_num) (by norm_num)
  obtain ⟨N₃,hN₃⟩ := cap_small_power (220919*eta) (1/2) (by unfold eta; norm_num) (by norm_num)
  obtain ⟨N₄,hN₄⟩ := cap_small_power (491919*eta) (1/2) (by unfold eta; norm_num) (by norm_num)
  obtain ⟨N₅,hN₅⟩ := cap_small_power (2*(eta/50)) (1/2000) (by unfold eta; norm_num) (by norm_num)
  obtain ⟨N₆,hN₆⟩ := cap_small_power (2*(eta/50)) (1/6) (by unfold eta; norm_num) (by norm_num)
  let K := 125+8*max 0 (Bs 0)+1000*max 0 (Bs 1)
  obtain ⟨N₇,hN₇⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (K*C) (2*(eta/50)) (1/3) m
    (by unfold eta; norm_num) (by norm_num))
  obtain ⟨N₈,hN₈⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (4*Cf) (200388*eta-eta/50) (1/3) 0
    (by unfold eta; norm_num) (by norm_num))
  refine ⟨max N₁ (max N₂ (max N₃ (max N₄ (max N₅ (max N₆ (max N₇ N₈)))))),?_⟩
  intro N hN hN2
  have hn : 0 < N := by omega
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast hn
  have hYf : 0 < scYf N := Real.rpow_pos_of_pos hn0 _
  have hYv : 0 < scYv N := Real.rpow_pos_of_pos hn0 _
  have hUv : 0 < scUv N := Real.rpow_pos_of_pos hn0 _
  have e₂ : scRf N/scYf N=(N:ℝ)^(-(186919*eta)) := by
    unfold scRf scYf powScale; rw [←Real.rpow_sub hn0]; congr 1; push_cast; ring
  have e₃ : scRf N/scYv N=(N:ℝ)^(-(220919*eta)) := by
    unfold scRf scYv powScale; rw [←Real.rpow_sub hn0]; congr 1; push_cast; ring
  have e₄ : scRf N/scUv N=(N:ℝ)^(-(491919*eta)) := by
    unfold scRf scUv powScale; rw [←Real.rpow_sub hn0]; congr 1; push_cast; ring
  have hf := (div_le_iff₀ hYf).mp (e₂ ▸ hN₂ N (by omega))
  have hy := (div_le_iff₀ hYv).mp (e₃ ▸ hN₃ N (by omega))
  have hu := (div_le_iff₀ hUv).mp (e₄ ▸ hN₄ N (by omega))
  have hpow : gz (-2) N=(N:ℝ)^(-(2*(eta/50))) := by unfold gz; congr 1; ring
  have hg5 : gz (-2) N ≤ 1/2000 := by rw [hpow]; exact hN₅ N (by omega)
  have hg6 : gz (-2) N ≤ 1/6 := by rw [hpow]; exact hN₆ N (by omega)
  refine ⟨(hN₁ N (by omega)).1,by linarith,by linarith,by linarith,?_,?_⟩
  · rw [show gz 2 N*(2000/gz 4 N)=2000*(gz 2 N/gz 4 N) by ring,guard_gz_div N hn]
    norm_num at hg5 ⊢
    linarith
  · have h7 : K*(C*logScale N^m)*gz (-2) N ≤ 1/3 := by
      rw [hpow]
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
    have he : gz 1 N*(2*gz (-3) N+K*(C*logScale N^m)/gz 3 N+4*Cf*scTau N^2) =
      2*gz (-2) N+K*(C*logScale N^m)*gz (-2) N+4*Cf*(gz 1 N*scTau N^2) := by
      have haeq : gz 1 N*gz (-3) N=gz (-2) N := by rw [guard_gz_add N hn]; norm_num
      have hdeq : gz 1 N/gz 3 N=gz (-2) N := by rw [guard_gz_div N hn]; norm_num
      calc
        _ = 2*(gz 1 N*gz (-3) N)+K*(C*logScale N^m)*(gz 1 N/gz 3 N)+4*Cf*(gz 1 N*scTau N^2) := by ring
        _ = _ := by rw [haeq,hdeq]
    change gz 1 N*(2*gz (-3) N+K*(C*logScale N^m)/gz 3 N+4*Cf*scTau N^2) ≤ 1
    rw [he]
    linarith
end ChaosF.Proofs
