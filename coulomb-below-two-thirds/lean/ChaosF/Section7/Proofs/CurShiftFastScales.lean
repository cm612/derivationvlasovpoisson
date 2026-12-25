module
public import ChaosF.Section6.Proofs.PairCapScales
public import ChaosF.Section7.Proofs.CurCapScale

@[expose] public section
namespace ChaosF.Proofs
open S6 S7

/-- The two velocity-perturbation margins needed by the fine secant
occupation bound are strictly smaller than those needed for a cap. -/
theorem cur_shift_fast_scales (Cf : ℝ) : ∃ N₀ : ℕ, ∀ N≥N₀,
    2*Cf*scTau N≤scBf N/8 ∧ 2*Cf*scTau N+2*(scRf N/scTau N)≤scBf N/4 := by
  obtain ⟨N₁,h₁⟩ := cap_small_power (10194*eta) (1/(16*max 1 Cf)) (by norm_num [eta]) (by positivity)
  obtain ⟨N₂,h₂⟩ := cap_small_power (311725*eta) (1/16) (by norm_num [eta]) (by norm_num)
  refine ⟨N₁+N₂+2,?_⟩
  intro N hN
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hb : 0<scBf N := Real.rpow_pos_of_pos hn _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have he₁ : scTau N/scBf N=(N:ℝ)^(-(10194*eta)) := by
    unfold scTau scBf powScale
    rw [←Real.rpow_sub hn]
    congr 1; push_cast; ring
  have he₂ : scRf N/scTau N/scBf N=(N:ℝ)^(-(311725*eta)) := by
    unfold scRf scTau scBf powScale
    rw [←Real.rpow_sub hn,←Real.rpow_sub hn]
    congr 1; push_cast; ring
  have ha := (div_le_iff₀ hb).mp (he₁ ▸ h₁ N (by omega))
  have hc := (div_le_iff₀ hb).mp (he₂ ▸ h₂ N (by omega))
  have hC : 0<max 1 Cf := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hv : 2*Cf*scTau N≤scBf N/8 := calc
    _ ≤ 2*max 1 Cf*scTau N := by gcongr; exact le_max_right _ _
    _ ≤ 2*max 1 Cf*(1/(16*max 1 Cf)*scBf N) := by gcongr
    _ = _ := by field_simp; ring
  exact ⟨hv,by linarith⟩

/-- Two frozen single-label displacements satisfy the tighter
velocity and position allowance simultaneously. -/
theorem cur_shift_frozen_small (C : ℝ) (m : ℕ) : ∃ N₀ : ℕ,∀ N≥N₀,2≤N→
    ∀ L : Restart N,L.InnerL→
      0<L.I.h ∧ 0<dCur L ∧
      2*C*logScale N^m*dCur L≤scRf N ∧
      2*C*logScale N^m*dCur L≤L.I.h*scBf N/8 := by
  obtain ⟨N₀,hN₀⟩ := cur_shift_small (4*C) m
  refine ⟨N₀,?_⟩
  intro N hN hN₂ L hI
  obtain ⟨hh,hd,hR,hb⟩ := hN₀ N hN hN₂ L hI
  have hRf : 0<scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  refine ⟨hh,hd,?_,?_⟩ <;> linarith

end ChaosF.Proofs
