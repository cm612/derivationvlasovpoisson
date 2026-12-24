module
public import ChaosF.Section6.PredDefs

@[expose] public section
namespace ChaosF.Proofs
open Filter
open scoped Topology
open ChaosF.S6

theorem cap_small_power (a d : ℝ) (ha : 0 < a) (hd : 0 < d) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (N : ℝ) ^ (-a) ≤ d := by
  have ht := (tendsto_rpow_neg_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact eventually_atTop.mp (ht.eventually (eventually_le_nhds hd))

theorem cap_scales (Cf : ℝ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ β : ℝ, BetaRange β →
    0 < coreRadius β N ∧ 0 < scRho N ∧ 0 < scRf N ∧ 0 < scTau N ∧ 0 < scBf N ∧
    coreRadius β N ≤ scRho N ∧ scRho N ≤ scRf N ∧
    2 * Cf * scTau N + 2 * (scRf N / scTau N) ≤ scBf N / 2 ∧
    3 * scRf N ≤ scBf N := by
  obtain ⟨N₁,hN₁⟩ := cap_small_power (10194*eta) (1/(8*max 1 Cf)) (by unfold eta; norm_num) (by positivity)
  obtain ⟨N₂,hN₂⟩ := cap_small_power (311725*eta) (1/8) (by unfold eta; norm_num) (by norm_num)
  refine ⟨max 1 (max N₁ N₂),?_⟩
  intro N hN β hβ
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 : 0 < (N : ℝ) := by linarith
  have he : 0 < coreRadius β N := Real.rpow_pos_of_pos hn0 _
  have hrho : 0 < scRho N := Real.rpow_pos_of_pos hn0 _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn0 _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn0 _
  have hb : 0 < scBf N := Real.rpow_pos_of_pos hn0 _
  have heR : coreRadius β N ≤ scRho N := by
    unfold coreRadius scRho powScale
    apply Real.rpow_le_rpow_of_exponent_le hn
    unfold eta
    norm_num
    linarith [hβ.1]
  have hrR : scRho N ≤ scRf N := by
    unfold scRho scRf powScale
    exact Real.rpow_le_rpow_of_exponent_le hn (by unfold eta; norm_num)
  have h₁ : scTau N / scBf N = (N:ℝ)^(-(10194*eta)) := by
    unfold scTau scBf powScale
    rw [← Real.rpow_sub hn0]
    congr 1
    push_cast
    ring
  have h₂ : scRf N / scTau N / scBf N = (N:ℝ)^(-(311725*eta)) := by
    unfold scRf scTau scBf powScale
    rw [← Real.rpow_sub hn0,← Real.rpow_sub hn0]
    congr 1
    push_cast
    ring
  have h₁' := (div_le_iff₀ hb).mp (h₁ ▸ hN₁ N (by omega))
  have h₂' := (div_le_iff₀ hb).mp (h₂ ▸ hN₂ N (by omega))
  have hC : 0 < max 1 Cf := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC' : 2*Cf*scTau N ≤ scBf N/4 := by
    calc
      _ ≤ 2*max 1 Cf*scTau N := by gcongr; exact le_max_right _ _
      _ ≤ 2*max 1 Cf*((1/(8*max 1 Cf))*scBf N) := by gcongr
      _ = _ := by field_simp [hC.ne']; norm_num
  refine ⟨he,hrho,hR,hτ,hb,heR,hrR,by linarith,?_⟩
  have hτ1 : scTau N ≤ 1 := by
      unfold scTau powScale
      exact (Real.rpow_le_rpow_of_exponent_le hn (by unfold eta; norm_num : ((-100194:ℤ):ℝ)*eta ≤ 0)).trans_eq (Real.rpow_zero _)
  have h : scRf N ≤ scBf N/8 := by
      have h' := mul_le_mul_of_nonneg_right h₂' hτ.le
      rw [div_mul_cancel₀ _ hτ.ne'] at h'
      exact h'.trans ((mul_le_of_le_one_right (show 0 ≤ (1/8:ℝ)*scBf N by positivity) hτ1).trans_eq (by ring))
  linarith
end ChaosF.Proofs
