module
public import ChaosF.Section6.Proofs.PairCapScales
public import ChaosF.Setting.Scales

@[expose] public section
namespace ChaosF.Proofs

theorem regular_speed_small (Cf : ℝ) (hCf : 0<Cf) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N → 8*scds N+Cf*scH N≤1 := by
  obtain ⟨n₁,h₁⟩ := cap_small_power 0.130440 (1/16) (by norm_num) (by norm_num)
  obtain ⟨n₂,h₂⟩ := cap_small_power 0.260880 (1/(2*Cf)) (by norm_num) (by positivity)
  refine ⟨max n₁ n₂,?_⟩
  intro N hN hN2
  have hds : scds N=(N:ℝ)^(-0.130440:ℝ) := by unfold scds powScale; congr 1; norm_num [eta]
  have hh : scH N=(N:ℝ)^(-0.260880:ℝ) := by unfold scH powScale; congr 1; norm_num [eta]
  rw [hds,hh]
  have h₁' := h₁ N (by omega)
  have h₂' : Cf*(N:ℝ)^(-0.260880:ℝ)≤1/2 := by
    refine (mul_le_mul_of_nonneg_left (h₂ N (by omega)) hCf.le).trans_eq ?_
    field_simp
  linarith
end ChaosF.Proofs
