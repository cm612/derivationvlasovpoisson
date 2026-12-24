module
public import ChaosF.Section6.Proofs.CoarseScales

@[expose] public section
namespace ChaosF.Proofs
open ChaosF.S6

/-- A velocity cap slightly above the likelihood scale, but still below
the saving of the radius-R encounter probability. -/
noncomputable def coarseSpeedCap (N : ℕ) := powScale 102000 N
noncomputable def coarseEdgeBound (N : ℕ) := powScale (-1001000) N

theorem coarse_forest_scale (A C M : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      16*M*((A*scRf N)^3+scTau N*(A*scRf N)^2*(coarseSpeedCap N+C*scTau N)) ≤ coarseEdgeBound N := by
  let D := 16*M*(A^3+A^2*(1+C))
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨N₀,hN₀⟩ := cap_small_power (1032*eta) (1/max 1 D) (by norm_num [eta]) (by positivity)
  refine ⟨N₀,?_⟩
  intro N hN hn
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 : 0 < (N:ℝ) := by linarith
  obtain ⟨hR,_,hτ,hτ1, _⟩ := coarse_scale_bounds N hn
  have hU : 1 ≤ coarseSpeedCap N := Real.one_le_rpow hn1 (by norm_num [eta])
  have hRt : scRf N ≤ scTau N := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hRU : scRf N ≤ scTau N*coarseSpeedCap N := hRt.trans (by simpa using mul_le_mul_of_nonneg_left hU hτ.le)
  have hCU : coarseSpeedCap N+C*scTau N ≤ (1+C)*coarseSpeedCap N := by
    have htu : scTau N ≤ coarseSpeedCap N := hτ1.trans hU
    calc
      _ ≤ coarseSpeedCap N+C*coarseSpeedCap N := add_le_add le_rfl (mul_le_mul_of_nonneg_left htu hC)
      _ = _ := by ring
  have hsmall : D * (N:ℝ)^(-(1032*eta)) ≤ 1 := by
    calc
      _ ≤ max 1 D * (N:ℝ)^(-(1032*eta)) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ max 1 D*(1/max 1 D) := mul_le_mul_of_nonneg_left (hN₀ N hN) (by positivity)
      _ = 1 := by field_simp
  have he : scTau N*scRf N^2*coarseSpeedCap N = (N:ℝ)^(-(1032*eta))*coarseEdgeBound N := by
    unfold scTau scRf coarseSpeedCap coarseEdgeBound powScale
    rw [←Real.rpow_mul_natCast hn0.le,←Real.rpow_add hn0,←Real.rpow_add hn0,←Real.rpow_add hn0]
    congr 1
    norm_num [eta]
  calc
    _ = 16*M*(A^3*scRf N^2*scRf N+(scTau N*(A*scRf N)^2)*(coarseSpeedCap N+C*scTau N)) := by ring
    _ ≤ 16*M*(A^3*scRf N^2*(scTau N*coarseSpeedCap N)+(scTau N*(A*scRf N)^2)*((1+C)*coarseSpeedCap N)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hRU (by positivity)) (mul_le_mul_of_nonneg_left hCU (by positivity))) (by positivity)
    _ = D*(scTau N*scRf N^2*coarseSpeedCap N) := by unfold D; ring
    _ = (D*(N:ℝ)^(-(1032*eta)))*coarseEdgeBound N := by rw [he,←mul_assoc]
    _ ≤ 1*coarseEdgeBound N := mul_le_mul_of_nonneg_right hsmall (by unfold coarseEdgeBound powScale; positivity)
    _ = _ := one_mul _

theorem coarse_tree_scale :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      Real.exp 1*((N:ℝ)^(2000+1:ℕ)*(2000+1:ℝ)^2000*coarseEdgeBound N^2000) ≤ Real.exp (-1) := by
  let D := Real.exp 1*(2000+1:ℝ)^2000
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨N₀,hN₀⟩ := cap_small_power 1 (Real.exp (-1)/D) (by norm_num) (by positivity)
  refine ⟨N₀,?_⟩
  intro N hN hn
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have he : (N:ℝ)^(2000+1:ℕ)*coarseEdgeBound N^2000 = (N:ℝ)^(-1:ℝ) := by
    unfold coarseEdgeBound powScale
    rw [←Real.rpow_mul_natCast hn0.le,←Real.rpow_natCast,←Real.rpow_add hn0]
    congr 1
    norm_num [eta]
  calc
    _ = D*((N:ℝ)^(2000+1:ℕ)*coarseEdgeBound N^2000) := by unfold D; ring
    _ = D*(N:ℝ)^(-1:ℝ) := by rw [he]
    _ ≤ D*(Real.exp (-1)/D) := mul_le_mul_of_nonneg_left (hN₀ N hN) hD.le
    _ = _ := by field_simp
end ChaosF.Proofs
