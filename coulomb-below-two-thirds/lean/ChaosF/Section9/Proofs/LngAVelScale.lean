module

public import ChaosF.Section9.Proofs.LngAVisitOne
public import ChaosF.Section7.Proofs.PthScales

/-! # Absorbing the mesh and velocity enlargements for a prescribed list -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9

lemma lngA_vel_scale (Cf C κ : ℝ) (hc : 0 < C) (hk : 0 < κ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      max 1 Cf * (4 * sc xT N) ≤ 1 / 21 ∧ 1 ≤ likelihoodScale N / logScale N ∧
      ∀ V R : ℝ, 0 ≤ V → 0 ≤ R → R ≤ 2 * V →
        let K := (N : ℝ) ^ (κ / 20)
        (N : ℝ) ^ (κ / 2) * (C * (K + 1) ^ 4 * ((K + 1) * R) ^ 3 * 16) ≤
          (N : ℝ) ^ κ * V ^ 3 := by
  have hCf : 0 < max 1 Cf := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨Na,ha⟩ := tube_xT_small (1 / (84 * max 1 Cf)) (by positivity)
  obtain ⟨Nb,hb⟩ := pth_log_small 1 (100315 * eta) 1 (by norm_num [eta])
  obtain ⟨Nc,hc'⟩ := sp_absorb (16384 * C) (3 * κ / 20) (by linarith)
  refine ⟨Na + Nb + Nc, ?_⟩
  intro N hn hN
  have h₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le h₁
  refine ⟨?_,?_,?_⟩
  · have h := (le_div_iff₀ (by positivity : 0 < 84 * max 1 Cf)).mp (ha N (by omega))
    linarith
  · have hl : 0 < logScale N := zero_lt_one.trans_le (vc_L_ge_one hN)
    have hs := hb N (by omega)
    rw [pow_one, one_mul, div_le_iff₀ (Real.rpow_pos_of_pos hp _)] at hs
    apply (one_le_div hl).mpr
    change logScale N ≤ (N : ℝ) ^ (100315 * eta)
    linarith
  intro V R hV hR hle K
  have hK : 1 ≤ K := Real.one_le_rpow h₁ (by positivity)
  have hsmall : (16384 * C) * ((N : ℝ) ^ (κ / 2) * K ^ 7) ≤ (N : ℝ) ^ κ := by
    refine (mul_le_mul_of_nonneg_right (hc' N (by omega)) (by positivity :
      0 ≤ (N : ℝ) ^ (κ / 2) * K ^ 7)).trans_eq ?_
    unfold K
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, ← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  have h2 : K + 1 ≤ 2 * K := by linarith
  calc
    _ ≤ (N : ℝ) ^ (κ / 2) * (C * (2 * K) ^ 4 * (2 * K * (2 * V)) ^ 3 * 16) := by
      gcongr
    _ = (16384 * C) * ((N : ℝ) ^ (κ / 2) * K ^ 7) * V ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)

end ChaosF.Proofs
