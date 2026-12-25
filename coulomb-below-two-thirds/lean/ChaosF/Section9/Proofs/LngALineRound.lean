module

public import ChaosF.Section9.Proofs.LngACentreLine
public import ChaosF.Section9.Proofs.LngACentreGrid
public import ChaosF.Section9.Proofs.LngCLaunchLinear

/-! # Rounding the target and the centre in the single-source count -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Set

lemma lngA_line_round {N m : ℕ} (hN : 2 ≤ N) (z : Phase) (hz : ‖z‖ ≤ (N : ℝ)^m) :
    ∃ w ∈ lngA_centre_grid N (m+1), ‖z-w‖ ≤ sc (-1) N := by
  have h₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := by linarith
  have he := vc_eps_pos hN (m+1)
  obtain ⟨w,hw,hd,_⟩ := vc_approx_phase (R := (N : ℝ)^(m+1+2)) he
    (hz.trans (pow_le_pow_right₀ h₁ (by omega)))
  refine ⟨w,hw,hd.trans ?_⟩
  have h := (vc_eps_facts hN (m+1)).1
  have hn : (N : ℝ) ≤ (N : ℝ)^(m+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ h₁ (show 1 ≤ m+1 by omega)
  unfold sc
  rw [Real.rpow_neg_one, ← one_div]
  exact (show vc_eps N (m+1) ≤ 1/((N : ℝ)^(m+1)) by linarith).trans
    (div_le_div_of_nonneg_left zero_le_one hp hn)

lemma lngA_line_mem (z w c d y : Phase) (H r V ε a b : ℝ)
    (hH : 0 < H) (hz : ‖z-w‖ ≤ ε) (hc : ‖c-d‖ ≤ ε)
    (hv : a + ε ≤ V) (hr : b + ε + 2*H*ε ≤ r)
    (hm : ‖Sparse.mark H 0 0 y - c‖ ≤ a) (u : ℝ) (hu : u ∈ Icc 0 (2*H))
    (hl : ‖y.1 - (z.1 + u • (z.2 - y.2))‖ ≤ b) :
    y ∈ lngA_line w (H • d.1,d.2) H r V := by
  have hmd := (norm_sub_le_norm_sub_add_norm_sub (Sparse.mark H 0 0 y) c d).trans
    ((add_le_add hm hc).trans hv)
  have hx := (norm_fst_le _).trans hmd
  refine ⟨(norm_snd_le _).trans hmd,?_,u,hu,?_⟩
  · simp only [Prod.fst_sub,Sparse.mark,sub_self,zero_smul,sub_zero] at hx
    have h : ‖H • (H⁻¹ • y.1 - d.1)‖ ≤ H * V := by
      rw [norm_smul,Real.norm_of_nonneg hH.le]
      exact mul_le_mul_of_nonneg_left hx hH.le
    rw [smul_sub,smul_inv_smul₀ hH.ne'] at h
    exact h
  · have h₁ : ‖z.1-w.1‖ ≤ ε := (norm_fst_le _).trans hz
    have h₂ : ‖z.2-w.2‖ ≤ ε := (norm_snd_le _).trans hz
    have h₃ : ‖u • (z.2-w.2)‖ ≤ 2*H*ε := by
      rw [norm_smul, Real.norm_of_nonneg hu.1]
      exact mul_le_mul hu.2 h₂ (norm_nonneg _) (by positivity)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (z.1 + u • (z.2 - y.2)) _).trans ?_
    rw [show z.1 + u • (z.2 - y.2) - (w.1 + u • (w.2 - y.2)) =
      (z.1 - w.1) + u • (z.2 - w.2) by simp only [smul_sub]; abel]
    refine (add_le_add hl ((norm_add_le _ _).trans (add_le_add h₁ h₃))).trans ?_
    rwa [← add_assoc]

end ChaosF.Proofs
