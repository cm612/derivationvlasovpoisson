module

public import RieszChaos.ProofsB.SignCore.SgeDetGood
public import RieszChaos.ProofsB.SignCore.SgeDetSgm
public import RieszChaos.ProofsB.Cut.PathTrial

/-! # The diagonal determinant margin on the trial neighbourhood -/

@[expose] public section

open Set Filter
open scoped Topology

namespace RieszChaos.ProofsB

set_option maxHeartbeats 790000 in
theorem sge_det_neighbourhood_rate (D : CutTrial) (r : ℕ) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hQ₂ : ∀ N : ℕ, 1 ≤ N → ∃ Q : PredictionScaledForceDerivInput D.α D.χ D.row N
      (signB D.row N) 2, Q.C 2 ≤ C₂) :
    ∀ᶠ n : ℕ in atTop, ∀ δ δ₀ : ℝ, ∀ N₁ : ℕ,
      (∀ (p : SgmPar D r N₁), ∀ x ∈ sgmU (2 * δ) δ₀ p,
        sgmZ p x ∈ cut_tri_good_marks D p.s p.N δ₀) →
      (∀ p : SgmPar D r N₁, ∀ x ∈ sgmU (2 * δ) δ₀ p, DifferentiableAt ℝ (sgmY n p) x) →
      ∃ N₀ ≥ N₁, ∃ K : ℝ, 0 ≤ K ∧
        ∀ (p : SgmPar D r N₀), ∀ x ∈ sgmU (2 * δ) δ₀ p,
          ∀ e : Fin r, |(sgqDiag (sgmA n p x) e).det - 1| ≤ K * (p.N : ℝ) ^ (-1000 : ℝ) := by
  obtain ⟨B, C, hB, hC, hlimit⟩ := sge_det_good_limit D.flow (cut_path_trial D) D.hα D.hχ
    D.hrow D.hd hC₂ hQ₂
  have hδpos : 0 < predictionDelta D.row := predictionDelta_pos D.row D.hrow
  obtain ⟨k, hk⟩ := exists_nat_gt (1000 / predictionDelta D.row)
  have hn' : ∀ᶠ n : ℕ in atTop, 1000 < (n : ℝ) * predictionDelta D.row := by
    filter_upwards [eventually_ge_atTop k] with n hn
    exact ((div_lt_iff₀ hδpos).mp hk).trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hδpos.le)
  filter_upwards [eventually_ge_atTop 1, hn'] with n hn hnδ δ δ₀ N₁ hgood hdiff
  have hsmall' : ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ (-(predictionDelta D.row)) ≤ 1 := by
    have h := (tendsto_rpow_delta_zero D.row D.hrow).const_mul C
    rw [mul_zero] at h
    exact (h.eventually_lt_const zero_lt_one).mono fun _ hx => hx.le
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hlimit.and hsmall')
  let N₂ := max N₁ k₀
  have hrate : ∀ (p : SgmPar D r N₂), ∀ x ∈ sgmU (2 * δ) δ₀ p, ∀ e : Fin r,
      |(sgqDiag (sgmA n p x) e).det - 1| ≤
        ((Fintype.card SgmK : ℝ) * (Nat.factorial (Fintype.card SgmK) : ℝ) *
          (2 * max 1 B) ^ (Fintype.card SgmK - 1) * C ^ n) * (p.N : ℝ) ^ (-1000 : ℝ) := by
    intro p x hx e
    let p' : SgmPar D r N₁ :=
      ⟨p.N, ⟨(le_max_left N₁ k₀).trans p.hN.1, p.hN.2⟩, p.s, p.hs, p.blocks, p.disj, p.u, p.hu, p.Z⟩
    have hj := sgaConfig_right D.row p.blocks p.disj p.Z (sgmPt x) e
    have hz : scalePhase (signBPrime D.row p.N) (signH D.row p.N)
        (sgmZ p x (sgaRight (p.blocks e))) = sgmPt x e := by
      rw [show sgmZ p x (sgaRight (p.blocks e)) = _ from hj,
        scalePhase_unscalePhase (signBPrime_pos' D.row p.hN.2).ne'
          (signH_pos'' D.row p.hN.2).ne']
    obtain ⟨hJ, hsmall⟩ := hk₀ p.N ((le_max_right N₁ k₀).trans p.hN.1)
    obtain ⟨J, hJdet, hJB, htail⟩ := hJ p.s p.hs n hn (sgaLeft (p.blocks e))
      (sgaRight (p.blocks e)) (sgmZ p x) (sgaLeft_ne_right (p.blocks e)) (hgood p' x hx).1 (p.u e) (p.hu e)
    rw [hz] at htail
    have hpow : (C * (p.N : ℝ) ^ (-(predictionDelta D.row))) ^ n ≤ 1 := by
      simpa using pow_le_pow_left₀
        (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg p.N) _)) hsmall n
    have hh := sge_det_sgm_rate n p x
      (sge_det_phase_differentiable n p (show DifferentiableAt ℝ (sgmY n p) x from hdiff p' x hx))
      e hC hδpos hnδ hpow hJdet hJB htail
    simpa only [mul_assoc] using hh
  refine ⟨N₂, le_max_left _ _, (Fintype.card SgmK : ℝ) *
    (Nat.factorial (Fintype.card SgmK) : ℝ) * (2 * max 1 B) ^ (Fintype.card SgmK - 1) * C ^ n,
    ?_, hrate⟩
  positivity

theorem sge_det_margin (D : CutTrial) (r : ℕ) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hQ₂ : ∀ N : ℕ, 1 ≤ N → ∃ Q : PredictionScaledForceDerivInput D.α D.χ D.row N
      (signB D.row N) 2, Q.C 2 ≤ C₂) :
    ∀ᶠ n : ℕ in atTop, ∀ δ δ₀ : ℝ, ∀ N₁ : ℕ,
      (∀ (p : SgmPar D r N₁), ∀ x ∈ sgmU (2 * δ) δ₀ p,
        sgmZ p x ∈ cut_tri_good_marks D p.s p.N δ₀) →
      (∀ p : SgmPar D r N₁, ∀ x ∈ sgmU (2 * δ) δ₀ p, DifferentiableAt ℝ (sgmY n p) x) →
      ∃ N₀ ≥ N₁, ∀ (p : SgmPar D r N₀), ∀ x ∈ sgmU (2 * δ) δ₀ p,
        ∀ e : Fin r, |(sgqDiag (sgmA n p x) e).det - 1| ≤ 1 / 2 := by
  filter_upwards [sge_det_neighbourhood_rate D r hC₂ hQ₂] with n hn δ δ₀ N₁ hg hd
  obtain ⟨N₂, hN₂, K, hK, hrate⟩ := hn δ δ₀ N₁ hg hd
  obtain ⟨N₀, hN₀, hmargin⟩ := sge_det_sgm_margin_of_rate hrate
  exact ⟨N₀, hN₂.trans hN₀, hmargin⟩

#print axioms sge_det_neighbourhood_rate
#print axioms sge_det_margin

end RieszChaos.ProofsB
