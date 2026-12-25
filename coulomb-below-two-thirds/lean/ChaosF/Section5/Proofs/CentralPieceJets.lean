module
public import ChaosF.Section5.Proofs.CentralPieceAlgebra
public import ChaosF.Section5.Proofs.CentralRareScales

@[expose] public section
namespace ChaosF.Proofs
open S5 Set

theorem central_piece_scales {Q : Piece} {N : ℕ} {Bs : ℕ→ℝ} (hN : 2≤N) (hQ : Q.Ok N Bs)
    (hc : Q.Central N) (E : Env) (A t : ℝ) :
    0<Q.ell ∧ 0≤Q.U N ∧ 0≤Q.kap N ∧ Q.tc N≤Q.ell ∧ ∀ x y,0≤Q.I E N A t x y := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  obtain ⟨_,hvv,hv,_⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hell : 0<Q.ell := lt_min one_pos (div_pos hr hv)
  have hκ := (central_rare_mean_scales hN hQ hc (Cw:=0) (Cd:=0) (Cz:=0) (Cn:=0) (K:=0)
    le_rfl le_rfl le_rfl le_rfl le_rfl).1
  refine ⟨hell,by unfold Piece.U charge; positivity,hκ.1,?_,?_⟩
  · unfold Piece.tc; exact mul_le_of_le_one_left hell.le hκ.2
  · intro x y
    unfold Piece.I
    have hm : 0≤Q.m N/N := by unfold Piece.m; exact div_nonneg (mul_nonneg (mul_nonneg hn.le (Real.rpow_pos_of_pos hn _).le) (sq_nonneg _)) hn.le
    exact add_nonneg hm (mul_nonneg (inv_nonneg.mpr hr.le) (intervalIntegral.integral_nonneg hvv
      (fun u _=>by split; exact add_nonneg hell.le (le_min zero_le_one (by positivity)); exact le_rfl)))

theorem central_piece_jet_bound {Q : Piece} {E : Env} {N : ℕ} {A t CD B : ℝ} (hB : CD≤B)
    (hell : 0<Q.ell) (hW : ∀ x y,0≤Q.U N*Q.I E N A t x y)
    (hF : ∀ x y : Phase,ContDiff ℝ 3 (Q.F E N t x y) ∧ ∀ n≤3,∀ s : Phase×Phase,‖s‖≤2*Q.ell→
      ‖iteratedFDeriv ℝ n (Q.F E N t x y) s‖≤CD*(Q.U N*(Q.ell^n)⁻¹*Q.I E N A t x y))
    (x y : Phase) :
    let W := B*(Q.U N*Q.I E N A t x y)
    |Q.P E N t x y|≤W ∧ ‖Q.G E N t x y‖≤W/Q.ell ∧
      ∀ s : Phase×Phase,‖s‖≤2*Q.ell→‖iteratedFDeriv ℝ 3 (Q.F E N t x y) s‖≤W/Q.ell^3 := by
  intro W
  have h0 : ‖(0:Phase×Phase)‖≤2*Q.ell := by rw [norm_zero]; positivity
  have h0b := (hF x y).2 0 (by decide) 0 h0
  have h1b := (hF x y).2 1 (by decide) 0 h0
  rw [norm_iteratedFDeriv_zero,central_piece_F_zero,pow_zero,inv_one,mul_one] at h0b
  rw [norm_iteratedFDeriv_one,pow_one] at h1b
  have hb (n : ℕ) : CD*(Q.U N*(Q.ell^n)⁻¹*Q.I E N A t x y)≤W/Q.ell^n := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (hW x y)) (inv_nonneg.mpr (pow_nonneg hell.le n))
    unfold W
    rw [div_eq_mul_inv]
    nlinarith only [hh]
  refine ⟨h0b.trans (by unfold W; exact mul_le_mul_of_nonneg_right hB (hW x y)),?_,?_⟩
  · let L := ContinuousLinearMap.inl ℝ Phase Phase
    have hL : ‖L‖≤1 := L.opNorm_le_bound zero_le_one (fun v=>by simp [L,Prod.norm_def])
    unfold Piece.G
    calc
      _ ≤ ‖fderiv ℝ (Q.F E N t x y) 0‖*‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (Q.F E N t x y) 0‖ := mul_le_of_le_one_right (norm_nonneg _) hL
      _ ≤ CD*(Q.U N*(Q.ell)⁻¹*Q.I E N A t x y) := h1b
      _ ≤ _ := by simpa only [pow_one] using hb 1
  · intro s hs
    exact ((hF x y).2 3 le_rfl s hs).trans (hb 3)

end ChaosF.Proofs
