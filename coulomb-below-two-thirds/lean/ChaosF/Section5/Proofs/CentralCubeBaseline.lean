module
public import ChaosF.Section5.Proofs.CentralCubeFarBound
public import ChaosF.Section5.Proofs.CentralPieceJets
public import ChaosF.Section5.Proofs.CentralCubeClips

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical

theorem central_cube_baseline {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece}
    (hQ : Q.Ok N Bs) (hc : Q.Central N) (E : Env) (A t : ℝ)
    (S : Finset (Fin N)) (a : Fin N→Fin N→Phase)
    (W : Fin N→Fin N→ℝ) (hW : ∀ i j,0≤W i j)
    (K δ : ℝ) (hK : 0≤K) (hδ : 0≤δ)
    (hpos : centralOffSum S (fun i j=>Q.U N*W i j*F0 (rowU a Q.ell (Q.tc N) i))≤
      K*(scH N*scTau N^3*Q.r/Q.ar N^2)+δ)
    (hdiag : centralOffSum S (fun i j=>Q.U N/Q.ell*W i j*min Q.ell ‖a i j‖)≤δ) :
    centralOffSum S (fun i j=>Q.U N*W i j*Q.kap N*F0 (rowU a Q.ell (Q.tc N) i))≤
      K*(likelihoodScale N*scH N)*(N:ℝ)^(-(eta/100))+δ ∧
    centralOffSum S (fun i j=>Q.U N*W i j*ballVisitEdge a Q.ell (Q.tc N) i j)≤δ := by
  obtain ⟨hell,hU,hκ,htc,_⟩ := central_piece_scales hN hQ hc E A t
  have hk1 : Q.kap N≤1 := by
    apply le_of_mul_le_mul_right _ hell
    change Q.tc N≤1*Q.ell
    simpa only [one_mul] using htc
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hkap := (central_edge_scales hN hQ hc).2.1
  constructor
  · calc
      _ = Q.kap N*centralOffSum S (fun i j=>Q.U N*W i j*F0 (rowU a Q.ell (Q.tc N) i)) := by
        rw [←central_off_mul]; apply congrArg (centralOffSum S); funext i j; ring
      _ ≤ Q.kap N*(K*(scH N*scTau N^3*Q.r/Q.ar N^2)+δ) := mul_le_mul_of_nonneg_left hpos hκ
      _ = K*(likelihoodScale N*scH N)*(Q.Qr N*Q.kap N)+Q.kap N*δ := by unfold Piece.Qr; field_simp
      _ ≤ _ := by rw [hkap]; linarith only [mul_le_of_le_one_left hδ hk1]
  · apply le_trans _ hdiag
    apply central_off_le
    intro i hi j hj
    have h := central_edge_diag_le (a:=a) (i:=i) (j:=j) (tc:=Q.tc N) hell (le_rfl : ‖a i j‖≤‖a i j‖)
    have he : min 1 (‖a i j‖/Q.ell)=min Q.ell ‖a i j‖/Q.ell := by
      by_cases hle : ‖a i j‖≤Q.ell
      · rw [min_eq_right ((div_le_one hell).mpr hle),min_eq_right hle]
      · have hge := le_of_not_ge hle
        rw [min_eq_left ((one_le_div hell).mpr hge),min_eq_left hge,div_self hell.ne']
    rw [he] at h
    exact (mul_le_mul_of_nonneg_left h (mul_nonneg hU (hW i j))).trans_eq (by ring)

end ChaosF.Proofs
