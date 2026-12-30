module
public import ChaosF.Section5.MidDefs
public import ChaosF.Section5.Proofs.PieceCentring
public import ChaosF.Section5.Proofs.PieceDerivativeParameters
public import ChaosF.Section5.Proofs.VisitWeightMain
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelPiece
public import ChaosF.Section5.Proofs.VelBridge

@[expose] public section
namespace ChaosF.Proofs
open S5 MeasureTheory Set Classical

set_option backward.isDefEq.respectTransparency false in
theorem central_defect_piece_derivatives (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : Piece, Q.Ok N Bs → ∀ t ∈ Icc 0 T,
      Measurable (Function.uncurry (Q.P E N t)) ∧ (∀ z z', Q.P E N t z z' = Q.P E N t z' z) ∧ (∀ z, ∫ z', Q.P E N t z z' ∂(markLaw E.f t) = 0) ∧
      ∀ z z' : Phase, ContDiff ℝ 3 (Q.F E N t z z') ∧
        (∀ n ≤ 3, ∀ s : Phase × Phase, ‖s‖ ≤ 2 * Q.ell → ‖iteratedFDeriv ℝ n (Q.F E N t z z') s‖ ≤ C * (Q.U N * (Q.ell ^ n)⁻¹ * Q.I E N A t z z')) := by
  obtain ⟨N₁,hc⟩ := ChaosF.Proofs.piece_centring_proof T pad Cf cf
  obtain ⟨C,hC,N₂,hv⟩ := ChaosF.Proofs.piece_derivative_parameters Bs T pad Cf cf
  refine ⟨12,C,by norm_num,hC,max N₁ N₂,?_⟩
  intro E hE hT N hN h2 Q hQ t ht
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr := (Real.rpow_pos_of_pos hn (-5:ℝ)).trans_le hQ.low
  obtain ⟨hv₀,hv₀v,hvp,hvτ⟩ := ChaosF.Proofs.visit_lag_params N h2 Q.v₀ Q.v hQ.lag
  have hKc := hQ.shell.smooth.continuous
  have hKodd (x : Pos) : Q.K (-x) = -Q.K x := by
    obtain ⟨g,hg⟩ := hQ.shell.radial
    rw [hg (-x),hg x,norm_neg,smul_neg]
  have hKb (x : Pos) : ‖Q.K x‖ ≤ Bs 0*((max Q.r (scRho N))^2)⁻¹ := by
    simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul] using hQ.shell.bounds 0 x
  have hM : ∃ M : ℝ, 0≤M ∧ ∀ x, ‖Q.K x‖≤M := by
    refine ⟨max 0 (Bs 0)*((max Q.r (scRho N))^2)⁻¹,by positivity,fun x=>(hKb x).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hp := hc E hE hT N (by omega) h2 Q.K hKc hKodd hM t ht Q.v₀ Q.v hv₀ hv₀v hvτ
  have hP : (fun z z' : Phase => charge N*∫ u in Q.v₀..Q.v,
    (1-u/scTau N)*centredS E.s E.f Q.K (t+u) (E.φ (t+u) t z) (E.φ (t+u) t z')) = Q.P E N t := by
    funext z z'; exact (Piece.P_eq_vel Q E N t z z').symm
  rw [hP] at hp
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  intro z z'
  have hval := hv E hE hT N (by omega) h2 t ht Q.r Q.v₀ Q.v hr hQ.lag
    Q.K (hQ.shell.smooth.of_le (by simp)) hKodd (fun j _ x=>hQ.shell.bounds j x) hQ.shell.support z z'
  have hm : Q.m N/N = scTau N*Q.r^2 := by unfold Piece.m; field_simp
  unfold Piece.F Piece.U Piece.ar Piece.I Piece.ell
  rw [hm]
  simpa only [Piece.P_eq_vel,ChaosF.S3.ref,bracket,mul_assoc] using hval

theorem central_defect_visit_weight (T pad Cf cf A : ℝ) (hA : 1 ≤ A) (Bs : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : Piece, Q.Ok N Bs → ∀ t ∈ Icc 0 T,
      Measurable (Function.uncurry (Q.I E N A t)) ∧ ∀ z, (∀ z', 0 ≤ Q.I E N A t z z' ∧ Q.I E N A t z z' ≤ C) ∧ ∫ z', Q.I E N A t z z' ∂(markLaw E.f t) ≤ C * (Q.m N / N) := by
  obtain ⟨C,hC,N₀,h⟩ := ChaosF.Proofs.visit_weight_parameters T pad Cf cf A hA
  refine ⟨C,hC,N₀,?_⟩
  intro E hE hT N hN h2 Q hQ t ht
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr := (Real.rpow_pos_of_pos hn (-5:ℝ)).trans_le hQ.low
  obtain ⟨hv₀,hv₀v,hv,hvτ⟩ := ChaosF.Proofs.visit_lag_params N h2 Q.v₀ Q.v hQ.lag
  have hp := h E hE hT N hN h2 t ht Q.r Q.v₀ Q.v hr hQ.high hv₀ hv₀v hv hvτ
  have hm : Q.m N / N = scTau N*Q.r^2 := by unfold Piece.m; field_simp
  have he : Q.I E N A t = fun z z' =>
      scTau N*Q.r^2+Q.r⁻¹*∫ u in Q.v₀..Q.v,
        if ‖(E.φ (t+u) t z).1-(E.φ (t+u) t z').1‖ ≤ A*Q.r then
          min 1 (Q.r/Q.v)+min 1 (Q.r+‖(E.φ (t+u) t z).2-(E.φ (t+u) t z').2‖) else 0 := by
    funext z z'
    simp only [Piece.I,Piece.ell,hm]
  rw [he,hm]
  exact hp


end ChaosF.Proofs
