module
public import ChaosF.Section5.Proofs.NoncentralShell
public import ChaosF.Section5.Proofs.CentralEndpointLocal
public import ChaosF.Section5.Proofs.CentralEndpointIdentity

@[expose] public section
namespace ChaosF.Proofs
open S5 Set

theorem central_piece_I_symm (Q : Piece) (E : Env) (N : ℕ) (A t : ℝ) (x y : Phase) :
    Q.I E N A t x y=Q.I E N A t y x := by
  unfold Piece.I
  congr 2
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [norm_sub_rev (E.φ (t+u) t x).1 (E.φ (t+u) t y).1,
    norm_sub_rev (E.φ (t+u) t x).2 (E.φ (t+u) t y).2]

theorem central_bracket_add (h : ℝ) (x y : Phase) : bracket h (x+y)=bracket h x+bracket h y := by
  ext <;> simp [bracket,smul_add]

theorem central_piece_F_shift (Q : Piece) (E : Env) (N : ℕ) (t : ℝ) (x y a b : Phase) :
    Q.F E N t (x+bracket (scH N) a) (y+bracket (scH N) b)=
    (fun s : Phase×Phase=>Q.F E N t x y ((a,b)+s)) := by
  funext s
  unfold Piece.F
  simp only [Prod.fst_add,Prod.snd_add,central_bracket_add,add_assoc]

theorem central_piece_F_zero (Q : Piece) (E : Env) (N : ℕ) (t : ℝ) (x y : Phase) :
    Q.F E N t x y 0=Q.P E N t x y := by simp [Piece.F,bracket,Prod.mk_zero_zero]

theorem central_piece_shift_deriv {Q : Piece} {E : Env} {N : ℕ} {t : ℝ} {x y : Phase}
    (hF : ContDiff ℝ 3 (Q.F E N t x y)) (a b : Phase) :
    fderiv ℝ (Q.F E N t (x+bracket (scH N) a) (y+bracket (scH N) b)) 0=
      fderiv ℝ (Q.F E N t x y) (a,b) := by
  rw [central_piece_F_shift]
  let F := Q.F E N t x y
  have h : HasFDerivAt (fun s : Phase×Phase=> (a,b)+s) (ContinuousLinearMap.id ℝ _) 0 := (hasFDerivAt_id 0).const_add (a,b)
  have hd : HasFDerivAt F (fderiv ℝ F (a,b)) ((a,b)+0) := by
    rw [add_zero]; exact (hF.differentiable (by norm_num) _).hasFDerivAt
  simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using (hd.comp 0 h).fderiv

theorem central_piece_trap_swap {Q : Piece} {E : Env} {N : ℕ} {t : ℝ}
    (hP : ∀ x y : Phase,Q.P E N t x y=Q.P E N t y x)
    (hF : ∀ x y : Phase,ContDiff ℝ 3 (Q.F E N t x y))
    (χ : ℝ→ℝ) (ell : ℝ) (x y u v : Phase) :
    trap χ ell (Q.F E N t x y) u v=trap χ ell (Q.F E N t y x) v u := by
  let L := (ContinuousLinearEquiv.prodComm ℝ Phase Phase).toContinuousLinearMap
  have hL (z : Phase×Phase) : L z=(z.2,z.1) := rfl
  have he : Q.F E N t y x=Q.F E N t x y ∘ L := by
    funext s
    simp only [Function.comp_apply,hL,Piece.F]
    exact hP _ _
  have hd (s : Phase×Phase) : fderiv ℝ (Q.F E N t y x) s=(fderiv ℝ (Q.F E N t x y) (L s)).comp L := by
    rw [he]
    exact (((hF x y).differentiable (by norm_num) (L s)).hasFDerivAt.comp s L.hasFDerivAt).fderiv
  unfold trap
  rw [hd,hd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,map_zero,hL (v,u),he]
  simp only [Function.comp_apply,hL,Prod.fst_zero,Prod.snd_zero,Prod.mk_zero_zero]
  ring

theorem central_piece_endpoint_identity {Q : Piece} {E : Env} {N : ℕ} {t : ℝ}
    (hP : ∀ x y : Phase,Q.P E N t x y=Q.P E N t y x)
    (hF : ∀ x y : Phase,ContDiff ℝ 3 (Q.F E N t x y))
    (χ : ℝ→ℝ) (ell : ℝ) (x y u v : Phase) :
    let x' := x+bracket (scH N) u
    let y' := y+bracket (scH N) v
    let θ₁ := theta χ ell u
    let θ₂ := theta χ ell v
    let φ₁ := (clipPhi χ ell u).1
    let φ₂ := (clipPhi χ ell v).1
    Q.P E N t x' y'-Q.P E N t x y =
      centralEndpointTerm (-1) (Q.P E N t x y) θ₁ θ₂ (Q.G E N t x y φ₁) (Q.G E N t y x φ₂)+
      centralEndpointTerm 1 (Q.P E N t x' y') θ₁ θ₂ (Q.G E N t x' y' φ₁) (Q.G E N t y' x' φ₂)+
      trap χ ell (Q.F E N t x y) u v := by
  intro x' y' θ₁ θ₂ φ₁ φ₂
  have hsplit (p q : Phase) : fderiv ℝ (Q.F E N t p q) 0 (u,v)=Q.G E N t p q u+Q.G E N t q p v := by
    rw [show (u,v)=(u,(0:Phase))+(0,v) by simp,map_add,nc_second_deriv hP hF]
    rfl
  have hshift : fderiv ℝ (Q.F E N t x y) (u,v)=fderiv ℝ (Q.F E N t x' y') 0 :=
    (central_piece_shift_deriv (hF x y) u v).symm
  have he₀ : Q.F E N t x y 0=Q.P E N t x y := central_piece_F_zero _ _ _ _ _ _
  have he₁ : Q.F E N t x y (u,v)=Q.P E N t x' y' := rfl
  have hφ₁ : φ₁=(1-θ₁) • u := by unfold φ₁ θ₁ clipPhi theta; congr 1; ring
  have hφ₂ : φ₂=(1-θ₂) • v := by unfold φ₂ θ₂ clipPhi theta; congr 1; ring
  unfold trap centralEndpointTerm
  change _ = _ + (1-θ₁)*(1-θ₂)*(Q.F E N t x y (u,v)-Q.F E N t x y 0-
    (fderiv ℝ (Q.F E N t x y) 0 (u,v)+fderiv ℝ (Q.F E N t x y) (u,v) (u,v))/2)
  rw [he₀,he₁,hshift,hsplit,hsplit,hφ₁,hφ₂]
  simp only [map_smul,smul_eq_mul]
  ring

end ChaosF.Proofs
