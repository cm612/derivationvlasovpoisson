module
public import ChaosF.Section5.MidDefs
public import ChaosF.Section5.Proofs.NoncentralClip
public import ChaosF.Section5.Proofs.NoncentralPairTaylor
public import ChaosF.Section5.Proofs.NoncentralPairScalar
public import RepulsiveChaos.Restart.Rest.Step.PairSums
public import RepulsiveChaos.Restart.Shell.Taylor.LagSymm
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelPiece
public import ChaosF.Gen.KernelBasic
public import ChaosF.Section5.Proofs.VelBridge

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical ChaosF.S5 RepulsiveChaos.RestartRest

/-- Symmetry of the shell primitive is algebraic, valid at both
endpoints and for every shifted argument. -/
theorem nc_piece_symm {E : Env} {N : ℕ} {Q : Piece} {Bs : ℕ→ℝ} (hQ : Q.Ok N Bs) (t : ℝ) :
    ∀ x y : Phase,Q.P E N t x y=Q.P E N t y x := by
  obtain ⟨g,hg⟩ := hQ.shell.radial
  have ho (x : Pos) : Q.K (-x)= -Q.K x := by rw [hg (-x),hg x,norm_neg,smul_neg]
  intro x y
  rw [Piece.P_eq_vel, Piece.P_eq_vel]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  rw [gen_centred_symm E.s E.f Q.K ho]

/-- Exchange the two coordinate derivatives through symmetry of P. -/
theorem nc_second_deriv {E : Env} {N : ℕ} {Q : Piece} {t : ℝ}
    (hP : ∀ x y : Phase,Q.P E N t x y=Q.P E N t y x)
    (hF : ∀ x y : Phase,ContDiff ℝ 3 (Q.F E N t x y))
    (x y v : Phase) :
    fderiv ℝ (Q.F E N t x y) 0 (0,v)=Q.G E N t y x v := by
  let A := ContinuousLinearMap.inr ℝ Phase Phase
  let B := ContinuousLinearMap.inl ℝ Phase Phase
  have he : Q.F E N t x y ∘ A=Q.F E N t y x ∘ B := by
    funext s
    change Q.P E N t (x+bracket (scH N) 0) (y+bracket (scH N) s)=
      Q.P E N t (y+bracket (scH N) s) (x+bracket (scH N) 0)
    exact hP _ _
  have hA₀ : HasFDerivAt (Q.F E N t x y) (fderiv ℝ (Q.F E N t x y) 0) (A 0) := by
    rw [map_zero]
    exact ((hF x y).differentiable (by norm_num) (0:Phase×Phase)).hasFDerivAt
  have hB₀ : HasFDerivAt (Q.F E N t y x) (fderiv ℝ (Q.F E N t y x) 0) (B 0) := by
    rw [map_zero]
    exact ((hF y x).differentiable (by norm_num) (0:Phase×Phase)).hasFDerivAt
  have hA : HasFDerivAt (Q.F E N t x y ∘ A) ((fderiv ℝ (Q.F E N t x y) 0).comp A) 0 := hA₀.comp 0 A.hasFDerivAt
  have hB : HasFDerivAt (Q.F E N t y x ∘ B) ((fderiv ℝ (Q.F E N t y x) 0).comp B) 0 := hB₀.comp 0 B.hasFDerivAt
  rw [he] at hA
  have hh := hA.unique hB
  exact congrArg (fun L : Phase→L[ℝ] ℝ=>L v) hh

set_option maxHeartbeats 750000 in
theorem noncentral_shell_proof (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (A : ℝ) (hA : 1 ≤ A) (CD : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : Piece, Q.Ok N Bs → ∀ t ∈ Icc 0 T,
      (∀ z z' : Phase, ContDiff ℝ 3 (Q.F E N t z z') ∧ ∀ n ≤ 3, ∀ s : Phase × Phase, ‖s‖ ≤ 2 * Q.ell →
        ‖iteratedFDeriv ℝ n (Q.F E N t z z') s‖ ≤ CD * (Q.U N * (Q.ell ^ n)⁻¹ * Q.I E N A t z z')) →
      ∀ (y z : Config N) (e : Fin N → Phase) (ay az : Fin N → Fin N → Phase) (ey ez : Fin N → ℝ) (S : Finset (Fin N)) (δ : ℝ),
        (∀ i, z i = y i + bracket (scH N) (e i)) → (∀ i ∈ S, ‖e i - ∑ k ∈ Finset.univ.erase i, ay i k‖ ≤ ey i) →
        (∀ i ∈ S, 0 ≤ ez i) → (∀ i ∈ S, ‖e i‖ ≤ CD * (‖∑ k ∈ Finset.univ.erase i, az i k‖ + ez i)) →
        (∑ i ∈ S, ∑ j ∈ S.erase i, Q.U N / Q.ell * Q.I E N A t (y i) (y j) * ey i ≤ δ) → (∑ i ∈ S, ∑ j ∈ S.erase i, Q.U N / Q.ell * Q.I E N A t (z i) (z j) * ez i ≤ δ) →
        NoncentralTests Q E A t y ay S δ →
        (∑ i ∈ S, ∑ j ∈ S.erase i, Q.U N * Q.I E N A t (z i) (z j) * F0 (‖coefC (clipN Q.ell (tStar N)) az i‖ / Q.ell) ≤ δ) →
          |pairSum S (Q.P E N t) z - pairSum S (Q.P E N t) y| ≤ C * δ := by
  let B := max 1 CD
  let K := 2*B^2
  have hB : 1≤B := le_max_left _ _
  have hB0 : 0≤B := zero_le_one.trans hB
  have hK : 1≤K := by dsimp [K]; nlinarith [one_le_pow₀ (n:=2) hB]
  let C := 1+4*B*(3*K+2)
  refine ⟨C,by dsimp [C]; positivity,0,?_⟩
  intro E hE hET N _ hN Q hQ t ht hF y z e ay az ey ez S δ hshift hey hez hback herrY herrZ htest hposZ
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have har : 0<Q.ar N := hr.trans_le (le_max_left _ _)
  have hhτ : scH N≤scTau N := by
    unfold scH scTau powScale
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hlag : 0≤Q.v₀ ∧ Q.v₀≤Q.v ∧ 0<Q.v ∧ Q.v≤scTau N := by
    rcases hQ.lag with ⟨h₀,hv⟩|⟨h₀,hvv,_,hvτ⟩
    · rw [h₀,hv]; exact ⟨le_rfl,hh.le,hh,hhτ⟩
    · exact ⟨hh.le.trans h₀,hvv.le,(hh.trans_le h₀).trans hvv,hvτ⟩
  obtain ⟨hv₀,hvv,hv,hvτ⟩ := hlag
  let ell := Q.ell
  have hell : 0<ell := lt_min one_pos (div_pos hr hv)
  let U := Q.U N
  have hU : 0≤U := by unfold U Piece.U charge; positivity
  let W := Q.I E N A t
  have hW (x y : Phase) : 0≤W x y := by
    unfold W Piece.I
    have hm : 0≤Q.m N/N := by unfold Piece.m; positivity
    exact add_nonneg hm (mul_nonneg (inv_nonneg.mpr hr.le) (intervalIntegral.integral_nonneg hvv
      (fun u _=>by split; exact add_nonneg hell.le (le_min zero_le_one (by positivity)); exact le_rfl)))
  let cy := coefC (clipN ell (tStar N)) ay
  let cz := coefC (clipN ell (tStar N)) az
  have hcy (i : Fin N) : cy i=∑ k∈Finset.univ.erase i,ncClip ell (tStar N) (ay i k) := rfl
  have hcz (i : Fin N) : cz i=∑ k∈Finset.univ.erase i,ncClip ell (tStar N) (az i k) := rfl
  have hey0 (i : Fin N) (hi : i∈S) : 0≤ey i := (norm_nonneg _).trans (hey i hi)
  have hY (i : Fin N) (hi : i∈S) : min 1 ((‖e i‖/ell)^2)≤K*(ncF0 (‖cy i‖/ell)+ey i/ell) := by
    have he : ‖e i‖≤B*(‖∑ k∈Finset.univ.erase i,ay i k‖+ey i) := by
      have htri := norm_sub_le (e i-∑ k∈Finset.univ.erase i,ay i k) (-∑ k∈Finset.univ.erase i,ay i k)
      rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at htri
      have htri' : ‖e i‖≤‖∑ k∈Finset.univ.erase i,ay i k‖+ey i := by linarith only [htri,hey i hi]
      exact htri'.trans (le_mul_of_one_le_left (by positivity [hey0 i hi]) hB)
    exact nc_clip_min_square (Finset.univ.erase i) (ay i) (e i) ell (tStar N) B (ey i) hell hB (hey0 i hi) he
  have hZ (i : Fin N) (hi : i∈S) : min 1 ((‖e i‖/ell)^2)≤K*(ncF0 (‖cz i‖/ell)+ez i/ell) := by
    have he : ‖e i‖≤B*(‖∑ k∈Finset.univ.erase i,az i k‖+ez i) := (hback i hi).trans (mul_le_mul_of_nonneg_right (le_max_right 1 CD) (add_nonneg (norm_nonneg _) (hez i hi)))
    exact nc_clip_min_square (Finset.univ.erase i) (az i) (e i) ell (tStar N) B (ez i) hell hB (hez i hi) he
  have hReplace (i : Fin N) (hi : i∈S) (he : ‖e i‖≤ell) :
      ‖e i-(cy i).1‖/ell≤ey i/ell+2*ncF0 (‖cy i‖/ell) :=
    nc_clip_small_error (Finset.univ.erase i) (ay i) (e i) ell (tStar N) (ey i) hell (hey0 i hi) (hey i hi) he
  let P := Q.P E N t
  have hPs := nc_piece_symm (E:=E) (N:=N) hQ t
  let g := fun i j=>Q.G E N t (y i) (y j) (cy i).1
  let M := fun i j=>U*W (y i) (y j)*ncF0 (‖cy i‖/ell)+U*W (z i) (z j)*ncF0 (‖cz i‖/ell)
  let R := fun i j=>U/ell*W (y i) (y j)*ey i+U/ell*W (z i) (z j)*ez i
  have hWs (x y : Phase) : W x y=W y x := by
    unfold W Piece.I
    congr 2
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [norm_sub_rev ((E.φ (t+u) t x).1),norm_sub_rev ((E.φ (t+u) t x).2)]
  have hz0 : ‖(0:Phase×Phase)‖≤2*Q.ell := by rw [norm_zero]; exact mul_nonneg (by norm_num) hell.le
  have hbr0 : bracket (scH N) (0:Phase)=0 := by ext <;> simp [bracket]
  have hF0 (x y : Phase) : |P x y|≤B*U*W x y := by
    have h := (hF x y).2 0 (by norm_num) 0 hz0
    rw [norm_iteratedFDeriv_zero,pow_zero,inv_one,mul_one] at h
    have he : Q.F E N t x y 0=P x y := by simp [Piece.F,hbr0,P]
    rw [he,Real.norm_eq_abs] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hU (hW x y))).trans_eq (by ring))
  have hF1 (x y : Phase) : ‖fderiv ℝ (Q.F E N t x y) 0‖≤(B*U*W x y)/ell := by
    have h := (hF x y).2 1 (by norm_num) 0 hz0
    rw [norm_iteratedFDeriv_one,pow_one] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity [hW x y])).trans_eq (by ring))
  have hF2 (x y : Phase) (s : Phase×Phase) (hs : ‖s‖≤2*ell) :
      ‖iteratedFDeriv ℝ 2 (Q.F E N t x y) s‖≤(B*U*W x y)/ell^2 :=
    ((hF x y).2 2 (by norm_num) s hs).trans
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity [hW x y])).trans_eq (by ring))
  have hG (i j : Fin N) : |g i j|≤B*U*W (y i) (y j)*(‖cy i‖/ell) := by
    let f := fderiv ℝ (Q.F E N t (y i) (y j)) 0
    change |f ((cy i).1,0)|≤_
    have hn' : ‖((cy i).1,(0:Phase))‖≤‖cy i‖ := by
      rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),Prod.norm_def]
      exact le_max_left _ _
    have hh := (f.le_opNorm ((cy i).1,0)).trans (mul_le_mul (hF1 (y i) (y j)) hn' (norm_nonneg _) (by positivity [hW (y i) (y j)]))
    rw [Real.norm_eq_abs] at hh
    exact hh.trans_eq (by ring)
  have hrow (i : Fin N) (hi : i∈S) (j : Fin N) (hj : j∈S) (_ : j≠i) :
      |P (z i) (z j)-P (y i) (y j)-g i j-g j i|≤B*(3*K+2)*(M i j+M j i+R i j+R j i) := by
    have hsmall (hi' : ‖e i‖/ell≤1) (hj' : ‖e j‖/ell≤1) :
        |P (z i) (z j)-P (y i) (y j)-g i j-g j i|≤
          B*U*W (y i) (y j)*((‖e i‖/ell)^2+(‖e j‖/ell)^2+ey i/ell+ey j/ell+2*ncF0 (‖cy i‖/ell)+2*ncF0 (‖cy j‖/ell)) := by
      have hi'' := (div_le_one hell).mp hi'
      have hj'' := (div_le_one hell).mp hj'
      have ht := nc_pair_taylor (Q.F E N t (y i) (y j)) ((hF _ _).1.of_le (by norm_num)) ell (B*U*W (y i) (y j))
        (ey i/ell+2*ncF0 (‖cy i‖/ell)) (ey j/ell+2*ncF0 (‖cy j‖/ell)) hell (by positivity [hW (y i) (y j)])
        (hF1 _ _) (hF2 _ _) (e i) (e j) (cy i).1 (cy j).1 hi'' hj'' (hReplace i hi hi'') (hReplace j hj hj'')
      have he₁ : Q.F E N t (y i) (y j) (e i,e j)=P (z i) (z j) := by unfold Piece.F P; rw [←hshift i,←hshift j]
      have he₀ : Q.F E N t (y i) (y j) 0=P (y i) (y j) := by simp [Piece.F,hbr0,P]
      rw [he₁,he₀,nc_second_deriv hPs (fun x y=>(hF x y).1)] at ht
      change |P (z i) (z j)-P (y i) (y j)-g i j-g j i|≤_ at ht
      exact ht.trans_eq (by ring)
    have hcn (i : Fin N) : 0≤ncF0 (‖cz i‖/ell) := by unfold ncF0; positivity
    have h := nc_pair_scalar (P (y i) (y j)) (P (z i) (z j)) (g i j) (g j i)
      (B*U*W (y i) (y j)) (B*U*W (z i) (z j))
      (‖e i‖/ell) (‖e j‖/ell) (‖cy i‖/ell) (‖cy j‖/ell) (ey i/ell) (ey j/ell)
      (ncF0 (‖cz i‖/ell)+ez i/ell) (ncF0 (‖cz j‖/ell)+ez j/ell) K
      (by positivity [hW (y i) (y j)]) (by positivity [hW (z i) (z j)])
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity [hey0 i hi]) (by positivity [hey0 j hj])
      (by positivity [hcn i,hez i hi]) (by positivity [hcn j,hez j hj]) hK
      (hF0 _ _) (hF0 _ _) (hG i j) (by rw [hWs (y i) (y j)]; exact hG j i)
      (hY i hi) (hY j hj) (hZ i hi) (hZ j hj) hsmall
    refine h.trans_eq ?_
    unfold M R
    rw [hWs (y j) (y i),hWs (z j) (z i)]
    ring
  have hEnd := pair_endpoint_from_rows S P y z hPs g M R (B*(3*K+2)) (by positivity) hrow
  have hGsum : |offdiagSum S g|≤δ := by
    unfold offdiagSum g
    have he (i : Fin N) : S.filter (fun j=>j≠i)=S.erase i := by ext j; simp [and_comm]
    simp_rw [he]
    exact htest.linear
  have hMsum : offdiagSum S M≤2*δ := by
    unfold offdiagSum M
    have he (i : Fin N) : S.filter (fun j=>j≠i)=S.erase i := by ext j; simp [and_comm]
    simp_rw [he,Finset.sum_add_distrib]
    exact add_le_add htest.positive hposZ |>.trans_eq (by ring)
  have hRsum : offdiagSum S R≤2*δ := by
    unfold offdiagSum R
    have he (i : Fin N) : S.filter (fun j=>j≠i)=S.erase i := by ext j; simp [and_comm]
    simp_rw [he,Finset.sum_add_distrib]
    exact add_le_add herrY herrZ |>.trans_eq (by ring)
  exact hEnd.trans (by
    dsimp [C]
    nlinarith only [hGsum,mul_le_mul_of_nonneg_left (add_le_add hMsum hRsum) (show 0≤B*(3*K+2) by positivity)])

end ChaosF.Proofs
