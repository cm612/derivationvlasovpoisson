module
public import ChaosF.Section5.Proofs.CentralOffSum
public import ChaosF.Section5.Proofs.CentralCubeNearCost
public import ChaosF.Section5.Proofs.CentralPairPrice

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical S5

/-- A marked-end incidence test controls the union of both ends at
the cost of a factor two, using the actual symmetric pair kernel. -/
theorem central_cube_union_price {N : ℕ} (S : Finset (Fin N)) (P : Fin N→Prop)
    (W F : Fin N→Fin N→ℝ) (B : ℝ) (hW : ∀ i j,0≤W i j) (hsym : ∀ i j,W i j=W j i)
    (hB : 0≤B) (hF : ∀ i∈S,∀ j∈S.erase i,F i j≤B) :
    centralOffSum S (fun i j=>if P i ∨ P j then W i j*F i j else 0)≤
      2*B*centralOffSum S (fun i j=>if P i then W i j else 0) := by
  classical
  have hswap : centralOffSum S (fun i j=>if P j then W i j else 0)=
      centralOffSum S (fun i j=>if P i then W i j else 0) := by
    rw [← central_off_swap S (fun i j=>if P i then W i j else 0)]
    apply congrArg (centralOffSum S)
    funext i j
    rw [hsym i j]
  calc
    _ ≤ centralOffSum S (fun i j=>B*((if P i then W i j else 0)+(if P j then W i j else 0))) := by
      apply central_off_le
      intro i hi j hj
      by_cases hi' : P i <;> by_cases hj' : P j <;> simp [hi',hj']
      · have h := mul_le_mul_of_nonneg_left (hF i hi j hj) (hW i j)
        nlinarith only [h,mul_nonneg hB (hW i j)]
      · have h := mul_le_mul_of_nonneg_left (hF i hi j hj) (hW i j)
        linarith only [h]
      · have h := mul_le_mul_of_nonneg_left (hF i hi j hj) (hW i j)
        linarith only [h]
    _ = _ := by rw [central_off_mul,central_off_add,hswap]; ring


theorem central_cube_near_price {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece}
    (hQ : Q.Ok N Bs) (hc : Q.Central N) (S : Finset (Fin N)) (P : Fin N→Prop)
    (W : Fin N→Fin N→ℝ) (hW : ∀ i j,0≤W i j) (hsym : ∀ i j,W i j=W j i)
    (a : Fin N→Fin N→Phase) (g : Phase→Phase×ℝ)
    (K : ℝ) (hK : 1≤K)
    (hZ : ∀ i∈S,rowZ a Q.ell (Q.tc N) i≤K)
    (hg : ∀ i∈S,‖coefC g a i‖≤K*(Q.ell+tStar N+eStar N))
    (hinc : centralOffSum S (fun i j=>if P i then W i j else 0)≤
      K^5*likelihoodScale N*(1+gStar N*Q.m N)) :
    centralOffSum S (fun i j=>if P i ∨ P j then Q.U N*W i j*
      (1+rowZ a Q.ell (Q.tc N) i+rowZ a Q.ell (Q.tc N) j+
       (‖coefC g a i‖+‖coefC g a j‖)/Q.ell) else 0)≤
      120*K^6*(likelihoodScale N*scH N)*(N:ℝ)^(-20000*eta) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hK0 := zero_le_one.trans hK
  have hell := (ball_visit_central_scales hN hQ (central_radius hN hQ hc) hc).1
  have hts : 0≤tStar N := by unfold tStar; positivity
  have hes : 0≤eStar N := by unfold eStar a0 charge scD scd powScale; positivity
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  have hU : 0≤Q.U N := by unfold Piece.U charge; positivity
  let L := 1+(tStar N+eStar N)/Q.ell
  have hL : 1≤L := by unfold L; exact le_add_of_nonneg_right (by positivity)
  have hL0 := zero_le_one.trans hL
  have hnorm (i : Fin N) (hi : i∈S) : ‖coefC g a i‖/Q.ell≤K*L := by
    refine (div_le_div_of_nonneg_right (hg i hi) hell.le).trans_eq ?_
    unfold L
    field_simp
    <;> ring
  let F := fun i j=>1+rowZ a Q.ell (Q.tc N) i+rowZ a Q.ell (Q.tc N) j+
       (‖coefC g a i‖+‖coefC g a j‖)/Q.ell
  have hF (i : Fin N) (hi : i∈S) (j : Fin N) (hj : j∈S.erase i) : F i j≤5*K*L := by
    have hj' := mem_of_mem_erase hj
    have hKL : K≤K*L := le_mul_of_one_le_right hK0 hL
    unfold F
    rw [add_div]
    nlinarith only [hK,hKL,hZ i hi,hZ j hj',hnorm i hi,hnorm j hj']
  have h := central_cube_union_price S P (fun i j=>Q.U N*W i j) F (5*K*L)
    (fun i j=>mul_nonneg hU (hW i j)) (fun i j=>by rw [hsym i j]) (by positivity) hF
  have he : centralOffSum S (fun i j=>if P i then Q.U N*W i j else 0)=
    Q.U N*centralOffSum S (fun i j=>if P i then W i j else 0) := by
    rw [←central_off_mul]
    apply congrArg (centralOffSum S)
    funext i j
    split <;> simp_all
  rw [he] at h
  calc
    _ ≤ _ := h
    _ ≤ 2*(5*K*L)*(Q.U N*(K^5*likelihoodScale N*(1+gStar N*Q.m N))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinc hU) (by positivity)
    _ = 10*K^6*likelihoodScale N*(Q.U N*(1+gStar N*Q.m N)*L) := by ring
    _ ≤ 10*K^6*likelihoodScale N*(12*scH N*(N:ℝ)^(-20000*eta)) :=
      mul_le_mul_of_nonneg_left (central_cube_near_scale hN hQ hc) (by positivity)
    _ = _ := by ring

end ChaosF.Proofs
