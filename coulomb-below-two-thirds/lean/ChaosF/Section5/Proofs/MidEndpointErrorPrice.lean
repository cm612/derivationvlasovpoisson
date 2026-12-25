module
public import ChaosF.Section5.Proofs.MidEndpointErrorScale
public import ChaosF.Section5.Proofs.CentralCubeDeterministic

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory

set_option maxHeartbeats 400000 in
theorem mid_endpoint_error_price {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece} (hQ : Q.Ok N Bs)
    (I : Step N) (hI : I.Inner) (E : Env) (Z : ℝ→Config N) (A CB K Λ δ : ℝ)
    (hCB : 0≤CB) (hK : 0≤K) (hΛ : 0≤Λ) (hW : ∀ x y,0≤Q.I E N A I.b x y)
    (Sw S : Finset (Fin N)) (hS : S⊆Sw)
    (hw : ∀ back, centralOffSum Sw (fun i j=>Q.U N/Q.ell*Q.I E N A I.b (fin I E Z back i) (fin I E Z back j)*I.err E Z back i)≤δ)
    (hrow : ∀ i∈S,∑ j∈S.erase i,Q.I E N A I.b (fin I E Z true i) (fin I E Z true j)≤K*(1+Q.m N))
    (hsq : ∑ i∈S,‖I.dev E Z false I.b i‖^2≤Λ*scH N) :
    centralOffSum S (fun i j=>Q.U N/Q.ell*Q.I E N A I.b (fin I E Z false i) (fin I E Z false j)*I.err E Z false i)≤δ ∧
    centralOffSum S (fun i j=>Q.U N/Q.ell*Q.I E N A I.b (fin I E Z true i) (fin I E Z true j)*
      (CB*(I.err E Z true i+I.h^3*‖I.dev E Z false I.b i‖^2)))≤
      CB*(δ+4*K*Λ*(likelihoodScale N*scH N)*(N:ℝ)^(-1/60:ℝ)) := by
  have hU := (weighted_piece_factor N hN Bs Q hQ).1.le
  have hh : 0<scH N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  have hm : 0≤Q.m N := by unfold Piece.m scTau powScale; positivity
  have hE0 (back : Bool) (i : Fin N) : 0≤I.err E Z back i := norm_nonneg _
  have hrestrict (back : Bool) : centralOffSum S (fun i j=>Q.U N/Q.ell*Q.I E N A I.b (fin I E Z back i) (fin I E Z back j)*I.err E Z back i)≤δ :=
    (central_cube_off_restrict S Sw hS _ (fun i j=>mul_nonneg (mul_nonneg hU (hW _ _)) (hE0 _ _))).trans (hw back)
  refine ⟨hrestrict false,?_⟩
  let v := fun i=>‖I.dev E Z false I.b i‖^2
  let W := fun i j=>Q.I E N A I.b (fin I E Z true i) (fin I E Z true j)
  let U := Q.U N/Q.ell
  have hsq' : centralOffSum S (fun i j=>U*W i j*(I.h^3*v i))≤4*K*Λ*(likelihoodScale N*scH N)*(N:ℝ)^(-1/60:ℝ) := by
    unfold centralOffSum
    calc
      _ = U*I.h^3*(∑ i∈S,v i*(∑ j∈S.erase i,W i j)) := by
        simp_rw [mul_sum]
        apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro j _
        ring
      _ ≤ U*I.h^3*(∑ i∈S,v i*(K*(1+Q.m N))) := mul_le_mul_of_nonneg_left
        (sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)) (by rw [hI.1]; positivity)
      _ = U*I.h^3*(K*(1+Q.m N))*(∑ i∈S,v i) := by rw [←sum_mul]; ring
      _ ≤ U*I.h^3*(K*(1+Q.m N))*(Λ*scH N) := mul_le_mul_of_nonneg_left hsq (by rw [hI.1]; positivity)
      _ = K*Λ*(U*(1+Q.m N)*scH N^4) := by rw [hI.1]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (mid_endpoint_error_scale hN hQ) (by positivity)).trans_eq (by ring)
  calc
    _ = CB*(centralOffSum S (fun i j=>U*W i j*I.err E Z true i)+centralOffSum S (fun i j=>U*W i j*(I.h^3*v i))) := by
      unfold centralOffSum
      simp_rw [←sum_add_distrib,mul_sum]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      unfold U W v
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (hrestrict true) hsq') hCB

end ChaosF.Proofs
