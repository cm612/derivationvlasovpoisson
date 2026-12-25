module
public import ChaosF.Section5.Proofs.CentralCubeFamilyCost
public import ChaosF.Section5.Proofs.CentralOffSum
public import ChaosF.Section5.Proofs.CentralEdgeFinalHelpers

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical

theorem central_cube_rowD_split {N : ℕ} (a : Fin N→Fin N→Phase) (ell tc : ℝ) (i j : Fin N) :
    rowD a ell tc i=(∑ k∈(edges a tc i).erase j,edgeD a ell i k)+ballVisitEdge a ell tc i j := by
  unfold rowD ballVisitEdge
  by_cases hj : j∈edges a tc i
  · rw [if_pos hj]; exact (sum_erase_add _ _ hj).symm
  · rw [if_neg hj,erase_eq_of_notMem hj,add_zero]

/-- For one far cover, repeated-source terms are charged to the single
diagonal budget regardless of which end is marked. -/
theorem central_cube_far_bound {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece}
    (hQ : Q.Ok N Bs) (hc : Q.Central N) (S : Finset (Fin N))
    (P : Fin N→Prop) (W : Fin N→Fin N→ℝ) (hW : ∀ i j,0≤W i j)
    (a : Fin N→Fin N→Phase) (K y B n V δ : ℝ) (hK : 1≤K)
    (hy : y∈Set.Icc (scH N) 1) (hB : aTh N≤B) (hB' : B≤K*bStar' N)
    (hn : 0≤n) (hcount : n≤K*(likelihoodScale N/(N*y*B^2)+likelihoodScale N/(N*y^2*B)))
    (hV : 0≤V) (hV' : V≤n*(K*y)^3)
    (hpair : centralOffSum S (fun i j=>if P i then W i j else 0)≤
      K*(likelihoodScale N*(1+Q.m N)+N*V*Q.m N))
    (hmix : centralOffSum S (fun i j=>if P i ∨ P j then W i j*
      (∑ k∈(edges a (Q.tc N) i).erase j,edgeD a Q.ell i k) else 0)≤
      K*(likelihoodScale N*(1+Q.m N)+N*V*Q.m N*(charge N*scH N/Q.ell^2)))
    (hdiag : centralOffSum S (fun i j=>Q.U N*W i j*ballVisitEdge a Q.ell (Q.tc N) i j)≤δ) :
    let v := fun i=>if P i then scH N*B/Q.ell else 0
    centralOffSum S (fun i j=>Q.U N*W i j*F1 (v i))≤
      12*K^7*(likelihoodScale N*scH N)*(N:ℝ)^(-(eta/100)) ∧
    centralOffSum S (fun i j=>Q.U N*W i j*rowD a Q.ell (Q.tc N) i*(min 1 (v i)+min 1 (v j)))≤
      8*K^5*(likelihoodScale N*scH N)*(N:ℝ)^(-(eta/100))+2*δ := by
  intro v
  have hN' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hN' _).trans_le hQ.low
  have hU : 0≤Q.U N := by unfold Piece.U charge; positivity
  have hh : 0<scH N := Real.rpow_pos_of_pos hN' _
  have hell := (ball_visit_central_scales hN hQ (central_radius hN hQ hc) hc).1
  have ha : 0<aTh N := (Real.rpow_pos_of_pos hN' _).trans_le (central_cube_basic_powers N hN).1
  have hB0 := ha.le.trans hB
  let z := scH N*B/Q.ell
  have hz : 0≤z := by unfold z; positivity
  have hF : 0≤F1 z := by unfold F1; positivity
  have hzmin : 0≤min 1 z := le_min zero_le_one hz
  obtain ⟨hp,hm⟩ := central_cube_family_cost hN hQ hc K y B n V hK hy hB hB' hn hcount hV hV'
  refine ⟨?_,?_⟩
  · calc
      _ = Q.U N*F1 z*centralOffSum S (fun i j=>if P i then W i j else 0) := by
        rw [←central_off_mul]
        apply congrArg (centralOffSum S)
        funext i j
        by_cases hi : P i <;> simp [v,z,hi,F1] <;> ring
      _ ≤ Q.U N*F1 z*(K*(likelihoodScale N*(1+Q.m N)+N*V*Q.m N)) :=
        mul_le_mul_of_nonneg_left hpair (by positivity)
      _ = Q.U N*K*(likelihoodScale N*(1+Q.m N)+N*V*Q.m N)*F1 z := by ring
      _ ≤ _ := hp
  · let D' := fun i j=>∑ k∈(edges a (Q.tc N) i).erase j,edgeD a Q.ell i k
    let R := fun i j=>if P i ∨ P j then W i j*D' i j else 0
    let diag := fun i j=>Q.U N*W i j*ballVisitEdge a Q.ell (Q.tc N) i j
    have hD' (i j : Fin N) : 0≤D' i j := sum_nonneg fun k _=>by unfold edgeD; positivity
    have hdiag0 (i j : Fin N) : 0≤diag i j := by
      unfold diag
      apply mul_nonneg (mul_nonneg hU (hW i j))
      unfold ballVisitEdge; split
      · unfold edgeD; positivity
      · exact le_rfl
    calc
      _ ≤ centralOffSum S (fun i j=>2*Q.U N*min 1 z*R i j+2*diag i j) := by
        apply central_off_le
        intro i hi j hj
        rw [central_cube_rowD_split]
        have hv (k : Fin N) : 0≤min 1 (v k) ∧ min 1 (v k)≤min 1 z := by
          by_cases hk : P k <;> simp [v,z,hk,hzmin]
        have hv' : min 1 (v i)+min 1 (v j)≤2 := by linarith [min_le_left (1:ℝ) (v i),min_le_left (1:ℝ) (v j)]
        have hterm : min 1 (v i)+min 1 (v j)≤2*min 1 z := by linarith [(hv i).2,(hv j).2]
        by_cases hP : P i ∨ P j
        · unfold R
          rw [if_pos hP]
          have h₁ := mul_le_mul_of_nonneg_left hterm (show 0≤Q.U N*W i j*D' i j from mul_nonneg (mul_nonneg hU (hW i j)) (hD' i j))
          have h₂ := mul_le_mul_of_nonneg_left hv' (hdiag0 i j)
          unfold diag at h₂ ⊢
          change Q.U N*W i j*(D' i j+ballVisitEdge a Q.ell (Q.tc N) i j)*(min 1 (v i)+min 1 (v j))≤_
          nlinarith only [h₁,h₂]
        · have hi' : ¬P i := fun h=>hP (Or.inl h)
          have hj' : ¬P j := fun h=>hP (Or.inr h)
          simp [v,hi',hj',R,hP,hdiag0 i j]
      _ = 2*Q.U N*min 1 z*centralOffSum S R+2*centralOffSum S diag := by
        rw [central_off_add,central_off_mul,central_off_mul]
      _ ≤ 2*Q.U N*min 1 z*(K*(likelihoodScale N*(1+Q.m N)+N*V*Q.m N*(charge N*scH N/Q.ell^2)))+2*δ :=
        add_le_add (mul_le_mul_of_nonneg_left hmix (by positivity)) (mul_le_mul_of_nonneg_left hdiag (by norm_num))
      _ = 2*(Q.U N*K*(likelihoodScale N*(1+Q.m N)+N*V*Q.m N*(charge N*scH N/Q.ell^2))*min 1 z)+2*δ := by ring
      _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hm (show 0≤(2:ℝ) by norm_num)) (le_rfl : 2*δ≤2*δ)).trans_eq (by ring)

end ChaosF.Proofs
