module
public import ChaosF.Section5.Proofs.MidLinearRoot
public import ChaosF.Section5.Proofs.CentralDefectDelete

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory

set_option maxHeartbeats 450000 in
theorem mid_linear_exchange_point {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece} (hQ : Q.Ok N Bs)
    (E : Env) (t A Cg K B L : ℝ) (w : Config N) (ci : Fin N→Phase×ℝ)
    (hCg : 0≤Cg) (hK : 0≤K) (hB : 0≤B)
    (W : Phase→Phase→ℝ) (hW : ∀ x y,0≤W x y) (hWs : ∀ x y,W x y=W y x)
    (hG : ∀ x y,‖Q.G E N t x y‖≤Cg*(Q.U N/Q.ell)*W x y)
    (R S : Finset (Fin N)) (hS : S⊆R) (hSc : (Sᶜ.card:ℝ)≤B*pPlus (scH N) N)
    (hrow : ∀ i∈R,∑ j∈R.erase i,W (w i) (w j)≤K*(1+Q.m N))
    (hfull : ∀ i∈R,‖ci i‖≤K*min (Q.ell+tStar N+eStar N) (Real.sqrt (scH N/likelihoodScale N)+tStar N+eStar N))
    (hR : |centralOffSum R (fun i j=>Q.G E N t (w i) (w j) (ci i).1)|≤L) :
    |centralOffSum S (fun i j=>Q.G E N t (w i) (w j) (ci i).1)|≤
      L+80*Cg*K^2*B*(likelihoodScale N*scH N)*(N:ℝ)^(-10000*eta) := by
  let b := min (Q.ell+tStar N+eStar N) (Real.sqrt (scH N/likelihoodScale N)+tStar N+eStar N)
  let U := Q.U N/Q.ell
  let F := fun i j : Fin N=>Q.G E N t (w i) (w j) (ci i).1
  let H := Cg*U*K*b
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  obtain ⟨_,_,hv,_⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hell : 0<Q.ell := lt_min one_pos (div_pos hr hv)
  have hU : 0≤U := by exact div_nonneg (by unfold Piece.U charge; positivity) hell.le
  have hts := (coef_large_scales N hN).1.le
  have he : 0≤eStar N := by unfold eStar a0 scH likelihoodScale charge scD scd powScale; positivity
  have hb : 0≤b := by unfold b; positivity
  have hm : 0≤Q.m N := by unfold Piece.m scTau powScale; positivity
  have hH : 0≤H := by unfold H; positivity
  have hF (i j : Fin N) (hi : i∈R) : |F i j|≤H*W (w i) (w j) := by
    have ha : ‖(ci i).1‖≤K*b := (le_max_left _ _).trans (hfull i hi)
    calc
      _ ≤ ‖Q.G E N t (w i) (w j)‖*‖(ci i).1‖ := (Q.G E N t (w i) (w j)).le_opNorm _
      _ ≤ Cg*U*W (w i) (w j)*(K*b) := mul_le_mul (hG _ _) ha (norm_nonneg _) (by positivity [hW (w i) (w j)])
      _ = _ := by unfold H; ring
  have hrow' (i : Fin N) (hi : i∈R) : ∑ j∈R.erase i,|F i j|≤H*(K*(1+Q.m N)) := by
    apply (sum_le_sum fun j _=>hF i j hi).trans
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow i hi) hH
  have hcol' (j : Fin N) (hj : j∈R) : ∑ i∈R.erase j,|F i j|≤H*(K*(1+Q.m N)) := by
    apply (sum_le_sum fun i hi=>hF i j (mem_erase.mp hi).2).trans
    simp_rw [hWs _ (w j)]
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow j hj) hH
  have hd := central_off_delete R S hS F (H*(K*(1+Q.m N))) (by positivity) hrow' hcol'
  have hcard : ((R\S).card:ℝ)≤B*pPlus (scH N) N := (by exact_mod_cast Finset.card_le_card (show R\S⊆Sᶜ from fun i hi=>mem_compl.mpr (mem_sdiff.mp hi).2) : ((R\S).card:ℝ)≤(Sᶜ.card:ℝ)).trans hSc
  have hs := mid_linear_omit_scale hN hQ
  have hdel : |centralOffSum R F-centralOffSum S F|≤80*Cg*K^2*B*(likelihoodScale N*scH N)*(N:ℝ)^(-10000*eta) := by
    calc
      _ ≤ _ := hd
      _ ≤ 2*(B*pPlus (scH N) N)*(H*(K*(1+Q.m N))) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) (by positivity)
      _ = (2*Cg*K^2*B)*(U*(1+Q.m N)*b*pPlus (scH N) N) := by unfold H; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)
  have heq : centralOffSum S F=centralOffSum R F-(centralOffSum R F-centralOffSum S F) := by ring
  change |centralOffSum S F|≤_
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add hR hdel)

end ChaosF.Proofs
