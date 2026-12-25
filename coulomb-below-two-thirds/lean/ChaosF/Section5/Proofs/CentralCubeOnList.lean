module
public import ChaosF.Section5.Proofs.CentralCubeTotal
public import ChaosF.Section5.Proofs.CentralCubeBallUnion

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical Set

set_option maxHeartbeats 650000 in
/-- The deterministic assembly on the common retained list. All of
the probabilistic inputs are exactly the existing row and ball tests,
with their original input/source sets. -/
theorem central_cube_on_list {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece}
    (hQ : Q.Ok N Bs) (hc : Q.Central N) (E : Env) (A t : ℝ)
    (S : Finset (Fin N)) (w : Config N)
    (a : Fin N→Fin N→Phase) (g : Phase→Phase×ℝ) (K K₀ δ : ℝ)
    (hK : 1≤K) (hK₀ : 1≤K₀) (hK₀K : K₀≤K)
    (hδ : (likelihoodScale N*scH N)*(N:ℝ)^(-(eta/100))≤δ)
    (Cs₀ : Finset Pos) {n : ℕ} (y Bv : Fin n→ℝ) (Cs : Fin n→Finset Pos)
    (hCs₀ : (Cs₀.card:ℝ)≤K₀*likelihoodScale N) (hn : (n:ℝ)≤K₀)
    (hfamily : ∀ l,y l∈Icc (scH N) 1 ∧ aTh N≤Bv l ∧ Bv l≤K₀*bStar' N ∧
      ((Cs l).card:ℝ)≤K₀*(likelihoodScale N/(N*y l*Bv l^2)+likelihoodScale N/(N*y l^2*Bv l)))
    (hdegree : ∀ i∈S,((univ.filter (fun k=>tStar N<‖a i k‖ ∨ tStar N<‖a k i‖)).card:ℝ)≤K)
    (hg : ∀ i∈S,‖coefC g a i‖≤K*(Q.ell+tStar N+eStar N))
    (hsmall : ∀ i∈S,¬InBalls (K₀*scH N) Cs₀ (w i).1→
      ‖∑ k∈(univ.erase i).filter (fun k=>‖a i k‖≤tStar N),a i k‖≤
          K₀*(tStar N+∑ l,if InBalls (K₀*y l) (Cs l) (w i).1 then scH N*Bv l else 0))
    (hnear : centralOffSum S (fun i j=>if InBalls (K₀*scH N) Cs₀ (w i).1 then Q.I E N A t (w i) (w j) else 0)≤
      K*(likelihoodScale N*(1+Q.m N)+N*(Cs₀.card*(K₀*scH N)^3)*Q.m N))
    (hpair : ∀ l,centralOffSum S (fun i j=>if InBalls (K₀*y l) (Cs l) (w i).1 then Q.I E N A t (w i) (w j) else 0)≤
      K*(likelihoodScale N*(1+Q.m N)+N*((Cs l).card*(K₀*y l)^3)*Q.m N))
    (hmix : ∀ l,centralOffSum S (fun i j=>if InBalls (K₀*y l) (Cs l) (w i).1 ∨ InBalls (K₀*y l) (Cs l) (w j).1 then
      Q.I E N A t (w i) (w j)*(∑ k∈(edges a (Q.tc N) i).erase j,edgeD a Q.ell i k) else 0)≤
      K*(likelihoodScale N*(1+Q.m N)+N*((Cs l).card*(K₀*y l)^3)*Q.m N*(charge N*scH N/Q.ell^2)))
    (hpos : centralOffSum S (fun i j=>Q.U N*Q.I E N A t (w i) (w j)*F0 (rowU a Q.ell (Q.tc N) i))≤
      K*(scH N*scTau N^3*Q.r/Q.ar N^2)+δ)
    (hdiag : centralOffSum S (fun i j=>Q.U N/Q.ell*Q.I E N A t (w i) (w j)*min Q.ell ‖a i j‖)≤δ)
    (hrare : centralOffSum S (fun i j=>Q.U N*Q.I E N A t (w i) (w j)*
      (rowD a Q.ell (Q.tc N) i*(Q.kap N+rowZ a Q.ell (Q.tc N) j)+rowB a Q.ell (Q.tc N) i))≤δ) :
    let J := S.filter (fun i=>InBalls (K₀*scH N) Cs₀ (w i).1)
    centralOffSum (S\J) (fun i j=>Q.U N*Q.I E N A t (w i) (w j)*
      (F1 (rowU a Q.ell (Q.tc N) i)+rowD a Q.ell (Q.tc N) i*
        (min 1 (rowU a Q.ell (Q.tc N) i)+min 1 (rowU a Q.ell (Q.tc N) j))))≤10000*K^14*δ ∧
    centralOffSum S (fun i j=>if i∈J ∨ j∈J then Q.U N*Q.I E N A t (w i) (w j)*
      (1+rowZ a Q.ell (Q.tc N) i+rowZ a Q.ell (Q.tc N) j+
        (‖coefC g a i‖+‖coefC g a j‖)/Q.ell) else 0)≤120*K^6*(likelihoodScale N*scH N)*(N:ℝ)^(-20000*eta) := by
  intro J
  let P₀ := fun i=>InBalls (K₀*scH N) Cs₀ (w i).1
  let P := fun l i=>InBalls (K₀*y l) (Cs l) (w i).1
  let Sg := S\J
  let W := fun i j=>Q.I E N A t (w i) (w j)
  let W' := fun i j=>Q.U N*W i j
  let D := fun (i j : Fin N)=>rowD a Q.ell (Q.tc N) i
  let u := rowU a Q.ell (Q.tc N)
  let v := fun l i=>if P l i then scH N*Bv l/Q.ell else 0
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn0 _
  have hh : 0<scH N := Real.rpow_pos_of_pos hn0 _
  have hδ0 : 0≤δ := (by positivity : 0≤(likelihoodScale N*scH N)*(N:ℝ)^(-(eta/100))).trans hδ
  have hK0 := zero_le_one.trans hK
  have hK₀0 := zero_le_one.trans hK₀
  have hsub : Sg⊆S := sdiff_subset
  obtain ⟨hell,hU,hκ,htc,hI0⟩ := central_piece_scales hN hQ hc E A t
  have hts := (ball_visit_central_scales hN hQ (central_radius hN hQ hc) hc).2.1
  have ht0 : 0≤tStar N := by unfold tStar; positivity
  have hW (i j : Fin N) : 0≤W i j := hI0 _ _
  have hW' (i j : Fin N) : 0≤W' i j := mul_nonneg hU (hW i j)
  have hD (i j : Fin N) : 0≤D i j := (central_row_nonneg a hell i (tc:=Q.tc N)).1
  have hu (i : Fin N) : 0≤u i := (central_row_nonneg a hell i (tc:=Q.tc N)).2.2.2
  have ha : 0<aTh N := (Real.rpow_pos_of_pos hn0 _).trans_le (central_cube_basic_powers N hN).1
  have hv (l : Fin n) (i : Fin N) : 0≤v l i := by
    unfold v; split
    · exact div_nonneg (mul_nonneg hh.le (ha.le.trans (hfamily l).2.1)) hell.le
    · exact le_rfl
  have hdeg (i : Fin N) (hi : i∈S) := central_cube_degree a hell hts i K (hdegree i hi)
  have hrow (i : Fin N) (hi : i∈Sg) : u i≤2*K*(Q.kap N+∑ l:Fin n,v l i) := by
    have hiS := hsub hi
    have hP : ¬P₀ i := fun h=>(mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hiS,h⟩)
    have h := hsmall i hiS hP
    have hterm (l : Fin n) : 0≤(if P l i then scH N*Bv l else 0) := by
      split; exact mul_nonneg hh.le (ha.le.trans (hfamily l).2.1); exact le_rfl
    have hsum0 := sum_nonneg fun l (_:l∈(univ:Finset (Fin n)))=>hterm l
    have hsmall' := h.trans (mul_le_mul_of_nonneg_right hK₀K (add_nonneg ht0 hsum0))
    have H := central_cube_row_cover a hell hts ht0 (rfl : Q.tc N=Q.kap N*Q.ell) hκ univ
      (fun l=>if P l i then scH N*Bv l else 0) (fun l _=>hterm l) i K hK0 (hdeg i hiS).1 hsmall'
    simpa only [v,ite_div,zero_div] using H
  obtain ⟨hbase,hdiag'⟩ := central_cube_baseline hN hQ hc E A t S a W hW K δ hK0 hδ0 hpos hdiag
  have hbase' : centralOffSum Sg (fun i j=>W' i j*Q.kap N*F0 (u i))≤(K+1)*δ := by
    apply (central_cube_off_restrict Sg S hsub _ (fun i j=>by unfold F0; positivity [hW' i j,hu i])).trans
    exact hbase.trans (by nlinarith only [mul_le_mul_of_nonneg_left hδ hK0])
  have hrare' : centralOffSum Sg (fun i j=>W' i j*D i j*Q.kap N)≤δ := by
    apply (central_cube_off_restrict Sg S hsub _ (fun i j=>by positivity [hW' i j,hD i j])).trans
    apply le_trans _ hrare
    apply central_off_le
    intro i hi j hj
    obtain ⟨hdi,hzi,hbi,hui⟩ := central_row_nonneg a hell i (tc:=Q.tc N)
    obtain ⟨hdj,hzj,hbj,huj⟩ := central_row_nonneg a hell j (tc:=Q.tc N)
    change W' i j*D i j*Q.kap N≤W' i j*(D i j*(Q.kap N+rowZ a Q.ell (Q.tc N) j)+rowB a Q.ell (Q.tc N) i)
    nlinarith only [mul_nonneg (hW' i j) (mul_nonneg hdi hzj),mul_nonneg (hW' i j) hbi]
  have hf (l : Fin n) :
      centralOffSum Sg (fun i j=>W' i j*F1 (v l i))≤12*K^7*δ ∧
      centralOffSum Sg (fun i j=>W' i j*D i j*(min 1 (v l i)+min 1 (v l j)))≤(8*K^5+2)*δ := by
    obtain ⟨hy,hB,hB',hcount⟩ := hfamily l
    have hB0 := ha.le.trans hB
    have hBstar : 0≤bStar' N := by unfold bStar' charge; positivity
    have hy0 := hh.le.trans hy.1
    have hcount' := hcount.trans (mul_le_mul_of_nonneg_right hK₀K (by positivity))
    have hV : 0≤((Cs l).card:ℝ)*(K₀*y l)^3 := by positivity
    have hV' : ((Cs l).card:ℝ)*(K₀*y l)^3≤((Cs l).card:ℝ)*(K*y l)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hK₀K hy0) 3) (by positivity)
    obtain ⟨hcube,hmixed⟩ := central_cube_far_bound hN hQ hc S (P l) W hW a K (y l) (Bv l) (Cs l).card _ δ hK
      hy hB (hB'.trans (mul_le_mul_of_nonneg_right hK₀K hBstar)) (by positivity) hcount' hV hV'
      (hpair l) (hmix l) hdiag'
    refine ⟨?_,?_⟩
    · apply (central_cube_off_restrict Sg S hsub _ (fun i j=>by unfold F1; positivity [hW' i j,hv l i])).trans
      exact hcube.trans (by
        have h := mul_le_mul_of_nonneg_left hδ (show 0≤12*K^7 by positivity)
        nlinarith only [h])
    · apply (central_cube_off_restrict Sg S hsub _ (fun i j=>by positivity [hW' i j,hD i j,hv l i,hv l j])).trans
      exact hmixed.trans (by
        have h := mul_le_mul_of_nonneg_left hδ (show 0≤8*K^5 by positivity)
        nlinarith only [h])
  constructor
  · exact central_cube_total Sg univ W' D u v K (Q.kap N) δ hK hκ hδ0 hW' hD hu hv
      (by simpa using hn.trans hK₀K) hrow hbase' hrare' (fun l _=>(hf l).1) (fun l _=>(hf l).2)
  · have hnear' := hnear.trans (central_cube_near_incidence hN hQ K K₀ Cs₀.card hK hK₀0 hK₀K (by positivity) hCs₀)
    have hhprice := central_cube_near_price hN hQ hc S P₀ W hW
      (fun i j=>central_piece_I_symm _ _ _ _ _ _ _) a g K hK (fun i hi=>(hdeg i hi).2) hg hnear'
    apply le_trans _ hhprice
    apply central_off_le
    intro i hi j hj
    have hj' := mem_of_mem_erase hj
    simp only [J,mem_filter,hi,hj',true_and]
    exact le_rfl

end ChaosF.Proofs
