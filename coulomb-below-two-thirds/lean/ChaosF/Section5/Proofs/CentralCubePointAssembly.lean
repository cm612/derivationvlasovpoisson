module
public import ChaosF.Section5.Proofs.CentralCubeOnList

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory

set_option maxHeartbeats 650000 in
theorem central_cube_point_assembly {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece} (hQ : Q.Ok N Bs)
    (hc : Q.Central N) (E : Env) (A t : ℝ) (w : Config N) (aa : Fin N→Fin N→Phase) (g : Phase→Phase×ℝ)
    (K K₀ Λl Λb Λq Λc Λe Λp δ δe δp : ℝ)
    (hK : 1≤K) (hK₀ : 1≤K₀) (hK₀K : K₀≤K) (hlK₀ : Λl≤K₀) (hbK : Λb≤K) (hqK : Λq≤K)
    (hcK : Λc≤K) (heK : Λe≤K) (hpK : Λp≤K)
    (hδ : likelihoodScale N*scH N*(N:ℝ)^(-(eta/100))≤δ) (hδe : δe≤δ) (hδp : δp≤δ)
    (Dl Db Dq Dc De Dp : Finset (Fin N))
    (hDl : (Dl.card:ℝ)≤Λl*likelihoodScale N) (hDb : (Db.card:ℝ)≤Λb*likelihoodScale N)
    (hDq : (Dq.card:ℝ)≤Λq*likelihoodScale N) (hDc : (Dc.card:ℝ)≤Λc*likelihoodScale N)
    (hDe : (De.card:ℝ)≤Λe*likelihoodScale N) (hDp : (Dp.card:ℝ)≤Λp*likelihoodScale N)
    (Cs₀ : Finset Pos) (hCs₀ : (Cs₀ : Set Pos)⊆posGrid N) (hn₀ : (Cs₀.card:ℝ)≤Λl*likelihoodScale N)
    (n : ℕ) (y Bv : Fin n→ℝ) (Cs : Fin n→Finset Pos) (hnB : (n:ℝ)≤Λl)
    (hfamily : ∀ l,y l∈Icc (scH N) 1 ∧ (∃ k:ℕ,y l=(2⁻¹:ℝ)^k) ∧ aTh N≤Bv l ∧ Bv l≤Λl*bStar' N ∧
      (Cs l:Set Pos)⊆posGrid N ∧ ((Cs l).card:ℝ)≤Λl*(likelihoodScale N/(N*y l*Bv l^2)+likelihoodScale N/(N*y l^2*Bv l)))
    (hsmall : ∀ i∈Dlᶜ,¬InBalls (Λl*scH N) Cs₀ (w i).1→
      ‖∑ k∈(univ.erase i).filter (fun k=>‖aa i k‖≤tStar N),aa i k‖≤Λl*(tStar N+∑ l,if InBalls (Λl*y l) (Cs l) (w i).1 then scH N*Bv l else 0))
    (hball : ∀ Y,(Y=scH N ∨ (Y∈Icc (scH N) 1 ∧ ∃ l : ℕ,Y=(2⁻¹:ℝ)^l))→
        ∀ Cs : Finset Pos,(Cs : Set Pos)⊆posGrid N→(Cs.card:ℝ)≤2*K₀*likelihoodScale N→
          (∑ i∈Dbᶜ,∑ j∈Dbᶜ.erase i,if InBalls (K₀*Y) Cs (w i).1 then Q.I E N A t (w i) (w j) else 0)≤
            Λb*(likelihoodScale N*(1+Q.m N)+N*(Cs.card*(K₀*Y)^3)*Q.m N) ∧
          (∑ i∈Dbᶜ,∑ j∈Dbᶜ.erase i,if InBalls (K₀*Y) Cs (w i).1 ∨ InBalls (K₀*Y) Cs (w j).1 then
            Q.I E N A t (w i) (w j)*(∑ k∈(edges aa (Q.tc N) i).erase j,edgeD aa Q.ell i k) else 0)≤
            Λb*(likelihoodScale N*(1+Q.m N)+N*(Cs.card*(K₀*Y)^3)*Q.m N*(charge N*scH N/Q.ell^2)))
    (hdegree : ∀ i∈Dqᶜ,((univ.filter (fun k=>tStar N<‖aa i k‖ ∨ tStar N<‖aa k i‖)).card:ℝ)≤Λq)
    (hclass : ∀ i∈Dcᶜ,‖coefC g aa i‖≤Λc*(Q.ell+tStar N+eStar N))
    (hrare : centralOffSum Deᶜ (fun i j=>Q.U N*Q.I E N A t (w i) (w j)*
      (rowD aa Q.ell (Q.tc N) i*(Q.kap N+rowZ aa Q.ell (Q.tc N) j)+rowB aa Q.ell (Q.tc N) i))≤δe)
    (hpos : centralOffSum Dpᶜ (fun i j=>Q.U N*Q.I E N A t (w i) (w j)*F0 (rowU aa Q.ell (Q.tc N) i))≤
       Λp*(scH N*scTau N^3*Q.r/Q.ar N^2)+δp)
    (hdiag : centralOffSum Dpᶜ (fun i j=>Q.U N/Q.ell*Q.I E N A t (w i) (w j)*min Q.ell ‖aa i j‖)≤δp) :
    ∃ D J : Finset (Fin N),(D.card:ℝ)≤6*K*likelihoodScale N ∧
    centralOffSum (Dᶜ\J) (fun i j=>Q.U N*Q.I E N A t (w i) (w j)*
      (F1 (rowU aa Q.ell (Q.tc N) i)+rowD aa Q.ell (Q.tc N) i*
        (min 1 (rowU aa Q.ell (Q.tc N) i)+min 1 (rowU aa Q.ell (Q.tc N) j))))≤10000*K^14*δ ∧
    centralOffSum Dᶜ (fun i j=>if i∈J ∨ j∈J then Q.U N*Q.I E N A t (w i) (w j)*
      (1+rowZ aa Q.ell (Q.tc N) i+rowZ aa Q.ell (Q.tc N) j+
        (‖coefC g aa i‖+‖coefC g aa j‖)/Q.ell) else 0)≤120*K^6*(likelihoodScale N*scH N)*(N:ℝ)^(-20000*eta) := by
  let W := fun i j=>Q.I E N A t (w i) (w j)
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp0 : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  obtain ⟨hell,hU,hκ,htc,hW⟩ := central_piece_scales hN hQ hc E A t
  have ht0 : 0≤tStar N := by unfold tStar; positivity
  let D := Dl∪Db∪Dq∪Dc∪De∪Dp
  let S := Dᶜ
  let J := S.filter (fun i=>InBalls (K₀*scH N) Cs₀ (w i).1)
  have hDl' : (Dl.card:ℝ)≤K*likelihoodScale N := hDl.trans (mul_le_mul_of_nonneg_right (hlK₀.trans hK₀K) hp0.le)
  have hDb' : (Db.card:ℝ)≤K*likelihoodScale N := hDb.trans (mul_le_mul_of_nonneg_right hbK hp0.le)
  have hDq' : (Dq.card:ℝ)≤K*likelihoodScale N := hDq.trans (mul_le_mul_of_nonneg_right hqK hp0.le)
  have hDc' : (Dc.card:ℝ)≤K*likelihoodScale N := hDc.trans (mul_le_mul_of_nonneg_right hcK hp0.le)
  have hDe' : (De.card:ℝ)≤K*likelihoodScale N := hDe.trans (mul_le_mul_of_nonneg_right heK hp0.le)
  have hDp' : (Dp.card:ℝ)≤K*likelihoodScale N := hDp.trans (mul_le_mul_of_nonneg_right hpK hp0.le)
  have hD : (D.card:ℝ)≤6*K*likelihoodScale N := by
    have hu (X Y : Finset (Fin N)) : ((X∪Y).card:ℝ)≤(X.card:ℝ)+Y.card := by exact_mod_cast card_union_le X Y
    unfold D
    linarith only [hu (Dl∪Db∪Dq∪Dc∪De) Dp,hu (Dl∪Db∪Dq∪Dc) De,hu (Dl∪Db∪Dq) Dc,hu (Dl∪Db) Dq,
      hu Dl Db,hDl',hDb',hDq',hDc',hDe',hDp']
  have hSl : S⊆Dlᶜ := by intro i hi; simp [S,D] at hi ⊢; tauto
  have hSb : S⊆Dbᶜ := by intro i hi; simp [S,D] at hi ⊢; tauto
  have hSq : S⊆Dqᶜ := by intro i hi; simp [S,D] at hi ⊢; tauto
  have hSc : S⊆Dcᶜ := by intro i hi; simp [S,D] at hi ⊢; tauto
  have hSe : S⊆Deᶜ := by intro i hi; simp [S,D] at hi ⊢; tauto
  have hSp : S⊆Dpᶜ := by intro i hi; simp [S,D] at hi ⊢; tauto
  have hn₀' : (Cs₀.card:ℝ)≤K₀*likelihoodScale N := hn₀.trans (mul_le_mul_of_nonneg_right hlK₀ hp0.le)
  have hnB' : (n:ℝ)≤K₀ := hnB.trans hlK₀
  have haTh : 0<aTh N := (Real.rpow_pos_of_pos hn _).trans_le (central_cube_basic_powers N hN).1
  have hBs' : 0≤bStar' N := by unfold bStar' charge; positivity
  have hr := (Real.rpow_pos_of_pos hn (-5:ℝ)).trans_le hQ.low
  have hms : 0≤Q.m N := by unfold Piece.m scTau powScale; positivity
  have hfamily' (l : Fin n) : y l∈Icc (scH N) 1 ∧ aTh N≤Bv l ∧ Bv l≤K₀*bStar' N ∧
      ((Cs l).card:ℝ)≤K₀*(likelihoodScale N/(N*y l*Bv l^2)+likelihoodScale N/(N*y l^2*Bv l)) := by
    obtain ⟨hy,_,hB,hB',_,hco⟩ := hfamily l
    have hy0 := hh.le.trans hy.1
    have hB0 := haTh.le.trans hB
    exact ⟨hy,hB,hB'.trans (mul_le_mul_of_nonneg_right hlK₀ hBs'),hco.trans (mul_le_mul_of_nonneg_right hlK₀ (by positivity))⟩
  have hsmall' (i : Fin N) (hi : i∈S) (hi' : ¬InBalls (K₀*scH N) Cs₀ (w i).1) :
      ‖∑ k∈(univ.erase i).filter (fun k=>‖aa i k‖≤tStar N),aa i k‖≤
          K₀*(tStar N+∑ l,if InBalls (K₀*y l) (Cs l) (w i).1 then scH N*Bv l else 0) := by
    have hmon (l : Fin n) : InBalls (Λl*y l) (Cs l) (w i).1→InBalls (K₀*y l) (Cs l) (w i).1 := by
      rintro ⟨z,hz,hz'⟩
      exact ⟨z,hz,hz'.trans (mul_le_mul_of_nonneg_right hlK₀ (hh.le.trans (hfamily' l).1.1))⟩
    have hnot : ¬InBalls (Λl*scH N) Cs₀ (w i).1 := by
      rintro ⟨z,hz,hz'⟩
      exact hi' ⟨z,hz,hz'.trans (mul_le_mul_of_nonneg_right hlK₀ hh.le)⟩
    have hs : (∑ l,if InBalls (Λl*y l) (Cs l) (w i).1 then scH N*Bv l else 0)≤
        ∑ l,if InBalls (K₀*y l) (Cs l) (w i).1 then scH N*Bv l else 0 := by
      apply sum_le_sum
      intro l _
      by_cases hl : InBalls (Λl*y l) (Cs l) (w i).1
      · simp [hl,hmon l hl]
      · simp only [hl,if_false]
        split
        · exact mul_nonneg hh.le (haTh.le.trans (hfamily' l).2.1)
        · exact le_rfl
    have hs0 : 0≤∑ l,if InBalls (K₀*y l) (Cs l) (w i).1 then scH N*Bv l else 0 :=
      sum_nonneg fun l _=>by split; exact mul_nonneg hh.le (haTh.le.trans (hfamily' l).2.1); exact le_rfl
    exact (hsmall i (hSl hi) hnot).trans (mul_le_mul hlK₀ (add_le_add le_rfl hs) (by
      have h₁ : 0≤∑ l,if InBalls (Λl*y l) (Cs l) (w i).1 then scH N*Bv l else 0 :=
        sum_nonneg fun l _=>by split; exact mul_nonneg hh.le (haTh.le.trans (hfamily' l).2.1); exact le_rfl
      exact add_nonneg ht0 h₁) (zero_le_one.trans hK₀))
  have hg (i : Fin N) (hi : i∈S) : ‖coefC g aa i‖≤K*(Q.ell+tStar N+eStar N) := by
    have hes : 0≤eStar N := by unfold eStar a0 charge scD scd powScale; positivity
    exact (hclass i (hSc hi)).trans (mul_le_mul_of_nonneg_right hcK (by positivity))
  have hnear := (hball (scH N) (Or.inl rfl) Cs₀ hCs₀ (hn₀'.trans (by nlinarith [mul_nonneg (zero_le_one.trans hK₀) hp0.le]))).1
  have hnear' : centralOffSum S (fun i j=>if InBalls (K₀*scH N) Cs₀ (w i).1 then W i j else 0)≤
      K*(likelihoodScale N*(1+Q.m N)+N*(Cs₀.card*(K₀*scH N)^3)*Q.m N) := by
    apply (central_cube_off_restrict S Dbᶜ hSb _ (fun i j=>by split; exact hW _ _; exact le_rfl)).trans
    exact hnear.trans (mul_le_mul_of_nonneg_right hbK (by positivity))
  have hfar (l : Fin n) := hball (y l) (Or.inr ⟨(hfamily l).1,(hfamily l).2.1⟩) (Cs l) (hfamily l).2.2.2.2.1
    (central_cube_count_caps hN K₀ (y l) (Bv l) (Cs l).card (zero_le_one.trans hK₀) (hfamily' l).1.1 (hfamily' l).2.1 (hfamily' l).2.2.2)
  have hpair' (l : Fin n) : centralOffSum S (fun i j=>if InBalls (K₀*y l) (Cs l) (w i).1 then W i j else 0)≤
      K*(likelihoodScale N*(1+Q.m N)+N*((Cs l).card*(K₀*y l)^3)*Q.m N) := by
    have hy0 := hh.le.trans (hfamily' l).1.1
    apply (central_cube_off_restrict S Dbᶜ hSb _ (fun i j=>by split; exact hW _ _; exact le_rfl)).trans
    exact (hfar l).1.trans (mul_le_mul_of_nonneg_right hbK (by positivity))
  have hmixed' (l : Fin n) : centralOffSum S (fun i j=>if InBalls (K₀*y l) (Cs l) (w i).1 ∨ InBalls (K₀*y l) (Cs l) (w j).1 then
      W i j*(∑ k∈(edges aa (Q.tc N) i).erase j,edgeD aa Q.ell i k) else 0)≤
      K*(likelihoodScale N*(1+Q.m N)+N*((Cs l).card*(K₀*y l)^3)*Q.m N*(charge N*scH N/Q.ell^2)) := by
    have hy0 := hh.le.trans (hfamily' l).1.1
    have hq0 : 0≤charge N := by unfold charge; positivity
    apply (central_cube_off_restrict S Dbᶜ hSb _ (fun i j=>by
      split; exact mul_nonneg (hW _ _) (sum_nonneg fun k _=>by unfold edgeD; positivity); exact le_rfl)).trans
    exact (hfar l).2.trans (mul_le_mul_of_nonneg_right hbK (by positivity))
  have hpos' : centralOffSum S (fun i j=>Q.U N*W i j*F0 (rowU aa Q.ell (Q.tc N) i))≤
      K*(scH N*scTau N^3*Q.r/Q.ar N^2)+δ := by
    apply (central_cube_off_restrict S Dpᶜ hSp _ (fun i j=>by unfold F0 rowU; positivity [hW (w i) (w j)])).trans
    exact hpos.trans (add_le_add (mul_le_mul_of_nonneg_right hpK (by unfold scTau powScale; positivity)) hδp)
  have hdiag' : centralOffSum S (fun i j=>Q.U N/Q.ell*W i j*min Q.ell ‖aa i j‖)≤δ :=
    (central_cube_off_restrict S Dpᶜ hSp _ (fun i j=>by positivity [hW (w i) (w j)])).trans (hdiag.trans hδp)
  have hrare' : centralOffSum S (fun i j=>Q.U N*W i j*(rowD aa Q.ell (Q.tc N) i*(Q.kap N+rowZ aa Q.ell (Q.tc N) j)+rowB aa Q.ell (Q.tc N) i))≤δ := by
    apply (central_cube_off_restrict S Deᶜ hSe _ (fun i j=>by
      obtain ⟨hdi,hzi,hbi,hui⟩ := central_row_nonneg aa hell i (tc:=Q.tc N)
      obtain ⟨hdj,hzj,hbj,huj⟩ := central_row_nonneg aa hell j (tc:=Q.tc N)
      positivity [hW (w i) (w j)])).trans
    exact hrare.trans hδe
  obtain ⟨hgood,hbad⟩ := central_cube_on_list hN hQ hc E A t S w aa g K K₀ δ
    hK hK₀ hK₀K hδ Cs₀ y Bv Cs hn₀' hnB' hfamily'
    (fun i hi=>(hdegree i (hSq hi)).trans hqK) hg hsmall' hnear' hpair' hmixed' hpos' hdiag' hrare'
  exact ⟨D,J,hD,hgood,hbad⟩

end ChaosF.Proofs
