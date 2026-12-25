module
public import ChaosF.Section5.Proofs.BallVisits
public import ChaosF.Section5.Proofs.CentralPairPrice
public import ChaosF.Section5.Proofs.CentralPieceJets
public import ChaosF.Section5.Proofs.MidDyadicCount

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset MeasureTheory Classical
open scoped ENNReal

theorem central_cube_dyadic_index {N : ℕ} (hN : 2≤N) {J : ℕ} (hJ : (N:ℝ)<(2:ℝ)^J)
    {l : ℕ} (hl : scH N≤(2⁻¹:ℝ)^l) : l<J := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hlow : (N:ℝ)⁻¹≤scH N := by
    unfold scH powScale
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hl' : ((2:ℝ)^J)⁻¹ < scH N := (inv_strictAnti₀ hn hJ).trans_le hlow
  by_contra h
  have hp : (2:ℝ)^J≤2^l := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [inv_pow] at hl
  exact (not_lt_of_ge (hl.trans (inv_anti₀ (by positivity) hp))) hl'

/-- Finite family intersection and common omission list at all light
cover scales. Only O(log N) events are intersected. -/
theorem central_cube_ball_union (Bs : ℕ→ℝ) (T pad Cf cf a A CM C₀ : ℝ) (m₀ : ℕ)
    (ha : 0<a) (hA : 1≤A) (hC₀ : 1≤C₀) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→∀ I : Step N,I.Inner→I.InTime T→∀ back,
      ∀ M : Phase→Phase→Phase,IsRecv CM M→∀ Q : Piece,Q.Ok N Bs→Q.Central N→
      ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w∈G,
        let K₀ := C₀*logScale N^m₀
        let K := C*logScale N^m
        ∃ D : Finset (Fin N),(D.card:ℝ)≤K*likelihoodScale N ∧
          ∀ Y, (Y=scH N ∨ (Y∈Icc (scH N) 1 ∧ ∃ l : ℕ,Y=(2⁻¹:ℝ)^l))→
            ∀ Cs : Finset Pos,(Cs : Set Pos)⊆posGrid N→(Cs.card:ℝ)≤2*K₀*likelihoodScale N→
              (∑ i∈Dᶜ,∑ j∈Dᶜ.erase i,if InBalls (K₀*Y) Cs (w i).1 then Q.I E N A I.b (w i) (w j) else 0)≤
                K*(likelihoodScale N*(1+Q.m N)+N*(Cs.card*(K₀*Y)^3)*Q.m N) ∧
              (∑ i∈Dᶜ,∑ j∈Dᶜ.erase i,if InBalls (K₀*Y) Cs (w i).1 ∨ InBalls (K₀*Y) Cs (w j).1 then
                Q.I E N A I.b (w i) (w j)*(∑ k∈(edges (coefA I E back M w) (Q.tc N) i).erase j,edgeD (coefA I E back M w) Q.ell i k) else 0)≤
                K*(likelihoodScale N*(1+Q.m N)+N*(Cs.card*(K₀*Y)^3)*Q.m N*(charge N*scH N/Q.ell^2)) := by
  have hC₀0 : 0≤C₀ := zero_le_one.trans hC₀
  obtain ⟨Cb,hCb,mb,Nb,hb⟩ := ball_visits_proof Bs T pad Cf cf (a+1) A CM (2*C₀) (m₀+1) (by positivity) hA
  obtain ⟨Nc,hNc⟩ := RepulsiveChaos.polylog_le_rpow (100315*eta) 6 (by norm_num [eta]) 1 (by norm_num)
  refine ⟨6*Cb,by positivity,mb+1,Nb+Nc+⌈Real.exp C₀⌉₊,?_⟩
  intro E hE hET N hNN hN I hI ht back M hM Q hQ hc
  let K₀ := C₀*logScale N^m₀
  let K := 6*Cb*logScale N^(mb+1)
  have hlog := mid_logScale_one_le N hN
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hp : 1≤likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hh1 : scH N≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [scH,powScale,eta])
  have hK₀ : 1≤K₀ := one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hlog)
  have hK₀0 : 0≤K₀ := zero_le_one.trans hK₀
  have hC₀log : C₀≤logScale N := by
    have hceil : (⌈Real.exp C₀⌉₊:ℝ)≤N := by exact_mod_cast (show ⌈Real.exp C₀⌉₊≤N by omega)
    have h := (Nat.le_ceil (Real.exp C₀)).trans hceil
    unfold logScale RepulsiveChaos.logScale
    rw [←Real.log_exp C₀]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  have hK₀log : K₀≤logScale N^(m₀+1) := by
    unfold K₀
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right hC₀log (pow_nonneg (zero_le_one.trans hlog) _)).trans_eq (by ring)
  obtain ⟨n,hncover,hnlog⟩ := mid_dyadic_count N 1 hN
  simp only [pow_one] at hncover
  norm_num at hnlog
  let radius : Option (Fin n)→ℝ := fun j=>match j with | none=>K₀*scH N | some l=>K₀*max (scH N) ((2⁻¹:ℝ)^l.val)
  have hR (j : Option (Fin n)) : radius j∈Icc (scH N) (logScale N^(m₀+1)) := by
    cases j with
    | none => exact ⟨le_mul_of_one_le_left hh.le hK₀,(mul_le_of_le_one_right hK₀0 hh1).trans hK₀log⟩
    | some l =>
      have hhmax : scH N≤max (scH N) ((2⁻¹:ℝ)^l.val) := le_max_left _ _
      have hmax1 : max (scH N) ((2⁻¹:ℝ)^l.val)≤1 := max_le hh1 (pow_le_one₀ (by norm_num) (by norm_num))
      exact ⟨hhmax.trans (le_mul_of_one_le_left (hh.le.trans hhmax) hK₀),(mul_le_of_le_one_right hK₀0 hmax1).trans hK₀log⟩
  have H (j : Option (Fin n)) := hb E hE hET N (by omega) hN I hI ht back M hM Q hQ
    (central_radius hN hQ hc) (radius j) (hR j)
  choose G hGG hGW using H
  let G₀ := ⋂ j,G j
  have hcard : (Fintype.card (Option (Fin n)):ℝ)≤6*logScale N := by
    rw [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    linarith only [hnlog,hlog]
  have hpL : 6*logScale N≤likelihoodScale N := by
    have h := hNc N (by omega)
    simpa only [pow_one,logScale,likelihoodScale] using h
  have hGp : SampleGood a 1 (productLaw E.f I.b N) G₀ := by
    refine ⟨MeasurableSet.iInter fun j=>(hGG j).1,?_⟩
    unfold G₀
    rw [compl_iInter,one_mul]
    apply (measure_iUnion_fintype_le _ _).trans
    calc
      _ ≤ ∑ _j : Option (Fin n), ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N)) :=
        sum_le_sum fun j _=>by simpa only [one_mul] using (hGG j).2
      _ = ENNReal.ofReal ((Fintype.card (Option (Fin n)):ℝ)*Real.exp (-(a+1)*likelihoodScale N)) := by
        rw [sum_const,card_univ,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have hh := (hcard.trans hpL).trans (show likelihoodScale N≤Real.exp (likelihoodScale N) by linarith [Real.add_one_le_exp (likelihoodScale N)])
        calc _ ≤ Real.exp (likelihoodScale N)*Real.exp (-(a+1)*likelihoodScale N) :=
          mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
             _ = _ := by rw [←Real.exp_add]; congr 1; ring)
  refine ⟨G₀,hGp,?_⟩
  intro w hw
  have hW (j : Option (Fin n)) : w∈G j := mem_iInter.mp hw j
  choose D hD htests using fun j=>hGW j w (hW j)
  let D₀ := univ.biUnion D
  have hsub (j : Option (Fin n)) : D₀ᶜ⊆(D j)ᶜ := by
    intro i hi
    exact mem_compl.mpr fun hh=>mem_compl.mp hi (mem_biUnion.mpr ⟨j,mem_univ _,hh⟩)
  have hD₀ : (D₀.card:ℝ)≤K*likelihoodScale N := by
    calc
      _ ≤ ∑ j : Option (Fin n),((D j).card:ℝ) := by
        exact_mod_cast card_biUnion_le (s:=univ) (t:=D)
      _ ≤ ∑ _j : Option (Fin n),Cb*logScale N^mb*likelihoodScale N := sum_le_sum fun j _=>hD j
      _ = (Fintype.card (Option (Fin n)):ℝ)*(Cb*logScale N^mb*likelihoodScale N) := by simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by unfold K; rw [pow_succ]; ring)
  have hK : Cb*logScale N^mb≤K := by
    unfold K; rw [pow_succ]; nlinarith only [mul_le_mul_of_nonneg_right hlog (show 0≤Cb*logScale N^mb by positivity),show 0≤Cb*logScale N^mb*logScale N by positivity]
  refine ⟨D₀,hD₀,?_⟩
  intro Y hY Cs hCs hsize
  obtain ⟨j,hj⟩ : ∃ j : Option (Fin n),radius j=K₀*Y := by
    rcases hY with rfl|⟨hY,ℓ,rfl⟩
    · exact ⟨none,rfl⟩
    · refine ⟨some ⟨ℓ,central_cube_dyadic_index hN hncover hY.1⟩,?_⟩
      change K₀*max (scH N) ((2⁻¹:ℝ)^ℓ)=K₀*((2⁻¹:ℝ)^ℓ)
      rw [max_eq_right hY.1]
  have hsize' : (Cs.card:ℝ)≤2*C₀*logScale N^(m₀+1)*likelihoodScale N := hsize.trans (by
    rw [pow_succ]
    have hp0 := zero_le_one.trans hp
    nlinarith only [mul_le_mul_of_nonneg_right hlog (show 0≤2*C₀*logScale N^m₀*likelihoodScale N by positivity)])
  obtain ⟨_,hpair,htriple⟩ := htests j Cs hCs hsize'
  have hpair' := hpair
  rw [hj] at hpair' htriple
  have hW0 := (central_piece_scales hN hQ hc E A I.b).2.2.2.2
  have hm : 0≤Q.m N := by unfold Piece.m scTau powScale; positivity
  have hℓ : 0<Q.ell := (central_piece_scales hN hQ hc E A I.b).1
  have hq : 0≤charge N := by unfold charge; positivity
  have hp0 : 0≤likelihoodScale N := zero_le_one.trans hp
  have hY0 : 0≤Y := by
    rcases hY with h|⟨h,_⟩
    · rw [h]; exact hh.le
    · exact hh.le.trans h.1
  refine ⟨?_,?_⟩
  · have hsubpair : ∑ i∈D₀ᶜ,∑ j'∈D₀ᶜ.erase i,
        (if InBalls (K₀*Y) Cs (w i).1 then Q.I E N A I.b (w i) (w j') else 0)≤
        ∑ i∈(D j)ᶜ,∑ j'∈(D j)ᶜ.erase i,
        (if InBalls (K₀*Y) Cs (w i).1 then Q.I E N A I.b (w i) (w j') else 0) :=
      (sum_le_sum fun i _=>sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ (hsub j)) fun j' _ _=>by split; exact hW0 _ _; exact le_rfl).trans
      (sum_le_sum_of_subset_of_nonneg (hsub j) fun i _ _=>sum_nonneg fun j' _=>by split; exact hW0 _ _; exact le_rfl)
    exact hsubpair.trans (hpair'.trans (mul_le_mul_of_nonneg_right hK (by positivity)))
  · have hpos (i j : Fin N) : 0≤Q.I E N A I.b (w i) (w j)*
        (∑ k∈(edges (coefA I E back M w) (Q.tc N) i).erase j,edgeD (coefA I E back M w) Q.ell i k) :=
      mul_nonneg (hW0 _ _) (sum_nonneg fun k _=>central_edge_nonneg _ _ _ _)
    have hsubtr : ∑ i∈D₀ᶜ,∑ j'∈D₀ᶜ.erase i,
        (if InBalls (K₀*Y) Cs (w i).1 ∨ InBalls (K₀*Y) Cs (w j').1 then Q.I E N A I.b (w i) (w j')*
          (∑ k∈(edges (coefA I E back M w) (Q.tc N) i).erase j',edgeD (coefA I E back M w) Q.ell i k) else 0)≤
        ∑ i∈(D j)ᶜ,∑ j'∈(D j)ᶜ.erase i,
        (if InBalls (K₀*Y) Cs (w i).1 ∨ InBalls (K₀*Y) Cs (w j').1 then Q.I E N A I.b (w i) (w j')*
          (∑ k∈(edges (coefA I E back M w) (Q.tc N) i).erase j',edgeD (coefA I E back M w) Q.ell i k) else 0) :=
      (sum_le_sum fun i _=>sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ (hsub j)) fun j' _ _=>by split; exact hpos _ _; exact le_rfl).trans
      (sum_le_sum_of_subset_of_nonneg (hsub j) fun i _ _=>sum_nonneg fun j' _=>by split; exact hpos _ _; exact le_rfl)
    exact hsubtr.trans ((htriple hc).trans (mul_le_mul_of_nonneg_right hK (by positivity)))

end ChaosF.Proofs
