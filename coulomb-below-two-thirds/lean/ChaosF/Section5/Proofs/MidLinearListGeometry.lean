module
public import ChaosF.Section5.Proofs.MidLinearActualList
public import ChaosF.Section5.Proofs.CentralCubeDeterministic

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory

set_option maxHeartbeats 500000 in
theorem mid_linear_list_geometry {N : ℕ} (I : Step N) (E : Env) (back : Bool)
    (M : Phase→Phase→Phase) (g : Phase→Phase×ℝ) (w : Config N) (Q : Piece)
    (μ : Measure Phase) (A A' Cf CM K δ : ℝ)
    (hK : 1≤K) (hU : 0≤Q.U N) (hell : 0<Q.ell) (hts : 0≤tStar N) (he : 0≤eStar N)
    (hh : 0≤scH N) (hm : 0≤Q.m N) (hγ : 0≤charge N/scRho N^2*scTau N^3+scTau N^4)
    (hg : IsClip Q.ell (tStar N) g)
    (hW : ∀ x y,0≤Q.I E N A I.b x y ∧ Q.I E N A I.b x y≤Q.I E N A' I.b x y)
    (hdom : ∀ x y,‖centralImpulse I E back M x y‖≤coefEnvelope E N Cf CM I.b x y)
    (S : Finset (Fin N))
    (hdeg : ∀ i∈S,((univ.filter fun j=>i≠j ∧ tStar N<coefEnvelope E N Cf CM I.b (w i) (w j)).card:ℝ)≤K)
    (hcap : ∀ i∈S,∀ j≠i,coefEnvelope E N Cf CM I.b (w i) (w j)≤Real.sqrt (scH N/likelihoodScale N))
    (hbig : ∑ i∈S,∑ j∈(univ.erase i).filter (fun j=>tStar N<coefEnvelope E N Cf CM I.b (w i) (w j)),coefEnvelope E N Cf CM I.b (w i) (w j)^2≤K*scH N)
    (hsmall : ∀ i∈S,∑ j∈univ.erase i,min (coefEnvelope E N Cf CM I.b (w i) (w j)^2) (tStar N^2)≤K*tStar N^2)
    (hsmallTot : ∑ i∈S,∑ j∈univ.erase i,min (coefEnvelope E N Cf CM I.b (w i) (w j)^2) (tStar N^2)≤K*scH N)
    (hfull : ∀ i∈S,‖coefC g (coefA I E back M w) i‖≤K*min (Q.ell+tStar N+eStar N) (Real.sqrt (scH N/likelihoodScale N)+tStar N+eStar N))
    (hfullSq : ∑ i∈S,‖coefC g (coefA I E back M w) i‖^2≤K*scH N)
    (hrow : ∀ i∈S,∑ j∈S.erase i,Q.I E N A' I.b (w i) (w j)≤K*(1+Q.m N))
    (hgram : ∀ i∈S,∑ j∈S,visitGram μ N (fun x y=>‖Q.G E N I.b x y‖) (w i) (w j)≤K*(charge N/scRho N^2*scTau N^3+scTau N^4))
    (hdiag : centralOffSum S (fun i j=>midDiagWeight Q E N A' Cf CM I.b (w i) (w j))≤δ) :
    let C := fun x y=>g (centralImpulse I E back M x y)
    let b := min (Q.ell+tStar N+eStar N) (Real.sqrt (scH N/likelihoodScale N)+tStar N+eStar N)
    ∀ R⊆S,
      (∀ i∈R,∑ j∈R.erase i,Q.I E N A' I.b (w i) (w j)≤K*(1+Q.m N)) ∧
      (∀ i∈R,∑ j∈R,visitGram μ N (fun x y=>‖Q.G E N I.b x y‖) (w i) (w j)≤K*(charge N/scRho N^2*scTau N^3+scTau N^4)) ∧
      (∀ i∈R,‖∑ j∈univ.erase i,C (w i) (w j)‖≤5*K*b) ∧
      (∑ i∈R,‖∑ j∈univ.erase i,C (w i) (w j)‖^2≤5*K*scH N) ∧
      (∀ i∈R,∑ j,‖midClipArray C w i j‖^2≤5*K*b^2) ∧
      (∑ i∈R,∑ j,‖midClipArray C w i j‖^2≤5*K*scH N) ∧
      centralOffSum R (fun i j=>Q.U N/Q.ell*Q.I E N A' I.b (w i) (w j)*‖C (w i) (w j)‖)≤δ ∧
      centralOffSum R (fun i j=>Q.U N/Q.ell*Q.I E N A I.b (w i) (w j)*min Q.ell ‖coefA I E back M w i j‖)≤δ := by
  intro C b R hR
  let V := fun i j : Fin N=>coefEnvelope E N Cf CM I.b (w i) (w j)
  have hV (i : Fin N) (hi : i∈S) (j : Fin N) (hj : j≠i) : ‖coefA I E back M w i j‖≤V i j ∧ V i j≤Real.sqrt (scH N/likelihoodScale N) := by
    exact ⟨by simpa [coefA,centralImpulse,V,hj] using hdom (w i) (w j),hcap i hi j hj⟩
  have hdeg' (i : Fin N) (hi : i∈S) : (((univ.erase i).filter (fun j=>tStar N<V i j)).card:ℝ)≤K := by
    have heq : (univ.erase i).filter (fun j=>tStar N<V i j)=univ.filter (fun j=>i≠j ∧ tStar N<coefEnvelope E N Cf CM I.b (w i) (w j)) := by
      ext j; simp [V,ne_comm]
    rw [heq]
    exact hdeg i hi
  obtain ⟨hsq,hTot⟩ := mid_clip_square S (coefA I E back M w) V g Q.ell (tStar N) (eStar N)
    (Real.sqrt (scH N/likelihoodScale N)) K (scH N) hell hts he (by positivity) (zero_le_one.trans hK) hh hg
    (fun i=>by simp [coefA]) hV hdeg' hsmall hsmallTot hbig
  have hB : 0≤b := by unfold b; positivity
  have hW' (x y : Phase) : 0≤Q.I E N A' I.b x y := (hW x y).1.trans (hW x y).2
  have hG0 (x y : Phase) : 0≤visitGram μ N (fun x y=>‖Q.G E N I.b x y‖) x y :=
    mul_nonneg (by positivity) (integral_nonneg fun z=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hD : centralOffSum R (fun i j=>midDiagWeight Q E N A' Cf CM I.b (w i) (w j))≤δ := by
    apply le_trans (central_cube_off_restrict R S hR _ _) hdiag
    intro i j
    unfold midDiagWeight
    exact mul_nonneg (mul_nonneg (div_nonneg hU hell.le) (hW' _ _)) (le_min (le_min (Real.sqrt_nonneg _) (by positivity)) ((norm_nonneg _).trans (hdom _ _)))
  obtain ⟨hd₁,hd₂⟩ := mid_actual_diag I E back M g w Q A A' Cf CM δ hg hU hell hts R hW
    (fun i hi j hj=>⟨hdom _ _,hcap i (hR hi) j hj⟩) hD
  refine ⟨?_,?_,?_,?_,?_,?_,hd₁,hd₂⟩
  · intro i hi
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i hR) (fun j _ _=>hW' _ _)).trans (hrow i (hR hi))
  · intro i hi
    exact (sum_le_sum_of_subset_of_nonneg hR (fun j _ _=>hG0 _ _)).trans (hgram i (hR hi))
  · intro i hi
    rw [show (∑ j∈univ.erase i,C (w i) (w j))=coefC g (coefA I E back M w) i from mid_actual_clip_row I E back M g w i]
    exact (hfull i (hR hi)).trans (by nlinarith only [mul_nonneg (zero_le_one.trans hK) hB])
  · simp_rw [show ∀ i,(∑ j∈univ.erase i,C (w i) (w j))=coefC g (coefA I E back M w) i from mid_actual_clip_row I E back M g w]
    exact ((sum_le_sum_of_subset_of_nonneg hR (fun i _ _=>sq_nonneg _)).trans hfullSq).trans (by nlinarith only [mul_nonneg (zero_le_one.trans hK) hh])
  · intro i hi
    simp_rw [show ∀ j,midClipArray C w i j=g (coefA I E back M w i j) from mid_actual_clip_eq I E back M g w Q.ell (tStar N) hg hts i]
    exact hsq i (hR hi)
  · simp_rw [show ∀ i j,midClipArray C w i j=g (coefA I E back M w i j) from mid_actual_clip_eq I E back M g w Q.ell (tStar N) hg hts]
    exact ((sum_le_sum_of_subset_of_nonneg hR (fun i _ _=>sum_nonneg fun j _=>sq_nonneg _)).trans hTot).trans (by nlinarith only [mul_nonneg (zero_le_one.trans hK) hh])

end ChaosF.Proofs
