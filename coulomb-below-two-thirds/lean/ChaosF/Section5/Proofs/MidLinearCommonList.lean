module
public import ChaosF.Section5.Proofs.MidLinearListGeometry

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory

theorem mid_five_lists {N : ℕ} (D₁ D₂ D₃ D₄ D₅ : Finset (Fin N)) (K p : ℝ)
    (h₁ : (D₁.card:ℝ)≤K*p) (h₂ : (D₂.card:ℝ)≤K*p) (h₃ : (D₃.card:ℝ)≤K*p)
    (h₄ : (D₄.card:ℝ)≤K*p) (h₅ : (D₅.card:ℝ)≤K*p) :
    ∃ D : Finset (Fin N),(D.card:ℝ)≤5*K*p ∧ Dᶜ⊆D₁ᶜ ∧ Dᶜ⊆D₂ᶜ ∧ Dᶜ⊆D₃ᶜ ∧ Dᶜ⊆D₄ᶜ ∧ Dᶜ⊆D₅ᶜ := by
  let D := (((D₁∪D₂)∪D₃)∪D₄)∪D₅
  have hu (S T : Finset (Fin N)) : ((S∪T).card:ℝ)≤(S.card:ℝ)+T.card := by exact_mod_cast card_union_le S T
  have hD : (D.card:ℝ)≤5*K*p := by
    unfold D
    linarith only [hu D₁ D₂,hu (D₁∪D₂) D₃,hu ((D₁∪D₂)∪D₃) D₄,hu (((D₁∪D₂)∪D₃)∪D₄) D₅,h₁,h₂,h₃,h₄,h₅]
  refine ⟨D,hD,?_,?_,?_,?_,?_⟩ <;> intro i hi <;> simp [D] at hi ⊢ <;> tauto

set_option maxHeartbeats 550000 in
theorem mid_linear_common_list {N : ℕ} (I : Step N) (E : Env) (back : Bool)
    (M : Phase→Phase→Phase) (g : Phase→Phase×ℝ) (w : Config N) (Q : Piece)
    (μ : Measure Phase) (A A' Cf CM K δ : ℝ)
    (hK : 1≤K) (hU : 0≤Q.U N) (hell : 0<Q.ell) (hts : 0≤tStar N) (he : 0≤eStar N)
    (hh : 0≤scH N) (hm : 0≤Q.m N) (hγ : 0≤charge N/scRho N^2*scTau N^3+scTau N^4)
    (hg : IsClip Q.ell (tStar N) g)
    (hW : ∀ x y,0≤Q.I E N A I.b x y ∧ Q.I E N A I.b x y≤Q.I E N A' I.b x y)
    (hdom : ∀ x y,‖centralImpulse I E back M x y‖≤coefEnvelope E N Cf CM I.b x y)
    (D₁ D₂ D₃ D₄ D₅ : Finset (Fin N))
    (h₁ : (D₁.card:ℝ)≤K*likelihoodScale N) (h₂ : (D₂.card:ℝ)≤K*likelihoodScale N)
    (h₃ : (D₃.card:ℝ)≤K*likelihoodScale N) (h₄ : (D₄.card:ℝ)≤K*likelihoodScale N)
    (h₅ : (D₅.card:ℝ)≤K*likelihoodScale N)
    (hdeg : ∀ i∉D₁,((univ.filter fun j=>i≠j ∧ tStar N<coefEnvelope E N Cf CM I.b (w i) (w j)).card:ℝ)≤K)
    (hcap : ∀ i∉D₁,∀ j≠i,coefEnvelope E N Cf CM I.b (w i) (w j)≤Real.sqrt (scH N/likelihoodScale N))
    (hbig : ∑ i∈D₁ᶜ,∑ j∈(univ.erase i).filter (fun j=>tStar N<coefEnvelope E N Cf CM I.b (w i) (w j)),coefEnvelope E N Cf CM I.b (w i) (w j)^2≤K*scH N)
    (hsmall : ∀ i∉D₂,∑ j∈univ.erase i,min (coefEnvelope E N Cf CM I.b (w i) (w j)^2) (tStar N^2)≤K*tStar N^2)
    (hsmallTot : ∑ i∈D₂ᶜ,∑ j∈univ.erase i,min (coefEnvelope E N Cf CM I.b (w i) (w j)^2) (tStar N^2)≤K*scH N)
    (hfull : ∀ i∈D₃ᶜ,‖coefC g (coefA I E back M w) i‖≤K*min (Q.ell+tStar N+eStar N) (Real.sqrt (scH N/likelihoodScale N)+tStar N+eStar N))
    (hfullSq : ∑ i∈D₃ᶜ,‖coefC g (coefA I E back M w) i‖^2≤K*scH N)
    (hrow : ∀ i,∑ j∈D₄ᶜ.erase i,Q.I E N A' I.b (w i) (w j)≤K*(1+Q.m N))
    (hgram : ∀ i∈D₄ᶜ,∑ j∈D₄ᶜ,visitGram μ N (fun x y=>‖Q.G E N I.b x y‖) (w i) (w j)≤K*(charge N/scRho N^2*scTau N^3+scTau N^4))
    (hdiag : centralOffSum D₅ᶜ (fun i j=>midDiagWeight Q E N A' Cf CM I.b (w i) (w j))≤δ) :
    let C := fun x y=>g (centralImpulse I E back M x y)
    let b := min (Q.ell+tStar N+eStar N) (Real.sqrt (scH N/likelihoodScale N)+tStar N+eStar N)
    ∃ D : Finset (Fin N),(D.card:ℝ)≤5*K*likelihoodScale N ∧ ∀ R⊆Dᶜ,
      (∀ i∈R,∑ j∈R.erase i,Q.I E N A' I.b (w i) (w j)≤K*(1+Q.m N)) ∧
      (∀ i∈R,∑ j∈R,visitGram μ N (fun x y=>‖Q.G E N I.b x y‖) (w i) (w j)≤K*(charge N/scRho N^2*scTau N^3+scTau N^4)) ∧
      (∀ i∈R,‖∑ j∈univ.erase i,C (w i) (w j)‖≤5*K*b) ∧
      (∑ i∈R,‖∑ j∈univ.erase i,C (w i) (w j)‖^2≤5*K*scH N) ∧
      (∀ i∈R,∑ j,‖midClipArray C w i j‖^2≤5*K*b^2) ∧
      (∑ i∈R,∑ j,‖midClipArray C w i j‖^2≤5*K*scH N) ∧
      centralOffSum R (fun i j=>Q.U N/Q.ell*Q.I E N A' I.b (w i) (w j)*‖C (w i) (w j)‖)≤δ ∧
      centralOffSum R (fun i j=>Q.U N/Q.ell*Q.I E N A I.b (w i) (w j)*min Q.ell ‖coefA I E back M w i j‖)≤δ := by
  intro C b
  obtain ⟨D,hD,hD₁,hD₂,hD₃,hD₄,hD₅⟩ := mid_five_lists D₁ D₂ D₃ D₄ D₅ K (likelihoodScale N) h₁ h₂ h₃ h₄ h₅
  have hV (x y : Phase) : 0≤coefEnvelope E N Cf CM I.b x y := (norm_nonneg _).trans (hdom x y)
  have hW' (x y : Phase) : 0≤Q.I E N A' I.b x y := (hW x y).1.trans (hW x y).2
  have hG0 (x y : Phase) : 0≤visitGram μ N (fun x y=>‖Q.G E N I.b x y‖) x y :=
    mul_nonneg (by positivity) (integral_nonneg fun z=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hbig' : ∑ i∈Dᶜ,∑ j∈(univ.erase i).filter (fun j=>tStar N<coefEnvelope E N Cf CM I.b (w i) (w j)),coefEnvelope E N Cf CM I.b (w i) (w j)^2≤K*scH N :=
    (sum_le_sum_of_subset_of_nonneg hD₁ (fun i _ _=>sum_nonneg fun j _=>sq_nonneg _)).trans hbig
  have hsmall' : ∑ i∈Dᶜ,∑ j∈univ.erase i,min (coefEnvelope E N Cf CM I.b (w i) (w j)^2) (tStar N^2)≤K*scH N :=
    (sum_le_sum_of_subset_of_nonneg hD₂ (fun i _ _=>sum_nonneg fun j _=>le_min (sq_nonneg _) (sq_nonneg _))).trans hsmallTot
  have hfull' : ∑ i∈Dᶜ,‖coefC g (coefA I E back M w) i‖^2≤K*scH N :=
    (sum_le_sum_of_subset_of_nonneg hD₃ (fun i _ _=>sq_nonneg _)).trans hfullSq
  have hrow' (i : Fin N) : ∑ j∈Dᶜ.erase i,Q.I E N A' I.b (w i) (w j)≤K*(1+Q.m N) :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i hD₄) (fun j _ _=>hW' _ _)).trans (hrow i)
  have hgram' (i : Fin N) (hi : i∈Dᶜ) : ∑ j∈Dᶜ,visitGram μ N (fun x y=>‖Q.G E N I.b x y‖) (w i) (w j)≤K*(charge N/scRho N^2*scTau N^3+scTau N^4) :=
    (sum_le_sum_of_subset_of_nonneg hD₄ (fun j _ _=>hG0 _ _)).trans (hgram i (hD₄ hi))
  have hdiag' : centralOffSum Dᶜ (fun i j=>midDiagWeight Q E N A' Cf CM I.b (w i) (w j))≤δ := by
    apply le_trans (central_cube_off_restrict _ _ hD₅ _ _) hdiag
    intro i j
    unfold midDiagWeight
    exact mul_nonneg (mul_nonneg (div_nonneg hU hell.le) (hW' _ _)) (le_min (le_min (Real.sqrt_nonneg _) (by positivity)) (hV _ _))
  refine ⟨D,hD,?_⟩
  exact mid_linear_list_geometry I E back M g w Q μ A A' Cf CM K δ hK hU hell hts he hh hm hγ hg hW hdom Dᶜ
    (fun i hi=>hdeg i (mem_compl.mp (hD₁ hi))) (fun i hi=>hcap i (mem_compl.mp (hD₁ hi))) hbig'
    (fun i hi=>hsmall i (mem_compl.mp (hD₂ hi))) hsmall' (fun i hi=>hfull i (hD₃ hi)) hfull'
    (fun i _=>hrow' i) hgram' hdiag'

end ChaosF.Proofs
