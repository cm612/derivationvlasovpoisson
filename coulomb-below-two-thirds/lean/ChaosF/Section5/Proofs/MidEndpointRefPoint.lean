module
public import ChaosF.Section5.Proofs.MidEndpointRefDefs
public import ChaosF.Section5.Proofs.CentralPairPrice

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory

set_option maxHeartbeats 450000 in
theorem mid_ref_nc_point {N : ℕ} (I : Step N) (E : Env) (back : Bool) (χ : ℝ→ℝ) (Q : Piece)
    (w : Config N) (A K C' d : ℝ) (m' : ℕ) (hK : 0≤K) (hp : 0≤likelihoodScale N)
    (hU : 0≤Q.U N) (hell : 0<Q.ell) (hm : 0≤Q.m N) (hW : ∀ x y,0≤Q.I E N A I.b x y)
    (hnc : ¬Q.Central N)
    (Dv Dl Dp : Finset (Fin N))
    (hDv : (Dv.card:ℝ)≤K*likelihoodScale N) (hDl : (Dl.card:ℝ)≤K*likelihoodScale N) (hDp : (Dp.card:ℝ)≤K*likelihoodScale N)
    (hrow : ∀ i,∑ j∈Dvᶜ.erase i,Q.I E N A I.b (w i) (w j)≤K*(1+Q.m N))
    (hlin : ∀ S⊆Dlᶜ,(Sᶜ.card:ℝ)≤C'*logScale N^m'*pPlus (scH N) N→
      |∑ i∈S,∑ j∈S.erase i,Q.G E N I.b (w i) (w j) (coefC (clipN Q.ell (tStar N)) (coefA I E back (midRecv I E back) w) i).1|≤(N:ℝ)^(-d)*(likelihoodScale N*scH N))
    (hpos : centralOffSum Dpᶜ (fun i j=>Q.U N*Q.I E N A I.b (w i) (w j)*F0 (‖coefC (clipN Q.ell (tStar N)) (coefA I E back (midRecv I E back) w) i‖/Q.ell))≤(N:ℝ)^(-d)*(likelihoodScale N*scH N)) :
    MidRefCert χ Q I E back w A (5*K) C' m' d := by
  unfold MidRefCert
  obtain ⟨D,hD,hv,hl,hp',_,_⟩ := mid_five_lists Dv Dl Dp ∅ ∅ K (likelihoodScale N) hDv hDl hDp
    (by simp; positivity) (by simp; positivity)
  refine ⟨D,∅,hD,?_,?_⟩
  · intro i hi
    have h := (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i hv) (fun j _ _=>hW _ _)).trans (hrow i)
    exact h.trans (by nlinarith only [mul_nonneg hK (show 0≤1+Q.m N by positivity)])
  · intro S hS hB
    refine ⟨fun h=>(hnc h).elim,fun _=>⟨hlin S (hS.trans hl) hB,?_⟩⟩
    exact (central_cube_off_restrict S Dpᶜ (hS.trans hp') _
      (fun i j=>mul_nonneg (mul_nonneg hU (hW _ _)) (mul_nonneg (div_nonneg (norm_nonneg _) hell.le) (le_min (div_nonneg (norm_nonneg _) hell.le) zero_le_one)))).trans hpos

set_option maxHeartbeats 500000 in
theorem mid_ref_central_point {N : ℕ} (I : Step N) (E : Env) (back : Bool) (χ : ℝ→ℝ) (Q : Piece)
    (w : Config N) (A K C' d : ℝ) (m' : ℕ) (hK : 0≤K)
    (hU : 0≤Q.U N) (hell : 0<Q.ell) (hm : 0≤Q.m N) (hκ : 0≤Q.kap N) (hW : ∀ x y,0≤Q.I E N A I.b x y)
    (hc : Q.Central N)
    (Dv Dl De Dq Df 𝒜 : Finset (Fin N))
    (hDv : (Dv.card:ℝ)≤K*likelihoodScale N) (hDl : (Dl.card:ℝ)≤K*likelihoodScale N)
    (hDe : (De.card:ℝ)≤K*likelihoodScale N) (hDq : (Dq.card:ℝ)≤K*likelihoodScale N) (hDf : (Df.card:ℝ)≤K*likelihoodScale N)
    (hrow : ∀ i,∑ j∈Dvᶜ.erase i,Q.I E N A I.b (w i) (w j)≤K*(1+Q.m N))
    (hlin : ∀ S⊆Dlᶜ,(Sᶜ.card:ℝ)≤C'*logScale N^m'*pPlus (scH N) N→
      |∑ i∈S,∑ j∈S.erase i,Q.G E N I.b (w i) (w j) (coefC (clipPhi χ Q.ell) (coefA I E back (midRecv I E back) w) i).1|≤(N:ℝ)^(-d)*(likelihoodScale N*scH N))
    (htheta : ∀ S⊆Dfᶜ,(Sᶜ.card:ℝ)≤C'*logScale N^m'*pPlus (scH N) N→
      |∑ i∈S,∑ j∈S.erase i,Q.P E N I.b (w i) (w j)*coefC (theta χ Q.ell) (coefA I E back (midRecv I E back) w) i|≤(N:ℝ)^(-d)*(likelihoodScale N*scH N))
    (hdef : ∀ S⊆Dfᶜ,(Sᶜ.card:ℝ)≤C'*logScale N^m'*pPlus (scH N) N→
      |∑ i∈S,∑ j∈S.erase i,∑ k∈edges (coefA I E back (midRecv I E back) w) (Q.tc N) i,trap χ Q.ell (Q.F E N I.b (w i) (w j)) (coefA I E back (midRecv I E back) w i k) 0|≤(N:ℝ)^(-d)*(likelihoodScale N*scH N))
    (hdeg : ∀ i∈Deᶜ,((edges (coefA I E back (midRecv I E back) w) (Q.tc N) i).card:ℝ)≤K)
    (hrare : let aa := coefA I E back (midRecv I E back) w
      centralOffSum Deᶜ (fun i j=>Q.U N*Q.I E N A I.b (w i) (w j)*(rowD aa Q.ell (Q.tc N) i*(Q.kap N+rowZ aa Q.ell (Q.tc N) j)+rowB aa Q.ell (Q.tc N) i))≤(N:ℝ)^(-d)*(likelihoodScale N*scH N))
    (hcubes : let aa := coefA I E back (midRecv I E back) w
      centralOffSum (Dqᶜ\𝒜) (fun i j=>Q.U N*Q.I E N A I.b (w i) (w j)*(F1 (rowU aa Q.ell (Q.tc N) i)+rowD aa Q.ell (Q.tc N) i*(min 1 (rowU aa Q.ell (Q.tc N) i)+min 1 (rowU aa Q.ell (Q.tc N) j))))≤(N:ℝ)^(-d)*(likelihoodScale N*scH N))
    (hexc : let aa := coefA I E back (midRecv I E back) w
      centralOffSum Dqᶜ (fun i j=>if i∈𝒜 ∨ j∈𝒜 then Q.U N*Q.I E N A I.b (w i) (w j)*(1+rowZ aa Q.ell (Q.tc N) i+rowZ aa Q.ell (Q.tc N) j+(‖coefC (clipPhi χ Q.ell) aa i‖+‖coefC (clipPhi χ Q.ell) aa j‖)/Q.ell) else 0)≤(N:ℝ)^(-d)*(likelihoodScale N*scH N)) :
    MidRefCert χ Q I E back w A (5*K) C' m' d := by
  unfold MidRefCert
  obtain ⟨D,hD,hv,hl,he,hq,hf⟩ := mid_five_lists Dv Dl De Dq Df K (likelihoodScale N) hDv hDl hDe hDq hDf
  let aa := coefA I E back (midRecv I E back) w
  have hnn (i : Fin N) := central_row_nonneg aa hell (tc:=Q.tc N) i
  have hW' (i j : Fin N) : 0≤Q.U N*Q.I E N A I.b (w i) (w j) := mul_nonneg hU (hW _ _)
  refine ⟨D,𝒜,hD,?_,?_⟩
  · intro i hi
    have h := (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i hv) (fun j _ _=>hW _ _)).trans (hrow i)
    exact h.trans (by nlinarith only [mul_nonneg hK (show 0≤1+Q.m N by positivity)])
  · intro S hS hB
    refine ⟨fun _=>⟨fun i hi=>(hdeg i (he (hS hi))).trans (by linarith),hlin S (hS.trans hl) hB,
      htheta S (hS.trans hf) hB,hdef S (hS.trans hf) hB,?_,?_,?_⟩,fun h=>(h hc).elim⟩
    · exact (central_cube_off_restrict S Deᶜ (hS.trans he) _ (fun i j=>mul_nonneg (hW' i j)
        (add_nonneg (mul_nonneg (hnn i).1 (add_nonneg hκ (hnn j).2.1)) (hnn i).2.2.1))).trans hrare
    · have hs : S\𝒜⊆Dqᶜ\𝒜 := sdiff_subset_sdiff (hS.trans hq) subset_rfl
      exact (central_cube_off_restrict (S\𝒜) (Dqᶜ\𝒜) hs _ (fun i j=>mul_nonneg (hW' i j)
        (add_nonneg (le_min (hnn i).2.2.2 (pow_nonneg (hnn i).2.2.2 _)) (mul_nonneg (hnn i).1
        (add_nonneg (le_min zero_le_one (hnn i).2.2.2) (le_min zero_le_one (hnn j).2.2.2)))))).trans hcubes
    · refine (central_cube_off_restrict S Dqᶜ (hS.trans hq) _ ?_).trans hexc
      intro i j
      split
      · positivity [(hnn i).2.1,(hnn j).2.1,hW' i j]
      · exact le_rfl

end ChaosF.Proofs
