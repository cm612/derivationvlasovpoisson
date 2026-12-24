module
public import ChaosF.Section5.Proofs.LightNearEvent
public import ChaosF.Section5.Proofs.LightFastCover
public import ChaosF.Section5.Proofs.LightGridTransfer
public import ChaosF.Section5.Proofs.LightPositionTail
public import ChaosF.Section5.Proofs.LightBox

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory Classical ChaosF.S5
open scoped ENNReal

/-- A single near cover, combining the stochastic bad centres and
the deterministic fast-source path tubes. Outside it every fast
near interaction is zero and the centred slow clipped row is
logarithmically bounded. -/
theorem light_near_full_cover (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a CM : ℝ)
    (hp : 0 < pad) (hCf : 0 < Cf) (ha : 0 < a) (hcf : 0 < cf) :
    ∃ C : ℝ,0 < C ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N ≥ N₀,2 ≤ N→∀ I : Step N,I.Inner→I.InTime T→∀ back,
      ∀ M : Phase→Phase→Phase,IsRecv CM M→∃ G : Set (Config N),SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w∈G,
        let U := lightNearClipped χ E I back M
        ∃ D : Finset (Fin N),(D.card:ℝ) ≤ C*likelihoodScale N ∧
          ∃ Cs : Finset Pos,(Cs : Set Pos)⊆posGrid N ∧ (Cs.card:ℝ) ≤ C*likelihoodScale N ∧
            (∀ i∉D,‖(w i).1‖ ≤ logScale N^2 ∧ ‖(w i).2‖ ≤ logScale N^2) ∧
            ∀ i∉D,¬InBalls ((9*(1+Cf)+1)*logScale N^2*I.h) Cs (w i).1 →
              (∀ j,logScale N^2 < ‖(w j).2‖→lightNearRaw χ E I back (w i) (w j)=0) ∧
              ‖∑ j∈univ.erase i,(U (w i) (w j)-∫ y,U (w i) y ∂(RepulsiveChaos.markLaw E.f I.b))‖ ≤ 
                (12*(a+13)+1)*logScale N*tStar N := by
  obtain ⟨Nn,hNear⟩ := light_near_event χ hχ T pad Cf cf (a+2) CM hp hCf (by linarith)
  obtain ⟨Cs,hCs,Ns,hSpeed⟩ := speed_tail_proof T pad Cf cf (a+2) (by linarith)
  obtain ⟨Cx,hCx,Nx,hPos⟩ := light_position_event T pad Cf cf (a+2) hCf hcf (by linarith)
  obtain ⟨Nb,hBox⟩ := light_box_eventual Cf hCf
  obtain ⟨Ng,hGridBox⟩ := light_grid_box_eventual (9*(1+Cf)) (by positivity)
  obtain ⟨Np,hNp⟩ := visit_tau_small (pad/2) (by positivity)
  let C := Cs+Cx+4+(Cf+3)*Cs
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,max Nn (max Ns (max Nx (max Nb (max Ng Np)))),?_⟩
  intro E hE hET N hN h2 I hI ht back M hM
  obtain ⟨hh,_,_,_,hp',hhτ,_,hh1,_,_,_,_,_⟩ := future_step_scales N h2
  have hh' : 0 < I.h := hI.1.symm ▸ hh
  have hh1' : I.h ≤ 1 := hI.1.symm ▸ hh1
  have hpad' : I.h < pad := by
    have he := hhτ.trans (hNp N (by omega))
    linarith [hI.1]
  have hb : I.b∈Icc 0 T := ⟨ht.start.trans ht.order,ht.stop⟩
  obtain ⟨Gn,hGn,hGn'⟩ := hNear E hE hET N (by omega) h2 I hI ht back M hM
  obtain ⟨Gs,hGs,hGs'⟩ := hSpeed E.f (hET ▸ hE.data) N (by omega) h2 I.b hb
  obtain ⟨Gx,hGx,hGx'⟩ := hPos E.f (hET ▸ hE.data) N (by omega) h2 I.b hb
  have hG₁ := future_good_inter h2 hGn hGs
  have hp1 : 1 ≤ likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  have hGx'prob : SampleGood (a+1) 1 (productLaw E.f I.b N) Gx := by
    refine ⟨hGx.1,hGx.2.trans ?_⟩
    simp only [one_mul]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  have hGood : SampleGood a 1 (productLaw E.f I.b N) ((Gn∩Gs)∩Gx) := by
    refine ⟨hG₁.1.inter hGx.1,?_⟩
    rw [Set.compl_inter,one_mul]
    have h := add_le_add hG₁.2 hGx'prob.2
    simp only [one_mul] at h
    exact (measure_union_le _ _).trans (h.trans (confidence_two le_rfl hp1))
  refine ⟨_,hGood,?_⟩
  intro w hw U
  obtain ⟨B,hB,hBrow⟩ := hGn' w hw.1.1
  let F := univ.filter (fun j=>logScale N^2 < ‖(w j).2‖)
  let X := univ.filter (fun j=>logScale N^2 < ‖(w j).1‖)
  let D := F∪X
  have hFs : ∑ j∈F,(1+‖(w j).2‖) ≤ Cs*likelihoodScale N := hGs' w hw.1.2
  have hF : (F.card:ℝ) ≤ Cs*likelihoodScale N := by
    refine (show (F.card:ℝ) ≤ ∑ j∈F,(1+‖(w j).2‖) from by
      calc
        _ = ∑ _∈F,(1:ℝ) := by simp
        _ ≤ _ := sum_le_sum fun j _=>le_add_of_nonneg_right (norm_nonneg _)).trans hFs
  have hX : (X.card:ℝ) ≤ Cx*likelihoodScale N := hGx' w hw.2
  have hD : (D.card:ℝ) ≤ C*likelihoodScale N := by
    have hD0 : (D.card:ℝ) ≤ (F.card:ℝ)+X.card := by exact_mod_cast card_union_le F X
    unfold C
    nlinarith only [hD0,hF,hX,show 0 ≤ (4+(Cf+3)*Cs)*likelihoodScale N by positivity]
  have hslow (i : Fin N) (hi : i∉D) : ‖(w i).1‖ ≤ logScale N^2 ∧ ‖(w i).2‖ ≤ logScale N^2 := by
    constructor
    · by_contra! h
      exact hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    · by_contra! h
      exact hi (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  let rho := 9*(1+Cf)*logScale N^2*I.h
  have hgb : logScale N^2+rho ≤ (N:ℝ)^2 := by rw [show rho=9*(1+Cf)*logScale N^2*I.h from rfl,hI.1]; exact hGridBox N (by omega) h2
  obtain ⟨Cg,hCg,hCgc,hCovered⟩ := light_grid_transfer N h2 w B (logScale N^2) rho hgb
  obtain ⟨Cfset,hCfg,hCfc,hFast⟩ := light_fast_near_cover hχ hE h2 I hI (hET.symm ▸ ht) hh' hh1' hpad'
    (hI.1.symm ▸ hBox N (by omega) h2) back w
  let Q := Cg∪Cfset
  have hQgrid : (Q : Set Pos)⊆posGrid N := by
    intro y hy
    rcases mem_union.mp hy with h|h
    · exact hCg h
    · exact hCfg h
  have hQcard : (Q.card:ℝ) ≤ C*likelihoodScale N := by
    have he : (Q.card:ℝ) ≤ (Cg.card:ℝ)+Cfset.card := by exact_mod_cast card_union_le Cg Cfset
    have he' : (Cg.card:ℝ) ≤ B.card := by exact_mod_cast hCgc
    have hF' := mul_le_mul_of_nonneg_left hFs (show 0 ≤ Cf+3 by positivity)
    unfold C
    nlinarith only [he,he',hB,hCfc,hF',show 0 ≤ (Cs+Cx)*likelihoodScale N by positivity]
  refine ⟨D,hD,Q,hQgrid,hQcard,hslow,?_⟩
  intro i hi hno
  have hL2 : 1 ≤ logScale N^2 := one_le_pow₀ (mid_logScale_one_le N h2)
  let R := (9*(1+Cf)+1)*logScale N^2*I.h
  have hRg : rho+lightMesh N ≤ R := by
    unfold rho R
    have hmesh : lightMesh N ≤ I.h := hI.1.symm ▸ (light_scales N h2).2.2.2
    nlinarith only [hmesh,mul_le_mul_of_nonneg_right hL2 hh'.le]
  have hRf : 6*(1+Cf)*logScale N^2*I.h ≤ R := by unfold R; nlinarith [show 0 ≤ (1+Cf)*logScale N^2*I.h by positivity]
  have hfarB (j : Fin N) (hj : j∈B) : rho < ‖(w i).1-(w j).1‖ := by
    by_contra! h
    obtain ⟨y,hy,hclose⟩ := hCovered (w i).1 (hslow i hi).1 ⟨j,hj,h⟩
    exact hno ⟨y,mem_union_left _ hy,hclose.trans hRg⟩
  have hfarF : ¬InBalls (6*(1+Cf)*logScale N^2*I.h) Cfset (w i).1 := by
    rintro ⟨y,hy,hclose⟩
    exact hno ⟨y,mem_union_right _ hy,hclose.trans hRf⟩
  refine ⟨fun j hj=>hFast i (hslow i hi).1 (hslow i hi).2 hfarF j (mem_filter.mpr ⟨mem_univ _,hj⟩),?_⟩
  have he := hBrow i (hslow i hi).2 hfarB
  convert he using 1 <;> ring

end ChaosF.Proofs
