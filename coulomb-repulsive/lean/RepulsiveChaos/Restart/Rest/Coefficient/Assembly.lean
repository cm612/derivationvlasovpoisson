module
public import RepulsiveChaos.Restart.Rest.Coefficient.CoefficientRows

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

set_option maxHeartbeats 700000 in
/-- CC6: assemble the three reference product events. No bound on local
sources is made conditional on their belonging to the retained centre list. -/
theorem clipped_coefficient_test_assembly (δ σ T pad Cdata cdata a₀ Cstep : ℝ)
    (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < a₀) (hCstep : 0 < Cstep) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ stepLength tuning N →
    ∀ back : Bool, ∀ ell : ℝ, (N:ℝ)^(-6:ℝ) ≤ ell → ell ≤ 1 →
    ∀ J : Finset (Fin N),
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧
      ∀ Z ∈ G, ∃ S : Finset (Fin N),
        ((N-S.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
        (∀ i ∈ S, ‖coefficient δ σ back ell (B*(spacingD N)^2) f φ a b Z J i‖ ≤
          C*logScale N^K*(ell+likelihoodScale δ N*(spacingD N)^2)) ∧
        (∑ i ∈ S, ‖coefficient δ σ back ell (B*(spacingD N)^2) f φ a b Z J i‖^2) ≤
          C*logScale N^K*spacingD N := by
  obtain ⟨B,hB,Nb,hBelow⟩ := exterior_below_clip δ σ T pad Cdata cdata tuning ht hδ hδ' hσ hσ'
  obtain ⟨Ce,hCe,Ke,Ne,hExt⟩ := exterior_impulse_sums δ σ T pad Cdata cdata (a₀+1+1) tuning ht hδ hδ' hσ hσ' (by linarith)
  obtain ⟨Cg,hCg,Kg,Ng,hDeg⟩ := local_degree δ σ T pad Cdata cdata (a₀+1+1) tuning ht hδ hδ' hσ hσ' (by linarith)
  obtain ⟨Cp,hCp,Kp,Np,hPrice⟩ := encounter_prices δ σ T pad Cdata cdata (a₀+1) tuning ht hδ hδ' hσ hσ' (by linarith) B hB
  let A := Ce+Cg+Cp+2*B+1
  let K := max Ke (max Kg Kp)
  let C := 4*A^2+1
  have hA : 1≤A := by unfold A;linarith
  have hC : 0<C := by unfold C;positivity
  refine ⟨B,C,hB,hC,2*K,max Nb (max Ne (max Ng Np)),?_⟩
  intro f hf φ hφ N hN hN2 a b ha' hb' hlen back ell hell hell1 J
  let D := spacingD N
  let L := logScale N
  let p := likelihoodScale δ N
  let d := stepSide tuning N
  have hD : 0<D := spacingD_pos (by omega)
  have hL : 1≤L := StepRest.step_logScale_one_le hN2
  have hp : 1≤p := by unfold p likelihoodScale;exact Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by linarith)
  have hell0 : 0≤ell := (by positivity : 0≤(N:ℝ)^(-6:ℝ)).trans hell
  have hND : (N:ℝ)*D^4=D := by
    have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hh : (N:ℝ)*D^3=1 := by unfold D spacingD;rw [← Real.rpow_mul_natCast hn.le,show (-1/3:ℝ)*(3:ℕ)= -1 by norm_num,Real.rpow_neg_one,mul_inv_cancel₀ hn.ne']
    rw [pow_succ,← mul_assoc,hh,one_mul]
  obtain ⟨Ge,hGe,hExt'⟩ := hExt N (by omega) hN2 f hf φ hφ a b ha' hb' hlen back J
  obtain ⟨Gg,hGg,hDeg'⟩ := hDeg N (by omega) hN2 f hf φ hφ a b ha' hb' hlen
  obtain ⟨Gp,hGp,hPrice'⟩ := hPrice N (by omega) hN2 f hf φ hφ a b ha' hb' hlen back
  let G := (Ge∩Gg)∩Gp
  have hG : SampleGood δ a₀ 1 (productLaw f b N) G :=
    sampleGood_two_confidence δ a₀ hδ' hN2 _ _ _ (sampleGood_two_confidence δ (a₀+1) hδ' hN2 _ _ _ hGe hGg) hGp
  refine ⟨G,hG,?_⟩
  intro Z hZ
  obtain ⟨Se,hSe,hE,hE2⟩ := hExt' Z hZ.1.1
  obtain ⟨Sg,hSg,hGdeg⟩ := hDeg' Z hZ.1.2
  obtain ⟨Sp,hSp,hP⟩ := hPrice' Z hZ.2
  let S := (Se∩Sg)∩Sp
  have hse : S⊆Se := Finset.inter_subset_left.trans Finset.inter_subset_left
  have hsg : S⊆Sg := Finset.inter_subset_left.trans Finset.inter_subset_right
  have hsp : S⊆Sp := Finset.inter_subset_right
  have hAe : Ce≤A := by unfold A;linarith
  have hAg : Cg≤A := by unfold A;linarith
  have hAp : Cp≤A := by unfold A;linarith
  have hAB : 2*B≤A := by unfold A;linarith
  have hpowE : L^Ke≤L^K := pow_le_pow_right₀ hL (le_max_left _ _)
  have hpowG : L^Kg≤L^K := pow_le_pow_right₀ hL ((le_max_left Kg Kp).trans (le_max_right Ke _))
  have hpowP : L^Kp≤L^K := pow_le_pow_right₀ hL ((le_max_right Kg Kp).trans (le_max_right Ke _))
  have hpow : L^K≤L^(2*K) := pow_le_pow_right₀ hL (by omega)
  have hKe := mul_le_mul hAe hpowE (by positivity : 0≤L^Ke) (by positivity : 0≤A)
  have hKg := mul_le_mul hAg hpowG (by positivity : 0≤L^Kg) (by positivity : 0≤A)
  have hKp := mul_le_mul hAp hpowP (by positivity : 0≤L^Kp) (by positivity : 0≤A)
  have hA2 : A≤A^2 := by nlinarith only [hA,sq_nonneg (A-1)]
  let E := fun i : Fin N => ‖∑ j∈J.filter (fun j=>j≠i ∧ j∉localSet d φ a b Z i),impulseAtEnd δ σ N back f φ a b (Z i) (Z j)‖
  let P := fun i : Fin N=>∑ j∈localSet d φ a b Z i,(min ‖impulseAtEnd δ σ N back f φ a b (Z i) (Z j)‖ (1+2*B*D^2))^2
  let W := fun i : Fin N=>‖coefficient δ σ back ell (B*D^2) f φ a b Z J i‖
  have hP0 (i : Fin N) : 0≤P i := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hBelow' (i j : Fin N) (hj : j∈J.filter (fun j=>j≠i ∧ j∉localSet d φ a b Z i)) :
      clipImpulse ell (B*D^2) (impulseAtEnd δ σ N back f φ a b (Z i) (Z j))=
        (impulseAtEnd δ σ N back f φ a b (Z i) (Z j),0) :=
    (hBelow N (by omega) hN2 f hf φ hφ a b ha' hb' hlen back Z i j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2 ell hell0).2
  refine ⟨S,?_,?_,?_⟩
  · have hcard : ((N-S.card:ℕ):ℝ)≤((N-Se.card:ℕ):ℝ)+((N-Sg.card:ℕ):ℝ)+((N-Sp.card:ℕ):ℝ) := by
      exact_mod_cast (show N-S.card≤N-Se.card+(N-Sg.card)+(N-Sp.card) from
        (card_loss_inter (Se∩Sg) Sp).trans (Nat.add_le_add_right (card_loss_inter Se Sg) _))
    change _≤C*L^(2*K)*p
    have hs1 := mul_le_mul_of_nonneg_right hKe (by positivity : 0≤p)
    have hs2 := mul_le_mul_of_nonneg_right hKg (by positivity : 0≤p)
    have hs3 := mul_le_mul_of_nonneg_right hKp (by positivity : 0≤p)
    have hs4 := mul_le_mul_of_nonneg_right (mul_le_mul (show 3*A≤C by unfold C;nlinarith only [hA,hA2]) hpow (by positivity) hC.le) (by positivity : 0≤p)
    nlinarith only [hcard,hSe,hSg,hSp,hs1,hs2,hs3,hs4]
  · intro i hi
    have hdeg := hGdeg i (hsg hi)
    have hrow := hE i (hse hi)
    change E i≤Ce*L^Ke*p*D^2 at hrow
    have hsplit := coefficient_row_split δ σ back ell (B*D^2) d hell0 (by positivity) f φ a b Z J i (hBelow' i)
    have hloc : (∑ j∈localSet d φ a b Z i,min ‖impulseAtEnd δ σ N back f φ a b (Z i) (Z j)‖ (ell+2*(B*D^2)))≤
        Cg*L^Kg*(ell+2*(B*D^2)) := by
      refine (Finset.sum_le_sum fun j _=>min_le_right _ _).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hdeg (by positivity)
    have hrow' := mul_le_mul_of_nonneg_right hKe (show 0≤p*D^2 by positivity)
    have hcap : ell+2*(B*D^2)≤A*(ell+p*D^2) := by
      have h := mul_le_mul_of_nonneg_right hAB (sq_nonneg D)
      have h' := mul_le_mul_of_nonneg_left hp (show 0≤A*D^2 by positivity)
      nlinarith only [h,h',mul_le_mul_of_nonneg_right hA hell0]
    have hloc' := mul_le_mul hKg hcap (by positivity : 0≤ell+2*(B*D^2)) (by positivity : 0≤A*L^K)
    have hC' : A+A^2≤C := by unfold C;nlinarith only [hA2,sq_nonneg A]
    have hfin := mul_le_mul_of_nonneg_right (mul_le_mul hC' hpow (by positivity) hC.le) (show 0≤ell+p*D^2 by positivity)
    change W i≤C*L^(2*K)*(ell+p*D^2)
    change W i≤E i+_ at hsplit
    nlinarith only [hsplit,hloc,hloc',hrow,hrow',hfin,mul_nonneg (show 0≤A*L^K by positivity) hell0]
  · have hrow (i : Fin N) (hi : i∈S) : W i^2≤2*E i^2+2*(Cg*L^Kg)*P i := by
      refine (coefficient_row_square δ σ back ell (B*D^2) d hell0 hell1 (by positivity) f φ a b Z J i (hBelow' i)).trans ?_
      have h := mul_le_mul_of_nonneg_right (hGdeg i (hsg hi)) (hP0 i)
      rw [show 1+2*(B*D^2)=1+2*B*D^2 by ring]
      change 2*E i^2+2*((localSet d φ a b Z i).card:ℝ)*P i≤_
      change ((localSet d φ a b Z i).card:ℝ)*P i≤Cg*L^Kg*P i at h
      nlinarith only [h]
    have hE' : (∑ i∈S,E i^2)≤Ce*L^Ke*D := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hse (fun i _ _=>sq_nonneg _)).trans ?_
      change (∑ i∈Se,E i^2)≤Ce*L^Ke*D
      change (∑ i∈Se,E i^2)≤Ce*L^Ke*(N:ℝ)*D^4 at hE2
      rw [show Ce*L^Ke*(N:ℝ)*D^4=Ce*L^Ke*((N:ℝ)*D^4) by ring,hND] at hE2
      exact hE2
    have hP' : (∑ i∈S,P i)≤Cp*L^Kp*D :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsp (fun i _ _=>hP0 i)).trans hP
    have hsum := Finset.sum_le_sum hrow
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsum
    have hE'' := mul_le_mul_of_nonneg_left hE' (show 0≤(2:ℝ) by norm_num)
    have hP'' := mul_le_mul_of_nonneg_left hP' (show 0≤2*(Cg*L^Kg) by positivity)
    have hEcap := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKe (show 0≤(2:ℝ) by norm_num)) hD.le
    have hPcap := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hKg hKp (by positivity) (by positivity : 0≤A*L^K)) (show 0≤(2:ℝ) by norm_num)) hD.le
    have hfin := mul_le_mul_of_nonneg_right (mul_le_mul (show 2*A≤2*A^2 by linarith) hpow (by positivity) (by positivity : 0≤2*A^2)) hD.le
    have hpowe : (L^K)^2=L^(2*K) := by rw [← pow_mul,show K*2=2*K by omega]
    change (∑ i∈S,W i^2)≤C*L^(2*K)*D
    unfold C
    rw [← hpowe]
    rw [← hpowe] at hfin
    nlinarith only [hsum,hE'',hP'',hEcap,hPcap,hfin,show 0≤(L^K)^2*D by positivity]

end RepulsiveChaos.RestartRest
