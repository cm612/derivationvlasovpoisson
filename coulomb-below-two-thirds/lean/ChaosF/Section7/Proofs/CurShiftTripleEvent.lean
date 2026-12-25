module
public import ChaosF.Section7.Proofs.CurShiftWeightMoment
public import ChaosF.Section7.Proofs.CurShiftTripleDef
public import ChaosF.Section7.Proofs.CurShiftDisjointTest

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Weighted confidence test with the current-step fine visits.
All weights satisfying the adaptive incidence condition are covered
by the same measurable event. -/
theorem cur_shift_triple_event {F : Pred} {N n : ℕ} (hn : 1≤n) (L : Restart N) (P : Prof)
    (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hP : P.Ok) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hε : 0<F.E.ε N)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (hsmall : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2)≤1/4)
    (hτ : 2*scTau N≤1/2) (hsv : 2*Cf*scTau N≤scBf N/8)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N)≤scBf N/2)
    (hrspace : 16*scRf N≤scBf N) (hρ : 2*scRho N≤scRf N)
    (B r U : ℝ) (hr : 0<r) (hrρ : r≤scRho N)
    (hh : 0<L.I.h) (hB : 2*B≤scRf N) (hBv : 2*B≤L.I.h*scBf N/8)
    (D Dh : ℝ) (hD : 0≤D) (hDh : 0≤Dh) (hU : 0<U)
    (hhat : IsProbabilityMeasure (F.hatLaw N L.I.a))
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N L.I.a z))
    (hμ : F.hatLaw N L.I.a≤ENNReal.ofReal Dh • markLaw F.E.f L.I.a)
    (hdens : ∀ z ξ,ENNReal.ofReal (F.offDens N L.I.a z ξ)≤ENNReal.ofReal D)
    (hunit : ∀ z ξ,1<‖ξ‖ → ENNReal.ofReal (F.offDens N L.I.a z ξ)=0)
    (K : (Phase×Pos)→(Phase×Pos)→ℝ) (hKmeas : Measurable (Function.uncurry K)) (hK0 : ∀ x y,0≤K x y)
    (mK : ℝ) (hmK : 0≤mK) (hKmean : ∀ z,∫⁻ z',ENNReal.ofReal (K z z') ∂curJointMarkLaw F N L.I.a≤ENNReal.ofReal mK)
    (frozen : Bool) :
    let C := D*(202*(1+4*Real.pi/3)*24^3)*(r/scRf N)^2
    let R := 7*scRf N
    let mV := 16*Dh*coarseMassK Cf cf*(R^3+L.I.h*R^2*(U+Cf*L.I.h))
    let μ := curJointLaw F N L.I.a
    let T := curShiftTriple F L χ B r U Cf frozen K
    ∃ G : Set (Config N×(Fin N→Pos)),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈G,∀ w : (Fin 3→Fin N)→ℝ,(∀ t,0≤w t ∧ w t≤1)→∀ J : ℝ,0≤J→
        (∀ i,∑ t∈Finset.univ.filter (fun t : Fin 3→Fin N=>i∈Finset.univ.image t),w t*T t Z≤J) →
        ∑ t,w t*T t Z≤2*Real.exp 1*((N:ℝ)^3*C*mV*mK)+2*(n:ℝ)*3*J := by
  classical
  intro C R mV μ T'
  have hR : 0<R := by unfold R; positivity [show 0<scRf N from Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N from by have := hF.two; omega)) _]
  have hC : 0≤C := by unfold C; positivity [Real.pi_pos]
  have hmV : 0≤mV := by unfold mV; positivity [coarseMassK_nonneg Cf cf hF.env.data.C_pos.le,hF.env.data.C_pos.le]
  have hL0 : 0≤C*mV*mK := by positivity
  let S := fun a : Fin 3→Fin N=>Finset.univ.image a
  have hcard (a : Fin 3→Fin N) : (S a).card≤3 := (Finset.card_image_le).trans_eq (by simp)
  have hTm (a : Fin 3→Fin N) : Measurable (T' a) := by
    have hFine := cur_shift_fine_meas L P Bs T pad Cf cf Λ hF hL χ hχ hε B r frozen (a 0) (a 1)
    have hpair : Measurable (fun p : Config N×(Fin N→Pos)=>(p.1 (a 0),p.1 (a 1))) :=
      ((measurable_pi_apply (a 0)).comp measurable_fst).prodMk ((measurable_pi_apply (a 1)).comp measurable_fst)
    have hCoarse := (cur_coarse_visit_meas L P Bs T pad Cf cf Λ hF hL R U).preimage hpair
    let X := fun (p : Config N×(Fin N→Pos)) (i : Fin N)=>(p.1 i,p.2 i)
    have hX (i : Fin N) : Measurable (fun p : Config N×(Fin N→Pos)=>X p i) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
    unfold T' curShiftTriple
    by_cases h : Function.Injective a
    · simp only [h,true_and]
      exact Measurable.ite (hFine.inter hCoarse) (hKmeas.comp ((hX (a 0)).prodMk (hX (a 2)))) measurable_const
    · simp only [h,false_and,ite_false]; exact measurable_const
  have hT0 (a : Fin 3→Fin N) (Z : Config N×(Fin N→Pos)) : 0≤T' a Z := by unfold T' curShiftTriple; split_ifs; exact hK0 _ _; exact le_rfl
  have hjoint (M : Fin n→Fin 3→Fin N) (hdis : ∀ i j,i≠j→Disjoint (S (M i)) (S (M j))) :
      (∫⁻ Z,∏ e,ENNReal.ofReal (T' (M e) Z) ∂μ)≤∏ _e : Fin n,ENNReal.ofReal (C*mV*mK) := by
    by_cases h : ∀ e,Function.Injective (M e)
    swap
    · push_neg at h
      obtain ⟨e,he⟩ := h
      have hzero (Z : Config N×(Fin N→Pos)) : ∏ d,ENNReal.ofReal (T' (M d) Z)=0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ e)
        simp [T',curShiftTriple,he]
      simp_rw [hzero,lintegral_zero]
      exact bot_le
    have hM : Function.Injective (Function.uncurry M) := by
      rintro ⟨e,i⟩ ⟨d,j⟩ he
      by_cases hed : e=d
      · subst d
        simp only [Function.uncurry_apply_pair] at he
        rw [h e he]
      · exact False.elim ((Finset.disjoint_left.mp (hdis e d hed)) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          ((show M e i=M d j from he).symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    let K' := fun (x y : Phase×Pos)=>ENNReal.ofReal (K x y)
    have hKm : Measurable (Function.uncurry K') := ENNReal.measurable_ofReal.comp hKmeas
    have H := cur_shift_weight_moment L P Bs T pad Cf cf Λ hF hL hP χ hχ hε hexp hsmall hτ hsv hs hrspace hρ
      B r U hr hrρ hh hB hBv D Dh hD hDh hU hhat hprob hμ hdens hunit K' hKm (ENNReal.ofReal mK) hKmean M hM frozen
    have heq (Z : Config N×(Fin N→Pos)) (e : Fin n) : ENNReal.ofReal (T' (M e) Z)=
      (if curShiftFine F L χ B r frozen Z (M e 0) (M e 1) then 1 else 0)*
      curShiftLocalW F L U Cf K' Z (M e 0) (M e 1) (M e 2) := by
      unfold T' curShiftTriple curShiftLocalW
      simp only [h e,true_and]
      by_cases hf : curShiftFine F L χ B r frozen Z (M e 0) (M e 1) <;>
        by_cases hc : curCoarseVisit F L (7*scRf N) U Cf (Z.1 (M e 0)) (Z.1 (M e 1)) <;>
        simp [hf,hc,K']
    simp_rw [heq]
    refine H.trans_eq ?_
    change (ENNReal.ofReal C*ENNReal.ofReal mV*ENNReal.ofReal mK)^n=_
    rw [←ENNReal.ofReal_mul hC,←ENNReal.ofReal_mul (mul_nonneg hC hmV),Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  obtain ⟨G,hGm,hGp,hG⟩ := cur_shift_disjoint_test μ (N:=N) (d:=3) (n:=n) (by norm_num) hn S hcard T' hTm hT0
    (fun _=>C*mV*mK) (fun _=>hL0) hjoint
  refine ⟨G,hGm,hGp,?_⟩
  intro Z hZ w hw J hJ hrow
  have H := hG Z hZ w hw J hJ hrow
  refine H.trans_eq ?_
  congr 1
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]; simp only [Fintype.card_fin]
  ring

end ChaosF.Proofs
