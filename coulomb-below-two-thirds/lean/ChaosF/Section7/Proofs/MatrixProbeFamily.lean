module
public import ChaosF.Section7.Proofs.MatrixProbeWeighted
public import ChaosF.Section7.Proofs.ArrProbeDisjoint

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The auxiliary weight is frozen in the fine endpoint. Integrating
its shifted product uses the same independent mark law as the original
positive-array tests. -/
theorem matrix_probe_local_product {α : Type*} [MeasurableSpace α] {N d k : ℕ}
    (μ : Measure α) [IsProbabilityMeasure μ]
    (U : (Fin d→α)→ℝ≥0∞) (hU : Measurable U)
    (M : Fin k→Fin d→Fin N) (hM : Function.Injective (Function.uncurry M)) :
    (∫⁻ Z,∏ e,U (fun r=>Z (M e r)) ∂(Measure.pi fun _ : Fin N=>μ))=
      (∫⁻ w,U w ∂(Measure.pi fun _ : Fin d=>μ))^k := by
  let S := fun e : Fin k=>Finset.univ.image (M e)
  let g := fun e (Z : Fin N→α)=>U (fun r=>Z (M e r))
  have hg (e : Fin k) : Measurable (g e) :=
    hU.comp (measurable_pi_iff.mpr (fun r=>measurable_pi_apply (M e r)))
  have hdis (e e' : Fin k) (hne : e≠e') : Disjoint (S e) (S e') := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hi
    obtain ⟨r',_,hr'⟩ := Finset.mem_image.mp hi'
    exact hne (congrArg Prod.fst (hM (show Function.uncurry M (e,r)=Function.uncurry M (e',r') from hr.trans hr'.symm)))
  have hdep (e : Fin k) (Z Z' : Fin N→α) (hZ : ∀ i∈S e,Z i=Z' i) : g e Z=g e Z' := by
    unfold g
    congr 1
    exact funext fun r=>hZ _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  rw [show (fun Z : Fin N→α=>∏ e,U (fun r=>Z (M e r)))=fun Z=>∏ e,g e Z from rfl]
  rw [CoulombCutoff.lintegral_prod_indep μ Finset.univ S (fun e _ e' _=>hdis e e') g hg hdep]
  have he (e : Fin k) : (∫⁻ Z,g e Z ∂(Measure.pi fun _ : Fin N=>μ))=
      ∫⁻ w,U w ∂(Measure.pi fun _ : Fin d=>μ) := by
    exact (arr_tuple_preserving μ (M e) (fun r r' hr=>congrArg Prod.snd (hM (show Function.uncurry M (e,r)=Function.uncurry M (e,r') from hr)))).lintegral_comp hU
  simp_rw [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

set_option maxHeartbeats 800000 in
/-- Weighted joint moment for disjoint fine tuples. The exact predictor
is retained, and the arbitrary local weight Q can use every slot except
the fine endpoint 1. The tuple's coarse envelope and Q are integrated
under the independent original marks, not a conditional law. -/
theorem matrix_probe_weighted_family_pos (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ : ℝ) (hκ : 0<κ) (n : ℕ) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool),
      N₀≤N→F.Setup (L.I.from' back) P Bs T pad Cf cf N→L.I.a≤L.I.b→L.T'≤F.θ→
      ∀ Q : (Fin (n+2)→Phase)→ℝ≥0∞,Measurable Q→
      (∀ w (x : Pos),Q (Function.update w 1 (x,(w 1).2))=Q w)→
      ∀ z∈Icc (F.E.ε N) (scRho N),∀ k : ℕ,∀ M : Fin k→Fin (n+2)→Fin N,
      Function.Injective (Function.uncurry M)→
      let s := L.I.from' back
      let A := arr_probe_coarse N F s L.I.b L.T' (fun _ : Fin (n+2)→Phase=>True)
      let U := A.indicator Q
      (∫⁻ Z,∏ e,if Z∈arr_probe_fine F s L.I.b L.T' κ z (M e 1) (M e 0)
        then Q (fun r=>Z (M e r)) else 0 ∂productLaw F.E.f s N)≤
      (ENNReal.ofReal (C*(z/scRf N)^2)*
        (∫⁻ w,U w ∂(Measure.pi fun _ : Fin (n+2)=>RepulsiveChaos.markLaw F.E.f s)))^k := by
  obtain ⟨ρ,hρ,hunit,C,hC,hvol⟩ := arr_probe_uniform
  letI := hρ
  obtain ⟨K,hK,hdens⟩ := arr_probe_density P Bs T pad Cf cf
  obtain ⟨N₁,h₁⟩ := arr_probe_scales Cf κ hκ Bs
  obtain ⟨N₂,h₂⟩ := arr_probe_window P Bs T pad Cf cf
  let D := 202*(4*(4+κ))^3
  have hD : 0<D := by unfold D; positivity
  refine ⟨K*C*D,by positivity,N₁+N₂+2,?_⟩
  intro F N L back hN h hab hT Q hQ hQ' z hz k M hM s A U
  let b := L.I.b
  let t := L.T'
  have hb : s≤b := by cases back <;> simp [s,b,Step.from',hab]
  obtain ⟨hexp,hsmall,hκρ,hd,hs,hr⟩ := h₁ N (by omega) (by omega)
  obtain ⟨hpad,hρR,hε⟩ := h₂ F N s (by omega) h
  obtain ⟨hg,hcomp,hμ,hprob⟩ := hdens F N s h
  let μ := productLaw F.E.f s N
  let μ₀ := RepulsiveChaos.markLaw F.E.f s
  letI : IsProbabilityMeasure μ₀ := hprob
  letI : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N=>μ₀)
    infer_instance
  let g := fun z=>ENNReal.ofReal (F.E.f s z)
  let j : Fin k↪Fin N := ⟨fun e=>M e 1,fun e f he=>congrArg Prod.fst (hM (show Function.uncurry M (e,1)=Function.uncurry M (f,1) from he))⟩
  let S := Finset.univ.image j
  obtain ⟨ν,hν,hνs,hpush⟩ := arr_probe_law j ρ hunit
  letI := hν
  let V := fun e=>arr_probe_fine F s b t κ z (M e 1) (M e 0)
  let E := ⋂ e,V e
  have hV (e : Fin k) : MeasurableSet (V e) :=
    arr_probe_fine_meas s P Bs T pad Cf cf h b t (κ*z) hb hT (M e 1) (M e 0)
  have hE : MeasurableSet E := MeasurableSet.iInter hV
  have hA : MeasurableSet A := arr_probe_coarse_meas s P Bs T pad Cf cf h hpad b t _ (by simp)
  have hU : Measurable U := hQ.indicator hA
  let W := fun Z : Config N=>∏ e,if Z∈V e then Q (fun r=>Z (M e r)) else 0
  let H := fun Z : Config N=>∏ e,U (fun r=>Z (M e r))
  have hW : Measurable W := Finset.measurable_prod _ fun e _=>Measurable.ite (hV e)
    (hQ.comp (measurable_pi_iff.mpr fun r=>measurable_pi_apply (M e r))) measurable_const
  have hH : Measurable H := Finset.measurable_prod _ fun e _=>hU.comp
    (measurable_pi_iff.mpr fun r=>measurable_pi_apply (M e r))
  have hneg (ξ : Fin N→Pos) : arrShift S (-scRf N) ξ = -arrShift S (scRf N) ξ := by
    funext i
    by_cases hi : i∈S <;> simp [arrShift,hi]
  have hdom (Z : Config N) : ∀ᵐ ξ ∂ν,W (Z+arrShift S (-scRf N) ξ)≤
      if Z+arrShift S (-scRf N) ξ∈E then H Z else 0 := by
    filter_upwards [hνs] with ξ hξ
    let Y := Z+arrShift S (-scRf N) ξ
    have he : Y+arrShift S (scRf N) ξ=Z := by unfold Y; rw [hneg,neg_add_cancel_right]
    change W Y ≤ if Y∈E then H Z else 0
    by_cases hY : Y∈E
    · rw [ite_eq_left hY]
      have hf (e : Fin k) : Y∈V e := mem_iInter.mp hY e
      have hc (e : Fin k) : (fun r=>Z (M e r))∈A := by
        rw [←he]
        apply arr_probe_shift_fine s P Bs T pad Cf cf h hexp hs hr hb hT hz.2 hκ hκρ Y S ξ hξ
          (M e) (arr_probe_reverse F s b t κ z (M e 1) (M e 0) (hf e))
        trivial
      have hw (e : Fin k) : Q (fun r=>Y (M e r))=Q (fun r=>Z (M e r)) := by
        change Q (fun r=>(Z+arrShift S (-scRf N) ξ) (M e r))=Q (fun r=>Z (M e r))
        rw [arr_probe_tuple M hM j (fun _=>rfl)]
        exact hQ' _ _
      unfold W H U
      simp only [hf,ite_true,indicator_of_mem (hc _),hw]
      exact le_rfl
    · rw [ite_eq_right hY]
      have hbad : ∃ e, Y∉V e := by
        by_contra! hh
        exact hY (mem_iInter.mpr hh)
      obtain ⟨e,he'⟩ := hbad
      have hzero : W Y=0 := Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he')
      rw [hzero]
  let D' := D*(z/scRf N)^2
  have hfixed (Z : Config N) (hZ : H Z≠0) : ν {ξ | Z+arrShift S (-scRf N) ξ∈E}≤ENNReal.ofReal (C^k)*ENNReal.ofReal (D'^k) := by
    have hco (e : Fin k) : (fun r=>Z (M e r))∈A := by
      by_contra! hc
      apply hZ
      exact Finset.prod_eq_zero (Finset.mem_univ e) (indicator_of_notMem hc Q)
    let B := {X : Config N | Z+X∈E}
    have hB : MeasurableSet B := hE.preimage (measurable_const.add measurable_id)
    change ν {ξ | arrShift S (-scRf N) ξ∈B}≤_
    rw [hpush _ B hB]
    refine (hvol k _).trans (mul_le_mul_right ?_ _)
    change volume {x : Fin k→Pos | (∀ e,‖x e‖≤1) ∧
      Z+arrShift S (-scRf N) (Function.extend j x 0)∈E}≤_
    simp_rw [hneg,←sub_eq_add_neg]
    have heq : {x : Fin k→Pos | (∀ e,‖x e‖≤1) ∧
      Z-arrShift S (scRf N) (Function.extend j x 0)∈E} =
      {x : Fin k→Pos | (∀ e,‖x e‖≤1) ∧ ∀ e,
        Z-arrShift S (scRf N) (Function.extend j x 0)∈V e} := by
      ext x
      simp [E]
    rw [heq]
    apply arr_probe_fine_grid s Z _ (arr_probe_matching M hM) j (fun _=>rfl)
      P Bs T pad Cf cf h hexp hsmall hb hT (hε.trans_le hz.1) hz.2 (hz.2.trans hρR) hκ hκρ hd hs hr
    intro e
    change scBf N/4≤‖(F.rel s Z (M e 1) (M e 0) F.α).2‖
    rw [Pred.rel,Prod.snd_sub,norm_sub_rev]
    exact (hco e).2.1
  have hcomp' (z : Phase) (x : Pos) (hx : ‖x‖≤1) : g (z+((-scRf N) • x,0))≤ENNReal.ofReal K*g z := by
    simpa only [smul_neg,neg_smul] using hcomp z (-x) (by simpa using hx)
  have H' := matrix_probe_weighted_envelope S (-scRf N) g hg (ENNReal.ofReal K) hcomp' μ hμ ν hνs E hE W H hW hH _ hdom hfixed
  have hcard : S.card=k := by simp [S,Finset.card_image_of_injective _ j.injective]
  have hmean : (∫⁻ Z,H Z ∂μ)=(∫⁻ w,U w ∂(Measure.pi fun _ : Fin (n+2)=>μ₀))^k :=
    matrix_probe_local_product μ₀ U hU M hM
  rw [hcard,hmean] at H'
  refine H'.trans_eq ?_
  have he : ENNReal.ofReal (K*C*D*(z/scRf N)^2)=ENNReal.ofReal K*ENNReal.ofReal C*ENNReal.ofReal D' := by
    unfold D'
    rw [mul_assoc (K*C),ENNReal.ofReal_mul (mul_nonneg hK.le hC.le),ENNReal.ofReal_mul hK.le]
  simp only [he,mul_pow,ENNReal.ofReal_pow hC.le,ENNReal.ofReal_pow (show 0≤D' by unfold D'; positivity)]
  ac_rfl

/-- The fully frozen-slot version, retained for callers. -/
theorem matrix_probe_weighted_family (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ : ℝ) (hκ : 0<κ) (n : ℕ) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool),
      N₀≤N→F.Setup (L.I.from' back) P Bs T pad Cf cf N→L.I.a≤L.I.b→L.T'≤F.θ→
      ∀ Q : (Fin (n+2)→Phase)→ℝ≥0∞,Measurable Q→
      (∀ w (x : Phase),Q (Function.update w 1 x)=Q w)→
      ∀ z∈Icc (F.E.ε N) (scRho N),∀ k : ℕ,∀ M : Fin k→Fin (n+2)→Fin N,
      Function.Injective (Function.uncurry M)→
      let s := L.I.from' back
      let A := arr_probe_coarse N F s L.I.b L.T' (fun _ : Fin (n+2)→Phase=>True)
      let U := A.indicator Q
      (∫⁻ Z,∏ e,if Z∈arr_probe_fine F s L.I.b L.T' κ z (M e 1) (M e 0)
        then Q (fun r=>Z (M e r)) else 0 ∂productLaw F.E.f s N)≤
      (ENNReal.ofReal (C*(z/scRf N)^2)*
        (∫⁻ w,U w ∂(Measure.pi fun _ : Fin (n+2)=>RepulsiveChaos.markLaw F.E.f s)))^k := by
  obtain ⟨C,hC,N₀,h⟩ := matrix_probe_weighted_family_pos P Bs T pad Cf cf κ hκ n
  exact ⟨C,hC,N₀,fun F N L back hN hF hab ht Q hQ hQ' =>
    h F N L back hN hF hab ht Q hQ (fun w x=>hQ' w (x,(w 1).2))⟩

end ChaosF.Proofs
