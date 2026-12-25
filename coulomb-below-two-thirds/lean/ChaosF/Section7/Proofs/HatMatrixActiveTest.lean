module
public import ChaosF.Section7.Proofs.HatMatrixWeightedFamily
public import ChaosF.Section7.Proofs.CurShiftDisjointTest

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

def hatMatrixActiveTupleEvent {N d : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ) (r : ℝ)
    (g : (Fin (d+2)→Fin N)→(Config N×(Fin N→Pos))→Prop) (a : Fin (d+2)→Fin N)
    (p : Config N×(Fin N→Pos)) : Prop :=
  Function.Injective a ∧ g a p ∧ (∀ i,‖p.2 i‖≤1) ∧ hatMatrixFine F L χ p.1 p.2 r (a 1) (a 0)

noncomputable def hatMatrixActiveProbeTuple {N d : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ) (r : ℝ)
    (g : (Fin (d+2)→Fin N)→(Config N×(Fin N→Pos))→Prop) (Q : (Fin (d+2)→Phase×Pos)→ℝ)
    (a : Fin (d+2)→Fin N) (p : Config N×(Fin N→Pos)) : ℝ :=
  if hatMatrixActiveTupleEvent F L χ r g a p then Q (fun t=>(p.1 (a t),p.2 (a t))) else 0

theorem hat_matrix_active_tuple_event_meas {N d : ℕ} {F : Pred} (L : Restart N) (χ : ℝ→ℝ) (r : ℝ)
    (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hχ : RadialCutoff χ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (g : (Fin (d+2)→Fin N)→(Config N×(Fin N→Pos))→Prop) (hg : ∀ a,MeasurableSet {p|g a p})
    (a : Fin (d+2)→Fin N) :
    MeasurableSet {p : Config N×(Fin N→Pos)|hatMatrixActiveTupleEvent F L χ r g a p} := by
  have hunit : MeasurableSet {p : Config N×(Fin N→Pos)|∀ i,‖p.2 i‖≤1} := by
    rw [show {p : Config N×(Fin N→Pos)|∀ i,‖p.2 i‖≤1}=⋂ i : Fin N,{p : Config N×(Fin N→Pos)|‖p.2 i‖≤1} by ext; simp]
    exact MeasurableSet.iInter fun i=>measurableSet_le ((measurable_pi_apply i).comp measurable_snd).norm measurable_const
  by_cases h : Function.Injective a
  · change MeasurableSet {p : Config N×(Fin N→Pos)|Function.Injective a ∧ g a p ∧ (∀ i,‖p.2 i‖≤1) ∧
        hatMatrixFine F L χ p.1 p.2 r (a 1) (a 0)}
    simp only [h,true_and]
    exact (hg a) |>.inter (hunit.inter (hat_matrix_fine_meas L χ P hP Bs T pad Cf cf hχ hF hL r (a 1) (a 0)))
  · have he : {p : Config N×(Fin N→Pos)|hatMatrixActiveTupleEvent F L χ r g a p}=∅ := by ext p; simp [hatMatrixActiveTupleEvent,h]
    rw [he]
    exact MeasurableSet.empty

set_option maxHeartbeats 800000 in
/-- Adaptive translated weighted confidence test. The local envelope
is a function of independent augmented marks and is frozen in only
the selected fine-endpoint offset. The nonlocal gate and translated
trajectory remain in the joint event. -/
theorem hat_matrix_active_weighted_test {N d : ℕ} {F : Pred} (L : Restart N) (χ : ℝ→ℝ) (r : ℝ)
    (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hχ : RadialCutoff χ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (hhat : IsProbabilityMeasure (F.hatLaw N L.I.a)) (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N L.I.a z))
    (g : (Fin (d+2)→Fin N)→(Config N×(Fin N→Pos))→Prop) (hg : ∀ a,MeasurableSet {p|g a p})
    (Q : (Fin (d+2)→Phase×Pos)→ℝ) (hQm : Measurable Q) (hQ₀ : ∀ w,0≤Q w)
    (Q' : (Fin (d+2)→Phase×Pos)→ℝ≥0∞) (hQ'm : Measurable Q')
    (hQ'f : ∀ w (ξ : Pos),Q' (Function.update w 1 ((w 1).1,ξ))=Q' w)
    (hdom : ∀ a p,hatMatrixActiveTupleEvent F L χ r g a p→
      ENNReal.ofReal (Q (fun t=>(p.1 (a t),p.2 (a t))))≤Q' (fun t=>(p.1 (a t),p.2 (a t))))
    (n : ℕ) (hn : 1≤n) (B m : ℝ) (hB : 0≤B) (hm : 0≤m)
    (hmean : (∫⁻ w,Q' w ∂(Measure.pi fun _ : Fin (d+2)=>curJointMarkLaw F N L.I.a))≤ENNReal.ofReal m)
    (hcond : ∀ M : Fin n→Fin (d+2)→Fin N,Function.Injective (Function.uncurry M)→
      ∀ (Zh : Config N) (u : {i : Fin N // ¬∃ e,i=M e 1}→Pos),
      let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) (fun i=>∃ e,i=M e 1)
      (Measure.pi fun i : {i : Fin N // ∃ e,i=M e 1}=>F.offLaw N L.I.a (Zh i))
        {v | ∀ b,hatMatrixActiveTupleEvent F L χ r g (M b) (Zh,e.symm (v,u))}≤ENNReal.ofReal (B^n)) :
    let U := hatMatrixActiveProbeTuple F L χ r g Q
    let μ := curJointLaw F N L.I.a
    ∃ G : Set (Config N×(Fin N→Pos)),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈G,∀ w : (Fin (d+2)→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
      (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w a*U a Z≤J)→
      ∑ a,w a*U a Z≤2*Real.exp 1*((N:ℝ)^(d+2)*(B*m))+2*(n:ℝ)*(d+2)*J := by
  classical
  intro U μ
  let support := fun a : Fin (d+2)→Fin N=>Finset.univ.image a
  have hc (a : Fin (d+2)→Fin N) : (support a).card≤d+2 := Finset.card_image_le.trans_eq (by simp)
  have hUm (a : Fin (d+2)→Fin N) : Measurable (U a) := by
    unfold U hatMatrixActiveProbeTuple
    exact Measurable.ite (hat_matrix_active_tuple_event_meas L χ r P hP Bs T pad Cf cf hχ hF hL g hg a)
      (hQm.comp (measurable_pi_iff.mpr fun t=>((measurable_pi_apply _).comp measurable_fst).prodMk
        ((measurable_pi_apply _).comp measurable_snd))) measurable_const
  have hU₀ (a : Fin (d+2)→Fin N) (p : Config N×(Fin N→Pos)) : 0≤U a p := by
    unfold U hatMatrixActiveProbeTuple
    split_ifs <;> first | exact hQ₀ _ | exact le_rfl
  have hjoint (M : Fin n→Fin (d+2)→Fin N)
      (hdis : ∀ e f,e≠f→Disjoint (support (M e)) (support (M f))) :
      (∫⁻ p,∏ e,ENNReal.ofReal (U (M e) p) ∂μ)≤∏ _e : Fin n,ENNReal.ofReal (B*m) := by
    by_cases hi : ∀ e,Function.Injective (M e)
    swap
    · push Not at hi
      obtain ⟨e,he⟩ := hi
      have hzero (p : Config N×(Fin N→Pos)) : ∏ f,ENNReal.ofReal (U (M f) p)=0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ e)
        simp [U,hatMatrixActiveProbeTuple,hatMatrixActiveTupleEvent,he]
      simp_rw [hzero,lintegral_zero]
      exact bot_le
    have hM : Function.Injective (Function.uncurry M) := by
      rintro ⟨e,r⟩ ⟨f,r'⟩ he
      by_cases h : e=f
      · subst f
        exact Prod.ext rfl (hi e he)
      · exact False.elim ((Finset.disjoint_left.mp (hdis e f h)) (Finset.mem_image_of_mem _ (Finset.mem_univ r))
          ((show M e r=M f r' from he).symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r')))
    let E := {p : Config N×(Fin N→Pos)|∀ e,hatMatrixActiveTupleEvent F L χ r g (M e) p}
    have hEm : MeasurableSet E := by
      have he : E=⋂ e,{p |hatMatrixActiveTupleEvent F L χ r g (M e) p} := by ext p; simp [E]
      rw [he]
      exact MeasurableSet.iInter fun e=>hat_matrix_active_tuple_event_meas L χ r P hP Bs T pad Cf cf hχ hF hL g hg (M e)
    have hpoint (p : Config N×(Fin N→Pos)) : ∏ e,ENNReal.ofReal (U (M e) p)≤
        E.indicator (fun p=>∏ e,Q' (fun t=>(p.1 (M e t),p.2 (M e t)))) p := by
      by_cases hp : p∈E
      · rw [indicator_of_mem hp]
        apply Finset.prod_le_prod'
        intro e _
        have h : hatMatrixActiveTupleEvent F L χ r g (M e) p := hp e
        unfold U hatMatrixActiveProbeTuple
        rw [ite_eq_left h]
        exact hdom _ _ h
      · rw [indicator_of_notMem hp]
        have hbad : ∃ e,¬hatMatrixActiveTupleEvent F L χ r g (M e) p := by
          by_contra! h
          exact hp h
        obtain ⟨e,he⟩ := hbad
        refine le_of_eq (Finset.prod_eq_zero (Finset.mem_univ e) ?_)
        unfold U hatMatrixActiveProbeTuple
        rw [ite_eq_right he,ENNReal.ofReal_zero]
    have H := hat_matrix_weighted_family_bound L.I.a P hP Bs T pad Cf cf hF hhat hprob M hM Q' hQ'm hQ'f E hEm
      (ENNReal.ofReal (B^n)) (hcond M hM)
    refine (lintegral_mono hpoint).trans (H.trans ?_)
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    calc
      _≤ENNReal.ofReal (B^n)*(ENNReal.ofReal m)^n := mul_le_mul_right (pow_le_pow_left' hmean n) _
      _=_ := by rw [ENNReal.ofReal_pow hB,ENNReal.ofReal_mul hB,mul_pow]
  obtain ⟨G,hGm,hGp,hG⟩ := cur_shift_disjoint_test μ (N:=N) (d:=d+2) (n:=n) (by omega) hn support hc U hUm hU₀
    (fun _=>B*m) (fun _=>mul_nonneg hB hm) hjoint
  refine ⟨G,hGm,hGp,?_⟩
  intro Z hZ w hw J hJ hj
  refine (hG Z hZ w hw J hJ hj).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat]
  try push_cast
  try ring

end ChaosF.Proofs
