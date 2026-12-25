module
public import ChaosF.Section7.Proofs.MatrixProbeFamily
public import ChaosF.Section7.Proofs.CurShiftDisjointTest

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Weight on a tuple with one actual fine visit and arbitrary local
nonnegative auxiliary weights, omitting the fine endpoint at slot 1. -/
noncomputable def matrixProbeTuple {N d : ℕ} (F : Pred) (L : Restart N)
    (back : Bool) (κ z : ℝ) (Q : (Fin (d+2)→Phase)→ℝ)
    (a : Fin (d+2)→Fin N) (Z : Config N) : ℝ :=
  if Function.Injective a ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (a 0) (a 1)
    then Q (fun r=>Z (a r)) else 0

set_option maxHeartbeats 750000 in
/-- Weighted fine-tuple confidence test, usable with adaptive retained
lists, arbitrary nonnegative weights, and only the corresponding
incidence estimate. In contrast to a cardinal test, its leading term
is the weighted mean, not the mean times the maximal degree. -/
theorem matrix_probe_weighted_test_pos (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ : ℝ)
    (hκ : 0<κ) (d : ℕ) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool),
      N₀≤N→F.Setup (L.I.from' back) P Bs T pad Cf cf N→L.I.a≤L.I.b→L.T'≤F.θ→
      ∀ Q : (Fin (d+2)→Phase)→ℝ,Measurable Q→(∀ w,0≤Q w)→
      (∀ w (x : Pos),Q (Function.update w 1 (x,(w 1).2))=Q w)→
      ∀ m : ℝ,0≤m→(∫⁻ w,(arr_probe_coarse N F (L.I.from' back) L.I.b L.T'
        (fun _ : Fin (d+2)→Phase=>True)).indicator (fun w=>ENNReal.ofReal (Q w)) w
        ∂(Measure.pi fun _ : Fin (d+2)=>RepulsiveChaos.markLaw F.E.f (L.I.from' back)))≤ENNReal.ofReal m→
      ∀ z∈Icc (F.E.ε N) (scRho N),∀ k : ℕ,1≤k→
      let μ := productLaw F.E.f (L.I.from' back) N
      let U := matrixProbeTuple F L back κ z Q
      ∃ G : Set (Config N),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
        ∀ Z∈G,∀ w : (Fin (d+2)→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→
          ∀ J : ℝ,0≤J→
          (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w a*U a Z≤J)→
          ∑ a,w a*U a Z≤2*Real.exp 1*((N:ℝ)^(d+2)*(C*(z/scRf N)^2*m))+2*(k:ℝ)*(d+2)*J := by
  obtain ⟨C,hC,N₀,hfam⟩ := matrix_probe_weighted_family_pos P Bs T pad Cf cf κ hκ d
  refine ⟨C,hC,N₀,?_⟩
  intro F N L back hN hF hab hT Q hQ hQ₀ hQ' m hm hmean z hz k hk μ U
  let s := L.I.from' back
  let b := L.I.b
  let t := L.T'
  have hb : s≤b := by cases back <;> simp [s,b,Step.from',hab]
  let S := fun a : Fin (d+2)→Fin N=>Finset.univ.image a
  have hcard (a : Fin (d+2)→Fin N) : (S a).card≤d+2 := Finset.card_image_le.trans_eq (by simp)
  have hUm (a : Fin (d+2)→Fin N) : Measurable (U a) := by
    unfold U matrixProbeTuple
    by_cases ha : Function.Injective a
    · simp only [ha,true_and]
      have hne : a 0≠a 1 := fun h=>by
        have H := congrArg Fin.val (ha h)
        simp at H
      have he : {Z : Config N | Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (a 0) (a 1)}=
          arr_probe_fine F s b t κ z (a 0) (a 1) := by
        ext Z
        simp only [Fine,arr_probe_fine,mem_ofPred_eq,spd,ypos,s,b,t]
        exact and_iff_right hne
      have hf := arr_probe_fine_meas s P Bs T pad Cf cf hF b t (κ*z) hb hT (a 0) (a 1)
      exact Measurable.ite (he ▸ hf) (hQ.comp (measurable_pi_iff.mpr fun r=>measurable_pi_apply (a r))) measurable_const
    · simp [ha]
  have hU₀ (a : Fin (d+2)→Fin N) (Z : Config N) : 0≤U a Z := by
    unfold U matrixProbeTuple
    split_ifs <;> first | exact hQ₀ _ | exact le_rfl
  let M₀ := C*(z/scRf N)^2*m
  have hm₀ : 0≤M₀ := by unfold M₀; positivity
  have hjoint (M : Fin k→Fin (d+2)→Fin N)
      (hdis : ∀ e f,e≠f→Disjoint (S (M e)) (S (M f))) :
      (∫⁻ Z,∏ e,ENNReal.ofReal (U (M e) Z) ∂μ)≤∏ _e : Fin k,ENNReal.ofReal M₀ := by
    by_cases hi : ∀ e,Function.Injective (M e)
    swap
    · push Not at hi
      obtain ⟨e,he⟩ := hi
      have hzero (Z : Config N) : ∏ f,ENNReal.ofReal (U (M f) Z)=0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ e)
        simp [U,matrixProbeTuple,he]
      simp_rw [hzero,lintegral_zero]
      exact bot_le
    have hM : Function.Injective (Function.uncurry M) := by
      rintro ⟨e,r⟩ ⟨f,r'⟩ he
      by_cases h : e=f
      · subst f
        exact Prod.ext rfl (hi e he)
      · exact False.elim ((Finset.disjoint_left.mp (hdis e f h)) (Finset.mem_image_of_mem _ (Finset.mem_univ r))
          ((show M e r=M f r' from he).symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r')))
    let Q' := fun w=>ENNReal.ofReal (Q w)
    have hQ'm : Measurable Q' := hQ.ennreal_ofReal
    have hQ'f (w : Fin (d+2)→Phase) (x : Pos) : Q' (Function.update w 1 (x,(w 1).2))=Q' w := congrArg ENNReal.ofReal (hQ' w x)
    have hf := hfam F N L back hN hF hab hT Q' hQ'm hQ'f z hz k M hM
    have he (Z : Config N) (e : Fin k) : ENNReal.ofReal (U (M e) Z)=
        if Z∈arr_probe_fine F s b t κ z (M e 1) (M e 0) then Q' (fun r=>Z (M e r)) else 0 := by
      unfold U matrixProbeTuple
      simp only [hi e,true_and]
      have hne : M e 0≠M e 1 := fun h=>by
        have H := congrArg Fin.val (hi e h)
        simp at H
      have heq : Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (M e 0) (M e 1) ↔
          Z∈arr_probe_fine F s b t κ z (M e 0) (M e 1) := by
        simp only [Fine,arr_probe_fine,mem_ofPred_eq,spd,ypos,s,b,t]
        exact and_iff_right hne
      have hr : Z∈arr_probe_fine F s b t κ z (M e 0) (M e 1) ↔
          Z∈arr_probe_fine F s b t κ z (M e 1) (M e 0) :=
        ⟨fun h=>arr_probe_reverse F s b t κ z _ _ h,fun h=>arr_probe_reverse F s b t κ z _ _ h⟩
      rw [heq,hr]
      split_ifs <;> simp [Q']
    simp_rw [he]
    refine hf.trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    apply pow_le_pow_left
    rw [ENNReal.ofReal_mul (show 0≤C*(z/scRf N)^2 by positivity)]
    exact mul_le_mul_right hmean _
  obtain ⟨G,hGm,hGp,hG⟩ := cur_shift_disjoint_test μ (N:=N) (d:=d+2) (n:=k) (by omega) hk S hcard U hUm hU₀
    (fun _=>M₀) (fun _=>hm₀) hjoint
  refine ⟨G,hGm,hGp,?_⟩
  intro Z hZ w hw J hJ hj
  refine (hG Z hZ w hw J hJ hj).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat]
  unfold M₀
  ring

/-- The original fully frozen-slot confidence interface. -/
theorem matrix_probe_weighted_test (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ : ℝ)
    (hκ : 0<κ) (d : ℕ) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool),
      N₀≤N→F.Setup (L.I.from' back) P Bs T pad Cf cf N→L.I.a≤L.I.b→L.T'≤F.θ→
      ∀ Q : (Fin (d+2)→Phase)→ℝ,Measurable Q→(∀ w,0≤Q w)→
      (∀ w (x : Phase),Q (Function.update w 1 x)=Q w)→
      ∀ m : ℝ,0≤m→(∫⁻ w,(arr_probe_coarse N F (L.I.from' back) L.I.b L.T'
        (fun _ : Fin (d+2)→Phase=>True)).indicator (fun w=>ENNReal.ofReal (Q w)) w
        ∂(Measure.pi fun _ : Fin (d+2)=>RepulsiveChaos.markLaw F.E.f (L.I.from' back)))≤ENNReal.ofReal m→
      ∀ z∈Icc (F.E.ε N) (scRho N),∀ k : ℕ,1≤k→
      let μ := productLaw F.E.f (L.I.from' back) N
      let U := matrixProbeTuple F L back κ z Q
      ∃ G : Set (Config N),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
        ∀ Z∈G,∀ w : (Fin (d+2)→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→
          ∀ J : ℝ,0≤J→
          (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w a*U a Z≤J)→
          ∑ a,w a*U a Z≤2*Real.exp 1*((N:ℝ)^(d+2)*(C*(z/scRf N)^2*m))+2*(k:ℝ)*(d+2)*J := by
  obtain ⟨C,hC,N₀,h⟩ := matrix_probe_weighted_test_pos P Bs T pad Cf cf κ hκ d
  exact ⟨C,hC,N₀,fun F N L back hN hF hab ht Q hQ hQ₀ hQ' =>
    h F N L back hN hF hab ht Q hQ hQ₀ (fun w x=>hQ' w (x,(w 1).2))⟩

end ChaosF.Proofs
