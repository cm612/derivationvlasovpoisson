module
public import ChaosF.Section5.Proofs.FutureTupleOmit
public import ChaosF.Section5.Proofs.FutureTupleThree
public import ChaosF.Section5.Proofs.BallVisitTripleApply

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical Finset
open scoped ENNReal

/-- A bounded kernel together with its conditional first-moment cap. -/
structure CentralKernelData {α : Type} [MeasurableSpace α] (μ : Measure α)
    (K : α→α→ℝ) (M m : ℝ) : Prop where
  Mpos : 0≤M
  mpos : 0≤m
  meas : Measurable (Function.uncurry K)
  bound : ∀ x y,0≤K x y ∧ K x y≤M
  mean : ∀ x,∫ y,K x y ∂μ≤m

def centralDistinct {N : ℕ} (p : FutureQuad N) : Prop :=
  p.1≠p.2.1 ∧ p.1≠p.2.2.1 ∧ p.1≠p.2.2.2 ∧
    p.2.1≠p.2.2.1 ∧ p.2.1≠p.2.2.2 ∧ p.2.2.1≠p.2.2.2

noncomputable def centralQuadTerm {α : Type} {N : ℕ} (W D Z : α→α→ℝ)
    (cross : Bool) (p : FutureQuad N) (w : Fin N→α) : ℝ :=
  if centralDistinct p then W (w p.1) (w p.2.1)*D (w p.1) (w p.2.2.1)*
    Z (w (if cross then p.2.1 else p.1)) (w p.2.2.2) else 0

/-- Fresh fourth source for either the receiver/receiver chain
or the two distinct sources at one receiver. -/
theorem central_quad_mean {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (W D Z : α→α→ℝ) (MW MD MZ mW mD mZ : ℝ)
    (hW : CentralKernelData μ W MW mW) (hD : CentralKernelData μ D MD mD)
    (hZ : CentralKernelData μ Z MZ mZ) (cross : Bool) (p : FutureQuad N) :
    (∫ w,centralQuadTerm W D Z cross p w ∂Measure.pi (fun _ : Fin N=>μ))≤mW*mD*mZ := by
  classical
  by_cases hp : centralDistinct p
  · let i := p.1
    let j := p.2.1
    let k := p.2.2.1
    let l := p.2.2.2
    let s := if cross then j else i
    have hij := hp.1
    have hik := hp.2.1
    have hil := hp.2.2.1
    have hjk := hp.2.2.2.1
    have hjl := hp.2.2.2.2.1
    have hkl := hp.2.2.2.2.2
    have hsl : s≠l := by cases cross; exact hil; exact hjl
    let G := fun w : Fin N→α=>W (w i) (w j)*D (w i) (w k)
    have hGm : Measurable G :=
      (hW.meas.comp (show Measurable (fun w : Fin N→α=>(w i,w j)) from (measurable_pi_apply i).prodMk (measurable_pi_apply j))).mul
        (hD.meas.comp (show Measurable (fun w : Fin N→α=>(w i,w k)) from (measurable_pi_apply i).prodMk (measurable_pi_apply k)))
    have hGb (w : Fin N→α) : 0≤G w ∧ G w≤MW*MD :=
      ⟨mul_nonneg (hW.bound _ _).1 (hD.bound _ _).1,mul_le_mul (hW.bound _ _).2 (hD.bound _ _).2 (hD.bound _ _).1 hW.Mpos⟩
    have hh := future_tuple_leaf μ s l hsl Z MZ mZ hZ.Mpos hZ.mpos hZ.meas hZ.bound hZ.mean
      G (MW*MD) (mul_nonneg hW.Mpos hD.Mpos) hGm hGb
      (fun w x=>by unfold G; rw [Function.update_of_ne hil,Function.update_of_ne hjl,Function.update_of_ne hkl])
    have hG := future_tuple_two μ i j k hij hik hjk W D MW MD mW mD hW.Mpos hD.Mpos hW.mpos hD.mpos hW.meas hD.meas hW.bound hD.bound hW.mean hD.mean
    calc
      _ = ∫ w,Z (w s) (w l)*G w ∂Measure.pi (fun _ : Fin N=>μ) := by
        apply integral_congr_ae
        filter_upwards [] with w
        unfold centralQuadTerm
        rw [if_pos hp]
        dsimp [G,s,i,j,k,l]
        ring
      _ ≤ _ := hh
      _ ≤ mZ*(mW*mD) := mul_le_mul_of_nonneg_left hG hZ.mpos
      _ = _ := by ring
  · simp only [centralQuadTerm,hp,ite_false,integral_zero]
    exact mul_nonneg (mul_nonneg hW.mpos hD.mpos) hZ.mpos

/-- The disjoint tuple estimate for distinct four-label coincidences.
The mean is the product of three conditional means; all repeated
labels are explicitly excluded and treated by separate tests. -/
theorem central_quad_budget {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (W D Z : α→α→ℝ) (MW MD MZ mW mD mZ : ℝ)
    (hW : CentralKernelData μ W MW mW) (hD : CentralKernelData μ D MD mD)
    (hZ : CentralKernelData μ Z MZ mZ) (cross : Bool) (N n : ℕ) (hn : 1≤n) :
    ∃ G : Set (Fin N→α),MeasurableSet G ∧
      (Measure.pi fun _ : Fin N=>μ) Gᶜ≤ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ w∈G,FutureTupleBudget futureQuadSupport (fun p=>centralQuadTerm W D Z cross p w)
        ((N:ℝ)^4*(mW*mD*mZ)) n 4 := by
  let P := Measure.pi (fun _ : Fin N=>μ)
  let F := fun p : FutureQuad N=>centralQuadTerm W D Z cross p
  have hWm (i j : Fin N) : Measurable (fun w : Fin N→α=>W (w i) (w j)) :=
    hW.meas.comp (show Measurable (fun w : Fin N→α=>(w i,w j)) from (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hDm (i j : Fin N) : Measurable (fun w : Fin N→α=>D (w i) (w j)) :=
    hD.meas.comp (show Measurable (fun w : Fin N→α=>(w i,w j)) from (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hZm (i j : Fin N) : Measurable (fun w : Fin N→α=>Z (w i) (w j)) :=
    hZ.meas.comp (show Measurable (fun w : Fin N→α=>(w i,w j)) from (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hFm (p : FutureQuad N) : Measurable (F p) := by
    unfold F centralQuadTerm
    split; exact ((hWm _ _).mul (hDm _ _)).mul (hZm _ _); exact measurable_const
  have hFb (p : FutureQuad N) (w : Fin N→α) : 0≤F p w ∧ F p w≤MW*MD*MZ := by
    unfold F centralQuadTerm
    split
    · exact ⟨mul_nonneg (mul_nonneg (hW.bound _ _).1 (hD.bound _ _).1) (hZ.bound _ _).1,
        mul_le_mul (mul_le_mul (hW.bound _ _).2 (hD.bound _ _).2 (hD.bound _ _).1 hW.Mpos)
          (hZ.bound _ _).2 (hZ.bound _ _).1 (mul_nonneg hW.Mpos hD.Mpos)⟩
    · exact ⟨le_rfl,by positivity [hW.Mpos,hD.Mpos,hZ.Mpos]⟩
  have hdep (p : FutureQuad N) (w w' : Fin N→α) (he : ∀ i∈futureQuadSupport p,w i=w' i) : F p w=F p w' := by
    have h₁ := he p.1 (by simp [futureQuadSupport])
    have h₂ := he p.2.1 (by simp [futureQuadSupport])
    have h₃ := he p.2.2.1 (by simp [futureQuadSupport])
    have h₄ := he p.2.2.2 (by simp [futureQuadSupport])
    cases cross <;> simp [F,centralQuadTerm,h₁,h₂,h₃,h₄]
  obtain ⟨G,hGm,hGp,hG⟩ := RepulsiveChaos.disjoint_tuple_test μ (d:=4) (n:=n) (by norm_num) hn
    futureQuadSupport future_quad_support_card F hFm (fun p w=>(hFb p w).1)
    (fun p=>visit_integrable_bounded P _ (hFm p) _ (hFb p)) hdep
  refine ⟨G,hGm,hGp,?_⟩
  intro w hw
  intro v hv J hJ hi
  have hsum : (∑ p : FutureQuad N,∫ w,F p w ∂P)≤(N:ℝ)^4*(mW*mD*mZ) :=
    (sum_le_sum fun p _=>central_quad_mean μ W D Z MW MD MZ mW mD mZ hW hD hZ cross p).trans_eq (by
      have hc : Fintype.card (FutureQuad N)=N^4 := by simp [FutureQuad,pow_succ]; ring
      rw [sum_const,nsmul_eq_mul,card_univ,hc,Nat.cast_pow])
  exact (hG w hw v hv J hJ hi).trans (by nlinarith only [mul_le_mul_of_nonneg_left hsum (show 0≤2*Real.exp 1 by positivity)])

end ChaosF.Proofs
