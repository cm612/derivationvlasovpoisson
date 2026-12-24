module
public import ChaosF.Section5.Proofs.FutureInternalIncidence
public import ChaosF.Section5.Proofs.FutureJointTuple

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset

/-- Fixed-bin kernels have nonnegative conditional means and are
measurable indicators (or bounded by one). -/
structure FuturePairTest {α : Type} [MeasurableSpace α] (μ : Measure α)
    (P : α→α→ℝ) (m : ℝ) : Prop where
  pos : 0≤m
  meas : Measurable (Function.uncurry P)
  bound : ∀ x y,0≤P x y ∧ P x y≤1
  mean : ∀ x,∫ y,P x y ∂μ≤m

structure FutureJointTestData {α : Type} [MeasurableSpace α] (μ : Measure α)
    (P : α→α→α→ℝ) (m : ℝ) : Prop where
  pos : 0≤m
  meas : Measurable (fun p : α×α×α=>P p.1 p.2.1 p.2.2)
  bound : ∀ x y z,0≤P x y z ∧ P x y z≤1
  mean : ∀ x y,∫ z,P x y z ∂μ≤m

/-- First-price family encoded by four marks with last mark equal to
the third. The repeated visit edge uses the same-pair joint kernel. -/
noncomputable def futureInternalFirst {α : Type} {N : ℕ} (J P D : α→α→ℝ)
    (p : FutureQuad N) (w : Fin N→α) : ℝ :=
  if p.1≠p.2.1 ∧ p.1≠p.2.2.1 ∧ p.2.2.1=p.2.2.2 then
    if p.2.1=p.2.2.1 then D (w p.1) (w p.2.1)
    else J (w p.1) (w p.2.1)*P (w p.1) (w p.2.2.1)
  else 0

/-- Second-price family with the additional internal edge attached
to either endpoint. The visit mark can coincide with either of the
two noncentral internal labels. -/
noncomputable def futureInternalWedge {α : Type} {N : ℕ} (J P Q D : α→α→ℝ)
    (E : α→α→α→ℝ) (back : Bool) (p : FutureQuad N) (w : Fin N→α) : ℝ :=
  let i := p.1
  let j := p.2.1
  let k := p.2.2.1
  let l := p.2.2.2
  let a := if back then k else i
  if i≠j ∧ i≠k ∧ i≠l ∧ k≠l then
    if j=k then D (w i) (w j)*Q (w a) (w l)
    else if j=l then E (w a) (w i) (w j)*P (w i) (w k)
    else J (w i) (w j)*P (w i) (w k)*Q (w a) (w l)
  else 0

/-- All first-price fixed-bin expectations, grouped by whether the
visit label repeats the internal partner. -/
theorem future_internal_first_expect {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (J P D : α→α→ℝ) (j₀ p₀ d₀ : ℝ)
    (hJ : FuturePairTest μ J j₀) (hP : FuturePairTest μ P p₀) (hD : FuturePairTest μ D d₀) (N : ℕ) :
    (∑ p : FutureQuad N,∫ w,futureInternalFirst J P D p w ∂Measure.pi (fun _ : Fin N=>μ))≤
      (N:ℝ)^3*(j₀*p₀)+(N:ℝ)^2*d₀ := by
  classical
  have h (p : FutureQuad N) : (∫ w,futureInternalFirst J P D p w ∂Measure.pi (fun _ : Fin N=>μ))≤
      (if p.2.2.1=p.2.2.2 then j₀*p₀ else 0)+(if p.2.1=p.2.2.1 ∧ p.2.2.1=p.2.2.2 then d₀ else 0) := by
    rcases p with ⟨i,j,k,l⟩
    by_cases hv : i≠j ∧ i≠k ∧ k=l
    · obtain ⟨hij,hik,hkl⟩ := hv
      subst l
      by_cases hjk : j=k
      · subst j
        simp [futureInternalFirst,hik]
        exact (future_tuple_pair μ i k hik D 1 d₀ zero_le_one hD.pos hD.meas hD.bound hD.mean).trans (le_add_of_nonneg_left (mul_nonneg hJ.pos hP.pos))
      · simp [futureInternalFirst,hij,hik,hjk]
        exact future_tuple_two μ i j k hij hik hjk J P 1 1 j₀ p₀ zero_le_one zero_le_one hJ.pos hP.pos hJ.meas hP.meas hJ.bound hP.bound hJ.mean hP.mean
    · simp [futureInternalFirst,hv]
      exact add_nonneg (by split <;> positivity [hJ.pos,hP.pos]) (by split <;> positivity [hD.pos])
  refine (sum_le_sum fun p _=>h p).trans_eq ?_
  simp only [Fintype.sum_prod_type,sum_add_distrib]
  have he (j k : Fin N) : (∑ l : Fin N,if j=k ∧ k=l then d₀ else 0)=(if j=k then d₀ else 0) := by by_cases he : j=k <;> simp [he]
  simp_rw [he]
  simp
  ring

/-- All second-price fixed-bin expectations. The three-label cases
are treated by conditioning on the visiting mark before integrating
the remaining leaf. -/
theorem future_internal_wedge_expect {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (J P Q D : α→α→ℝ) (E : α→α→α→ℝ) (back : Bool) (j₀ p₀ q₀ d₀ e₀ : ℝ)
    (hJ : FuturePairTest μ J j₀) (hP : FuturePairTest μ P p₀) (hQ : FuturePairTest μ Q q₀)
    (hD : FuturePairTest μ D d₀) (hE : FutureJointTestData μ E e₀) (N : ℕ) :
    (∑ p : FutureQuad N,∫ w,futureInternalWedge J P Q D E back p w ∂Measure.pi (fun _ : Fin N=>μ))≤
      (N:ℝ)^4*(j₀*p₀*q₀)+(N:ℝ)^3*(d₀*q₀+e₀*p₀) := by
  classical
  have ha : 0≤j₀*p₀*q₀ := by positivity [hJ.pos,hP.pos,hQ.pos]
  have hb : 0≤d₀*q₀ := by positivity [hD.pos,hQ.pos]
  have hc : 0≤e₀*p₀ := by positivity [hE.pos,hP.pos]
  have h (p : FutureQuad N) :
      (∫ w,futureInternalWedge J P Q D E back p w ∂Measure.pi (fun _ : Fin N=>μ))≤
        j₀*p₀*q₀+(if p.2.1=p.2.2.1 then d₀*q₀ else 0)+(if p.2.1=p.2.2.2 then e₀*p₀ else 0) := by
    rcases p with ⟨i,j,k,l⟩
    by_cases hv : i≠j ∧ i≠k ∧ i≠l ∧ k≠l
    · obtain ⟨hij,hik,hil,hkl⟩ := hv
      let p := if back then k else i
      have hp : p=i ∨ p=k := by cases back <;> simp [p]
      by_cases hjk : j=k
      · subst k
        have hD3 : Measurable (fun p : α×α×α=>D p.1 p.2.2) :=
          hD.meas.comp (measurable_fst.prodMk measurable_snd.snd)
        have hh := future_repeat_joint_tuple_mean μ i j l p hij hil hkl hp (fun x _ z=>D x z) Q 1 1 d₀ q₀ zero_le_one zero_le_one hD.pos hQ.pos
          hD3 hQ.meas (fun x _ z=>hD.bound x z) hQ.bound (fun x _=>hD.mean x) hQ.mean
        simp [futureInternalWedge,hij,hil,hkl]
        exact hh.trans (by linarith only [ha])
      · by_cases hjl : j=l
        · subst l
          have hh : (∫ w,E (w p) (w i) (w j)*P (w i) (w k) ∂Measure.pi (fun _ : Fin N=>μ))≤e₀*p₀ := by
            rcases hp with hp|hp
            · rw [hp]
              exact future_joint_tuple_mean μ i j k hij hik hjk (fun _ y z=>E y y z) P 1 1 e₀ p₀ zero_le_one zero_le_one hE.pos hP.pos
                (hE.meas.comp (show Measurable (fun p : α×α×α=>(p.2.1,p.2.1,p.2.2)) by fun_prop)) hP.meas
                (fun _ y z=>hE.bound y y z) hP.bound (fun _ y=>hE.mean y y) hP.mean
            · rw [hp]
              exact future_joint_tuple_mean μ i j k hij hik hjk E P 1 1 e₀ p₀ zero_le_one zero_le_one hE.pos hP.pos hE.meas hP.meas hE.bound hP.bound hE.mean hP.mean
          simp [futureInternalWedge,hij,hik,hkl,hjk]
          exact hh.trans (by linarith only [ha])
        · simp [futureInternalWedge,hij,hik,hil,hkl,hjk,hjl]
          exact future_tuple_three μ i j k l p hij hik hil hjk hjl hkl hp J P Q 1 1 1 j₀ p₀ q₀
            zero_le_one zero_le_one zero_le_one hJ.pos hP.pos hQ.pos hJ.meas hP.meas hQ.meas hJ.bound hP.bound hQ.bound hJ.mean hP.mean hQ.mean
    · simp [futureInternalWedge,hv]
      exact add_nonneg (add_nonneg ha (by split <;> first | assumption | norm_num)) (by split <;> first | assumption | norm_num)
  refine (sum_le_sum fun p _=>h p).trans_eq ?_
  simp only [Fintype.sum_prod_type,sum_add_distrib]
  have he (j k : Fin N) : (∑ _l : Fin N,if j=k then d₀*q₀ else 0)=(if j=k then (N:ℝ)*(d₀*q₀) else 0) := by split_ifs <;> simp
  simp_rw [he]
  simp
  ring
end ChaosF.Proofs
