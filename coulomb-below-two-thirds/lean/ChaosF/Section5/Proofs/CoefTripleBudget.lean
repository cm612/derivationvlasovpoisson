module
public import ChaosF.Section5.Proofs.CoefPairBudget

@[expose] public section
namespace ChaosF.Proofs
open Finset Set MeasureTheory Classical
open scoped ENNReal

def coefTripleSupport {N : ℕ} (p : Fin N×Fin N×Fin N) : Finset (Fin N) := {p.1,p.2.1,p.2.2}

noncomputable def coefTripleValue {α : Type} {N : ℕ} (U : α→α→ℝ)
    (p : Fin N×Fin N×Fin N) (w : Fin N→α) : ℝ :=
  if p.1=p.2.1 ∨ p.1=p.2.2 then 0 else U (w p.1) (w p.2.1)*U (w p.1) (w p.2.2)

/-- A single disjoint-tuple test for the square of the row sums;
repeated sources use the conditional second moment, distinct
sources the product of the conditional first moments. -/
theorem coef_triple_budget {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (U : α→α→ℝ) (M m₁ m₂ : ℝ) (hM : 0 ≤ M) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hUm : Measurable (Function.uncurry U)) (hUb : ∀ x y,0 ≤ U x y ∧ U x y ≤ M)
    (hmean : ∀ x,∫ y,U x y ∂μ ≤ m₁) (hsecond : ∀ x,∫ y,U x y^2 ∂μ ≤ m₂)
    (N n : ℕ) (hn : 1 ≤ n) :
    ∃ G : Set (Fin N→α),MeasurableSet G ∧
      (Measure.pi fun _ : Fin N=>μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ w∈G,FutureTupleBudget coefTripleSupport (fun p=>coefTripleValue U p w)
        ((N:ℝ)^2*m₂+(N:ℝ)^3*m₁^2) n 3 := by
  classical
  let P := Measure.pi fun _ : Fin N=>μ
  let V := coefTripleValue (N:=N) U
  have hV (p : Fin N×Fin N×Fin N) (w : Fin N→α) : 0 ≤ V p w ∧ V p w ≤ M^2 := by
    unfold V coefTripleValue
    split
    · exact ⟨le_rfl,sq_nonneg _⟩
    · exact ⟨mul_nonneg (hUb _ _).1 (hUb _ _).1,
        (mul_le_mul (hUb _ _).2 (hUb _ _).2 (hUb _ _).1 hM).trans_eq (by ring)⟩
  have hUV (i j : Fin N) : Measurable (fun w : Fin N→α=>U (w i) (w j)) :=
    hUm.comp (show Measurable (fun w : Fin N→α=>(w i,w j)) from (measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hVm (p : Fin N×Fin N×Fin N) : Measurable (V p) := by
    unfold V coefTripleValue
    split
    · exact measurable_const
    · exact (hUV _ _).mul (hUV _ _)
  have hDep (p : Fin N×Fin N×Fin N) (w w' : Fin N→α) (he : ∀ i∈coefTripleSupport p,w i=w' i) :
      V p w=V p w' := by
    have h1 := he p.1 (by simp [coefTripleSupport])
    have h2 := he p.2.1 (by simp [coefTripleSupport])
    have h3 := he p.2.2 (by simp [coefTripleSupport])
    simp only [V,coefTripleValue,h1,h2,h3]
  have hcard (p : Fin N×Fin N×Fin N) : (coefTripleSupport p).card≤3 := by
    unfold coefTripleSupport
    have h1 := card_insert_le p.1 ({p.2.1,p.2.2} : Finset (Fin N))
    have h2 := card_insert_le p.2.1 ({p.2.2} : Finset (Fin N))
    simp at h2
    omega
  obtain ⟨G,hGm,hGp,hG⟩ := RepulsiveChaos.disjoint_tuple_test μ (d:=3) (n:=n) (by norm_num) hn
    coefTripleSupport hcard V hVm (fun a Z=>(hV a Z).1)
    (fun a=>visit_integrable_bounded P _ (hVm a) _ (hV a)) hDep
  have hI (p : Fin N×Fin N×Fin N) : (∫ w,V p w ∂P)≤(if p.2.1=p.2.2 then m₂ else m₁^2) := by
    rcases p with ⟨i,j,k⟩
    by_cases h : i=j ∨ i=k
    · simp only [V,coefTripleValue,if_pos h,integral_zero]
      split <;> positivity
    · push_neg at h
      by_cases hjk : j=k
      · subst k
        have he := future_tuple_pair μ i j h.1 (fun x y=>U x y^2) (M^2) m₂ (sq_nonneg _) hm₂
          (hUm.pow_const 2) (fun x y=>⟨sq_nonneg _,pow_le_pow_left₀ (hUb x y).1 (hUb x y).2 2⟩) hsecond
        simpa [V,coefTripleValue,h.1,pow_two,P] using he
      · have he := future_tuple_two μ i j k h.1 h.2 hjk U U M M m₁ m₁ hM hM hm₁ hm₁ hUm hUm hUb hUb hmean hmean
        simpa [V,coefTripleValue,h.1,h.2,hjk,pow_two,P] using he
  have hE : (∑ p,∫ w,V p w ∂P)≤(N:ℝ)^2*m₂+(N:ℝ)^3*m₁^2 := by
    calc
      _ ≤ ∑ p : Fin N×Fin N×Fin N,if p.2.1=p.2.2 then m₂ else m₁^2 := sum_le_sum (fun p _=>hI p)
      _ ≤ ∑ p : Fin N×Fin N×Fin N,((if p.2.1=p.2.2 then m₂ else 0)+m₁^2) := sum_le_sum fun p _=>by split <;> nlinarith [sq_nonneg m₁]
      _ = _ := by
        rw [sum_add_distrib]
        simp only [Fintype.sum_prod_type]
        simp [pow_two,pow_succ,mul_assoc,Finset.sum_ite_eq',Fintype.card_prod]
  refine ⟨G,hGm,hGp,?_⟩
  intro w hw c hc J hJ hrow
  exact (hG w hw c hc J hJ hrow).trans (add_le_add_left (mul_le_mul_of_nonneg_left hE (by positivity)) _)

end ChaosF.Proofs
