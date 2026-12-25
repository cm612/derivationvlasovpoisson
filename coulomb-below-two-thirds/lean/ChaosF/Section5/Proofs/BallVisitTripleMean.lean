module
public import ChaosF.Section5.Proofs.BallVisitPairTest
public import ChaosF.Section5.Proofs.FutureTupleCondition

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical

abbrev BallTriple (N : ℕ) := Fin N×Fin N×Fin N

def ballTripleSupport {N : ℕ} (p : BallTriple N) : Finset (Fin N) := {p.1,p.2.1,p.2.2}

noncomputable def ballTripleTerm {α : Type} {N : ℕ} (A : Set α)
    (W B : α→α→ℝ) (p : BallTriple N) (Z : Fin N→α) : ℝ :=
  if p.1≠p.2.1 ∧ p.1≠p.2.2 ∧ p.2.1≠p.2.2 ∧ (Z p.1∈A ∨ Z p.2.1∈A)
    then W (Z p.1) (Z p.2.1)*B (Z p.1) (Z p.2.2) else 0

/-- A two-label visit weighted by either endpoint's membership in the
prescribed balls. Symmetry permits conditioning at either endpoint. -/
theorem ball_either_pair_mean {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (A : Set α) (hA : MeasurableSet A) (W : α→α→ℝ)
    (M m : ℝ) (hM : 0≤M) (hm : 0≤m) (hW : Measurable (Function.uncurry W))
    (hb : ∀ x y,0≤W x y ∧ W x y≤M) (hs : ∀ x y,W x y=W y x)
    (hmean : ∀ x,∫ y,W x y ∂μ≤m) {i j : Fin N} (hij : i≠j) :
    (∫ Z, (if Z i∈A ∨ Z j∈A then W (Z i) (Z j) else 0) ∂Measure.pi (fun _ : Fin N=>μ))≤2*μ.real A*m := by
  let P := Measure.pi (fun _ : Fin N=>μ)
  let F := fun Z : Fin N→α=>if Z i∈A ∨ Z j∈A then W (Z i) (Z j) else 0
  let U := ballPairTerm A W (i,j)
  let V := ballPairTerm A W (j,i)
  have hWI : Measurable (fun Z : Fin N→α=>W (Z i) (Z j)) := hW.comp
    (show Measurable (fun Z : Fin N→α=>(Z i,Z j)) from (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hWJ : Measurable (fun Z : Fin N→α=>W (Z j) (Z i)) := hW.comp
    (show Measurable (fun Z : Fin N→α=>(Z j,Z i)) from (measurable_pi_apply j).prodMk (measurable_pi_apply i))
  have hAm (k : Fin N) : MeasurableSet {Z : Fin N→α | Z k∈A} := (hA.preimage (measurable_pi_apply k))
  have hUeq : U=(fun Z=>if Z i∈A then W (Z i) (Z j) else 0) := by funext Z; simp [U,ballPairTerm,hij]
  have hVeq : V=(fun Z=>if Z j∈A then W (Z j) (Z i) else 0) := by funext Z; simp [V,ballPairTerm,hij.symm]
  have hUi : Integrable U P := by
    rw [hUeq]
    exact visit_integrable_bounded P _ (Measurable.ite (hAm i) hWI measurable_const) M
      (fun Z=>by split <;> simp [hb,hM])
  have hVi : Integrable V P := by
    rw [hVeq]
    exact visit_integrable_bounded P _ (Measurable.ite (hAm j) hWJ measurable_const) M
      (fun Z=>by split <;> simp [hb,hM])
  have hDom (Z : Fin N→α) : F Z≤U Z+V Z := by
    rw [hUeq,hVeq]
    change F Z≤(if Z i∈A then W (Z i) (Z j) else 0)+(if Z j∈A then W (Z j) (Z i) else 0)
    rw [hs (Z j) (Z i)]
    by_cases hi : Z i∈A <;> by_cases hj : Z j∈A <;> simp [F,hi,hj,hb]
  calc
    _ ≤ ∫ Z,U Z+V Z ∂P := integral_mono_of_nonneg
      (ae_of_all _ fun Z=>by dsimp [F]; split; exact (hb _ _).1; exact le_rfl) (hUi.add hVi) (ae_of_all _ hDom)
    _ = (∫ Z,U Z ∂P)+(∫ Z,V Z ∂P) := integral_add hUi hVi
    _ ≤ _ := by
      have h1 := ball_pair_mean μ A hA W M m hM hm hW hb hmean (i,j)
      have h2 := ball_pair_mean μ A hA W M m hM hm hW hb hmean (j,i)
      exact (add_le_add h1 h2).trans_eq (by ring)

/-- The distinct-label triple expectation pays the visit row, the
quadratic coefficient row and the ball-union measure separately. -/
theorem ball_triple_mean {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (A : Set α) (hA : MeasurableSet A) (W B : α→α→ℝ)
    (M m b : ℝ) (hM : 0≤M) (hm : 0≤m) (hb : 0≤b)
    (hW : Measurable (Function.uncurry W)) (hB : Measurable (Function.uncurry B))
    (hWb : ∀ x y,0≤W x y ∧ W x y≤M) (hBb : ∀ x y,0≤B x y ∧ B x y≤1)
    (hWs : ∀ x y,W x y=W y x)
    (hWmean : ∀ x,∫ y,W x y ∂μ≤m) (hBmean : ∀ x,∫ y,B x y ∂μ≤b)
    (p : BallTriple N) :
    (∫ Z,ballTripleTerm A W B p Z ∂Measure.pi (fun _ : Fin N=>μ))≤2*μ.real A*m*b := by
  by_cases hdis : p.1≠p.2.1 ∧ p.1≠p.2.2 ∧ p.2.1≠p.2.2
  · obtain ⟨hij,hik,hjk⟩ := hdis
    let F := fun Z : Fin N→α=>if Z p.1∈A ∨ Z p.2.1∈A then W (Z p.1) (Z p.2.1) else 0
    have hFm : Measurable F := Measurable.ite
      (((hA.preimage (measurable_pi_apply p.1))).union (hA.preimage (measurable_pi_apply p.2.1)))
      (hW.comp (show Measurable (fun Z : Fin N→α=>(Z p.1,Z p.2.1)) from (measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2.1))) measurable_const
    have hFb (Z : Fin N→α) : 0≤F Z ∧ F Z≤M := by unfold F; split; exact hWb _ _; exact ⟨le_rfl,hM⟩
    have hdep (Z : Fin N→α) (z : α) : F (Function.update Z p.2.2 z)=F Z := by
      dsimp [F]
      rw [Function.update_of_ne hik,Function.update_of_ne hjk]
    have h := future_tuple_leaf μ p.1 p.2.2 hik B 1 b (by norm_num) hb hB hBb hBmean F M hM hFm hFb hdep
    have hEq : ballTripleTerm A W B p=(fun Z=>B (Z p.1) (Z p.2.2)*F Z) := by
      funext Z
      unfold ballTripleTerm F
      by_cases h : Z p.1∈A ∨ Z p.2.1∈A
      · rw [if_pos ⟨hij,hik,hjk,h⟩,if_pos h,mul_comm]
      · rw [if_neg (fun hh=>h hh.2.2.2),if_neg h,mul_zero]
    rw [hEq]
    exact h.trans ((mul_le_mul_of_nonneg_left (ball_either_pair_mean μ A hA W M m hM hm hW hWb hWs hWmean hij) hb).trans_eq (by ring))
  · have he : ballTripleTerm A W B p=fun _=>0 := by funext Z; exact if_neg (fun h=>hdis ⟨h.1,h.2.1,h.2.2.1⟩)
    rw [he,integral_zero]
    positivity [measureReal_nonneg (μ:=μ) (s:=A)]

end ChaosF.Proofs
