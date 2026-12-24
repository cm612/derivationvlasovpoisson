module
public import ChaosF.Section5.Proofs.FutureWeightAssembly

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- The near part of the frozen refined pointwise bound, on all
sources in S₀. The additional edge can attach to either endpoint. -/
noncomputable def futureInternalCost {N : ℕ} (E : Env) (I : Step N) (back : Bool)
    (Z : Config N) (S₀ : Finset (Fin N)) (i : Fin N) : ℝ :=
  ∑ k∈(S₀.erase i).filter (fun k=>I.near E back (Z i) (Z k)),
    (S4.aStep N*I.pb E back (Z i) (Z k)^2/I.pu E back (Z i) (Z k)+
      (∑ l∈((S₀.erase i).erase k).filter (fun l=>I.pr E back (Z i) (Z l)≤I.d),
        I.h*I.pb E back (Z i) (Z k)*I.pb E back (Z i) (Z l)/I.pr E back (Z i) (Z k))+
      (∑ l∈((S₀.erase i).erase k).filter (fun l=>I.pr E back (Z k) (Z l)≤I.d),
        I.h*I.pb E back (Z i) (Z k)*I.pb E back (Z k) (Z l)/I.pr E back (Z i) (Z k)))

/-- The hit-filtered sum of the preceding expression is the sum
of the first and both wedge tuple families. -/
theorem future_internal_cost_sum {N : ℕ} (E : Env) (I : Step N) (back : Bool)
    (Z : Config N) (S₀ S : Finset (Fin N)) (r : ℝ) :
    (∑ i∈S,∑ j∈(S.erase i).filter (FutureActualData.hit E I back Z r i),futureInternalCost E I back Z S₀ i)=
      ((∑ q∈futureFirstSet S₀ S (FutureActualData.near E I back Z) (FutureActualData.hit E I back Z r),
        S4.aStep N*I.pb E back (Z q.1) (Z q.2.2.1)^2/I.pu E back (Z q.1) (Z q.2.2.1))+
      (∑ q∈futureWedgeSet S₀ S (FutureActualData.near E I back Z) (FutureActualData.close E I back Z) (FutureActualData.hit E I back Z r) false,
        I.h*I.pb E back (Z q.1) (Z q.2.2.1)*I.pb E back (Z q.1) (Z q.2.2.2)/I.pr E back (Z q.1) (Z q.2.2.1))+
      (∑ q∈futureWedgeSet S₀ S (FutureActualData.near E I back Z) (FutureActualData.close E I back Z) (FutureActualData.hit E I back Z r) true,
        I.h*I.pb E back (Z q.1) (Z q.2.2.1)*I.pb E back (Z q.2.2.1) (Z q.2.2.2)/I.pr E back (Z q.1) (Z q.2.2.1))) := by
  classical
  rw [future_first_set_sum S₀ S (FutureActualData.near E I back Z) (FutureActualData.hit E I back Z r)
    (fun i k=>S4.aStep N*I.pb E back (Z i) (Z k)^2/I.pu E back (Z i) (Z k)),
    future_wedge_set_sum S₀ S (FutureActualData.near E I back Z) (FutureActualData.close E I back Z) (FutureActualData.hit E I back Z r) false
      (fun i k l=>I.h*I.pb E back (Z i) (Z k)*I.pb E back (Z i) (Z l)/I.pr E back (Z i) (Z k)),
    future_wedge_set_sum S₀ S (FutureActualData.near E I back Z) (FutureActualData.close E I back Z) (FutureActualData.hit E I back Z r) true
      (fun i k l=>I.h*I.pb E back (Z i) (Z k)*I.pb E back (Z k) (Z l)/I.pr E back (Z i) (Z k))]
  unfold futureInternalCost FutureActualData.near FutureActualData.close
  simp only [Bool.false_eq_true,ite_false,ite_true]
  simp_rw [sum_add_distrib]

/-- Missed-source cost nonnegative on any ordered step. -/
theorem future_miss_nonneg {E : Env} {N : ℕ} (I : Step N) (ht : I.InTime E.T) (Z : ℝ→Config N)
    (K : Pos→Pos) (back : Bool) (S₀ : Finset (Fin N)) (i : Fin N) :
    0≤I.miss E Z K back S₀ i := by
  unfold Step.miss
  exact sum_nonneg fun k _=>intervalIntegral.integral_nonneg ht.order (fun _ _=>mul_nonneg (by unfold charge; positivity) (norm_nonneg _))

/-- The list-square witness is nonnegative on the original sources.
This makes the hit-to-mask exterior domination valid. -/
theorem future_square_nonneg {E : Env} {N : ℕ} (I : Step N) (ht : I.InTime E.T) (Z : ℝ→Config N)
    (back : Bool) (S₀ : Finset (Fin N)) (s : Fin N→ℝ)
    (hs : ∀ i∈S₀,∀ t∈Icc I.a I.b,‖I.dev E Z back t i‖≤s i) :
    ∀ i∈S₀,0≤s i :=
  fun i hi=>(norm_nonneg _).trans (hs i hi I.a ⟨le_rfl,ht.order⟩)

end ChaosF.Proofs
