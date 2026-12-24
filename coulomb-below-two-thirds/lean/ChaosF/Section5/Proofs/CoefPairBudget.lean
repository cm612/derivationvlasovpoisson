module
public import ChaosF.Section5.Proofs.FutureTupleOmit
public import ChaosF.Section5.Proofs.FutureTuplePair

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal

/-- Uniform conditional mean of a threshold indicator, with no
independence assumption about subsequent retained lists. -/
theorem coef_threshold_mean {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (U : α→α→ℝ) (M m s : ℝ) (hM : 0≤M) (hs : 0<s)
    (hUm : Measurable (Function.uncurry U)) (hUb : ∀ x y,0≤U x y ∧ U x y≤M)
    (hmean : ∀ x,∫ y,U x y ∂μ≤m) :
    Measurable (Function.uncurry (fun x y=>if s<U x y then (1:ℝ) else 0)) ∧
    ∀ x,∫ y,(if s<U x y then (1:ℝ) else 0) ∂μ≤m/s := by
  have hF : Measurable (Function.uncurry (fun x y=>if s<U x y then (1:ℝ) else 0)) :=
    measurable_const.piecewise (measurableSet_lt measurable_const hUm) measurable_const
  refine ⟨hF,?_⟩
  intro x
  have hm : Measurable (U x) := hUm.comp (measurable_const.prodMk measurable_id)
  calc
    _ ≤ ∫ y,U x y/s ∂μ := by
      apply integral_mono_of_nonneg (μ:=μ) (f:=fun y=>if s<U x y then (1:ℝ) else 0)
        (ae_of_all _ fun y=>by change 0 ≤ (if s<U x y then (1:ℝ) else 0); split <;> norm_num)
        ((visit_integrable_bounded μ _ hm M (hUb x)).div_const s)
      filter_upwards [] with y
      split
      · rename_i hy
        exact (le_div_iff₀ hs).2 (by linarith)
      · exact div_nonneg (hUb x y).1 hs.le
    _ = (∫ y,U x y ∂μ)/s := integral_div _ _
    _ ≤ _ := div_le_div_of_nonneg_right (hmean x) hs.le

def coefPairSupport {N : ℕ} (a : Fin N×Fin N) : Finset (Fin N) := {a.1,a.2}

noncomputable def coefPairValue {α : Type} {N : ℕ} (U : α→α→ℝ)
    (a : Fin N×Fin N) (w : Fin N→α) : ℝ :=
  if a.1=a.2 then 0 else U (w a.1) (w a.2)

/-- Adaptive pair budgets from the disjoint tuple test for any
measurable bounded nonnegative kernel. -/
theorem coef_pair_budget {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (U : α→α→ℝ) (M m : ℝ) (hM : 0≤M) (hm : 0≤m)
    (hUm : Measurable (Function.uncurry U)) (hUb : ∀ x y,0≤U x y ∧ U x y≤M)
    (hmean : ∀ x,∫ y,U x y ∂μ≤m) (N n : ℕ) (hn : 1≤n) :
    ∃ G : Set (Fin N→α),MeasurableSet G ∧
      (Measure.pi fun _ : Fin N=>μ) Gᶜ≤ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ w∈G,FutureTupleBudget coefPairSupport (fun a=>coefPairValue U a w) ((N:ℝ)^2*m) n 2 := by
  classical
  let P := Measure.pi fun _ : Fin N=>μ
  let V := coefPairValue (N:=N) U
  have hV (a : Fin N×Fin N) (Z : Fin N→α) : 0≤V a Z ∧ V a Z≤M := by
    unfold V coefPairValue
    split
    · exact ⟨le_rfl,hM⟩
    · exact hUb _ _
  have hVm (a : Fin N×Fin N) : Measurable (V a) := by
    unfold V coefPairValue
    split
    · exact measurable_const
    · exact hUm.comp (show Measurable (fun Z : Fin N→α=>(Z a.1,Z a.2)) from (measurable_pi_apply a.1).prodMk (measurable_pi_apply a.2))
  have hDep (a : Fin N×Fin N) (w w' : Fin N→α) (he : ∀ i∈coefPairSupport a,w i=w' i) :
      V a w=V a w' := by
    have h1 := he a.1 (by simp [coefPairSupport])
    have h2 := he a.2 (by simp [coefPairSupport])
    simp only [V,coefPairValue,h1,h2]
  have hcard (a : Fin N×Fin N) : (coefPairSupport a).card≤2 := by
    unfold coefPairSupport
    calc
      _ ≤ ({a.2} : Finset (Fin N)).card+1 := card_insert_le _ _
      _ = _ := by simp
  obtain ⟨G,hGm,hGp,hG⟩ := RepulsiveChaos.disjoint_tuple_test μ (d:=2) (n:=n) (by norm_num) hn
    coefPairSupport hcard V hVm (fun a Z=>(hV a Z).1)
    (fun a=>visit_integrable_bounded P _ (hVm a) _ (hV a)) hDep
  have hI (a : Fin N×Fin N) : (∫ w,V a w ∂P)≤m := by
    by_cases he : a.1=a.2
    · simpa [V,coefPairValue,he] using hm
    · simpa only [V,coefPairValue,if_neg he,P] using future_tuple_pair μ a.1 a.2 he U M m hM hm hUm hUb hmean
  have hE : (∑ a,∫ w,V a w ∂P)≤(N:ℝ)^2*m := by
    calc
      _ ≤ ∑ _ : Fin N×Fin N,m := sum_le_sum (fun a _=>hI a)
      _ = _ := by simp [Fintype.card_prod,pow_two,mul_assoc]
  refine ⟨G,hGm,hGp,?_⟩
  intro w hw c hc J hJ hrow
  exact (hG w hw c hc J hJ hrow).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hE (by positivity)) _)

end ChaosF.Proofs
