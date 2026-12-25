module
public import ChaosF.Section5.Proofs.CoefPairBudget

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal

/-- Adaptive pair budget restricted to a root test. The unconditional
first moment gains precisely the root mass, independently of any
adaptive coefficients subsequently used in the tested array. -/
theorem current_root_pair_budget {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (U : α→α→ℝ) (M m : ℝ) (hM : 0≤M) (hm : 0≤m)
    (hUm : Measurable (Function.uncurry U)) (hUb : ∀ x y,0≤U x y ∧ U x y≤M)
    (hmean : ∀ x,∫ y,U x y ∂μ≤m) (Vroot : Set α) (hroot : MeasurableSet Vroot) (N n : ℕ) (hn : 1≤n) :
    ∃ G : Set (Fin N→α),MeasurableSet G ∧
      (Measure.pi fun _ : Fin N=>μ) Gᶜ≤ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ w∈G,FutureTupleBudget coefPairSupport (fun a=>coefPairValue (fun x y=>if x∈Vroot then U x y else 0) a w) ((N:ℝ)^2*(m*(μ Vroot).toReal)) n 2 := by
  classical
  let P := Measure.pi fun _ : Fin N=>μ
  let K := fun x y=>if x∈Vroot then U x y else 0
  have hKm : Measurable (Function.uncurry K) :=
    hUm.piecewise (measurable_fst hroot) measurable_const
  have hKb : ∀ x y,0≤K x y ∧ K x y≤M := by
    intro x y; unfold K; split <;> simp_all
  let V := coefPairValue (N:=N) K
  have hV (a : Fin N×Fin N) (Z : Fin N→α) : 0≤V a Z ∧ V a Z≤M := by
    unfold V coefPairValue
    split
    · exact ⟨le_rfl,hM⟩
    · exact hKb _ _
  have hVm (a : Fin N×Fin N) : Measurable (V a) := by
    unfold V coefPairValue
    split
    · exact measurable_const
    · exact hKm.comp (show Measurable (fun Z : Fin N→α=>(Z a.1,Z a.2)) from (measurable_pi_apply a.1).prodMk (measurable_pi_apply a.2))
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
  have hmass : 0≤m*(μ Vroot).toReal := by positivity
  have hI (a : Fin N×Fin N) : (∫ w,V a w ∂P)≤m*(μ Vroot).toReal := by
    by_cases he : a.1=a.2
    · simpa [V,coefPairValue,he] using hmass
    let g : α→ℝ := Vroot.indicator 1
    have hg : Measurable g := measurable_const.indicator hroot
    let F : (Fin N→α)→ℝ := fun Z=>g (Z a.1)
    have hF : Measurable F := hg.comp (measurable_pi_apply _)
    have hFb (Z : Fin N→α) : 0≤F Z ∧ F Z≤1 := by
      unfold F g
      by_cases h : Z a.1∈Vroot <;> simp [h]
    have hleaf := future_tuple_leaf μ a.1 a.2 he U M m hM hm hUm hUb hmean F 1 zero_le_one hF hFb
      (fun Z z=>by unfold F; rw [Function.update_of_ne he])
    have hEq (Z : Fin N→α) : V a Z=U (Z a.1) (Z a.2)*F Z := by
      unfold V coefPairValue K F g
      by_cases h : Z a.1∈Vroot <;> simp [he,h]
    have hGmean : ∫ Z,F Z ∂P=(μ Vroot).toReal := by
      have hpres := measurePreserving_eval (fun _ : Fin N=>μ) a.1
      have hi := integral_map (μ:=P) (φ:=Function.eval a.1) hpres.measurable.aemeasurable
        (f:=g) (by rw [show P.map (Function.eval a.1)=μ from hpres.map_eq]; exact hg.aestronglyMeasurable)
      rw [show P.map (Function.eval a.1)=μ from hpres.map_eq] at hi
      change ∫ Z,g (Z a.1) ∂P=_
      rw [←hi]
      simp [g,integral_indicator hroot,Measure.real]
    simp_rw [hEq]
    exact hleaf.trans_eq (by rw [hGmean])
  have hE : (∑ a,∫ w,V a w ∂P)≤(N:ℝ)^2*(m*(μ Vroot).toReal) := by
    calc
      _ ≤ ∑ _ : Fin N×Fin N,m*(μ Vroot).toReal := sum_le_sum (fun a _=>hI a)
      _ = _ := by simp [Fintype.card_prod,pow_two,mul_assoc]
  refine ⟨G,hGm,hGp,?_⟩
  intro w hw c hc J hJ hrow
  exact (hG w hw c hc J hJ hrow).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hE (by positivity)) _)

end ChaosF.Proofs
