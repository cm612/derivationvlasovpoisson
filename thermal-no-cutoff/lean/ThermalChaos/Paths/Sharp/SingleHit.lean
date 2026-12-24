module
public import ThermalChaos.Paths.Sharp.LocalDensity
public import ThermalChaos.Paths.Force.VarianceProduct

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem separated_mass_lower {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (f : α→E) (u : E) (U V : Set α) (hU : MeasurableSet U)
    (hV : MeasurableSet V) (d : ℝ) (hd : 0<d) (p : ℝ≥0∞)
    (hμU : p≤μ U) (hμV : p≤μ V) (hsep : ∀ x∈U,∀ y∈V,d≤‖f x-f y‖) :
    ENNReal.ofReal (d/2)*p≤∫⁻ x in U∪V,ENNReal.ofReal ‖u+f x‖ ∂μ := by
  have hLower : (∀ x∈U,d/2≤‖u+f x‖) ∨ (∀ y∈V,d/2≤‖u+f y‖) := by
    by_cases h : ∀ x∈U,d/2≤‖u+f x‖
    · exact Or.inl h
    · right
      push_neg at h
      obtain ⟨x,hx,hx'⟩ := h
      intro y hy
      have hh : ‖f x-f y‖≤‖u+f x‖+‖u+f y‖ := by
        have he : f x-f y = (u+f x)-(u+f y) := by abel
        rw [he]
        exact norm_sub_le _ _
      linarith [hsep x hx y hy]
  rcases hLower with h|h
  · calc
      _≤ENNReal.ofReal (d/2)*μ U := by gcongr
      _=∫⁻ _x in U,ENNReal.ofReal (d/2) ∂μ := by rw [lintegral_const,Measure.restrict_apply_univ]
      _≤∫⁻ x in U,ENNReal.ofReal ‖u+f x‖ ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hU] with x hx
        exact ENNReal.ofReal_le_ofReal (h x hx)
      _≤_ := lintegral_mono' (Measure.restrict_mono subset_union_left le_rfl) le_rfl
  · calc
      _≤ENNReal.ofReal (d/2)*μ V := by gcongr
      _=∫⁻ _x in V,ENNReal.ofReal (d/2) ∂μ := by rw [lintegral_const,Measure.restrict_apply_univ]
      _≤∫⁻ x in V,ENNReal.ofReal ‖u+f x‖ ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hV] with x hx
        exact ENNReal.ofReal_le_ofReal (h x hx)
      _≤_ := lintegral_mono' (Measure.restrict_mono subset_union_right le_rfl) le_rfl

theorem iid_single_hit_lower {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) (f : α→E) (hf : Measurable f)
    (u : E) (U V : Set α) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (d : ℝ) (hd : 0<d) (p : ℝ≥0∞)
    (hμU : p≤μ U) (hμV : p≤μ V) (hsep : ∀ x∈U,∀ y∈V,d≤‖f x-f y‖) :
    (n:ℝ≥0∞)*(ENNReal.ofReal (d/2)*p)*(μ (U∪V)ᶜ)^(n-1)≤
      ∫⁻ X,ENNReal.ofReal ‖u+∑ j : Fin n,f (X j)‖ ∂(Measure.pi fun _ : Fin n=>μ) := by
  classical
  cases n with
  | zero => simp
  | succ n =>
    let S := U∪V
    have hS : MeasurableSet S := hU.union hV
    let πN := Measure.pi (fun _ : Fin (n+1)=>μ)
    let F := fun X : Fin (n+1)→α=>ENNReal.ofReal ‖u+∑ j,f (X j)‖
    have hFm : Measurable F := ((Finset.measurable_sum _ fun j _=>hf.comp (measurable_pi_apply j)).const_add _).norm.ennreal_ofReal
    let A := fun i : Fin (n+1)=>{X : Fin (n+1)→α|X i∈S ∧ ∀ j≠i,X j∉S}
    have hAm (i : Fin (n+1)) : MeasurableSet (A i) := by
      have he : A i= (fun X : Fin (n+1)→α=>X i) ⁻¹' S∩⋂ j : Fin (n+1),⋂ _h : j≠i,(fun X : Fin (n+1)→α=>X j) ⁻¹' Sᶜ := by ext X;simp [A]
      rw [he]
      exact (measurable_pi_apply i hS).inter (MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>measurable_pi_apply j hS.compl)
    have hdis : Pairwise (fun i j=>Disjoint (A i) (A j)) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro X hi hj
      exact hi.2 j hij.symm hj.1
    have hsingle (i : Fin (n+1)) : ENNReal.ofReal (d/2)*p*(μ Sᶜ)^n≤∫⁻ X in A i,F X ∂πN := by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>α) i
      let ν := Measure.pi (fun _ : Fin n=>μ)
      let B := {Y : Fin n→α|∀ j,Y j∉S}
      have hB : MeasurableSet B := by
        have he : B=⋂ j : Fin n,(fun Y : Fin n→α=>Y j) ⁻¹' Sᶜ := by ext Y;simp [B]
        rw [he];exact MeasurableSet.iInter fun j=>measurable_pi_apply j hS.compl
      have hmp : MeasurePreserving e πN (μ.prod ν) := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>μ) i
      have he (x : α) (Y : Fin n→α) : e.symm (x,Y)∈A i↔x∈S∧Y∈B := by
        have h0 : e.symm (x,Y) i=x := by simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
        have hj (j : Fin n) : e.symm (x,Y) (i.succAbove j)=Y j := by simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
        change e.symm (x,Y) i∈S ∧ (∀ j≠i,e.symm (x,Y) j∉S) ↔ _
        rw [h0]
        constructor
        · rintro ⟨hx,hy⟩;exact ⟨hx,fun j=>by simpa only [hj] using hy (i.succAbove j) (Fin.succAbove_ne _ _)⟩
        · rintro ⟨hx,hy⟩
          refine ⟨hx,?_⟩
          intro j hj'
          obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj'
          rw [hj];exact hy l
      have hform (x : α) (Y : Fin n→α) : F (e.symm (x,Y))=ENNReal.ofReal ‖(u+∑ j,f (Y j))+f x‖ := by
        unfold F
        rw [Fin.sum_univ_succAbove _ i]
        simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,add_comm,add_left_comm,add_assoc]
      have hm : Measurable (fun z=>(A i).indicator F (e.symm z)) := (hFm.indicator (hAm i)).comp e.symm.measurable
      rw [←lintegral_indicator (hAm i),←(hmp.symm e).lintegral_comp' (hFm.indicator (hAm i)).aemeasurable,
        lintegral_prod_symm _ hm.aemeasurable]
      have hpoint (Y : Fin n→α) : B.indicator (fun _=>ENNReal.ofReal (d/2)*p) Y≤
        ∫⁻ x,(A i).indicator F (e.symm (x,Y)) ∂μ := by
        by_cases hY : Y∈B
        · rw [indicator_of_mem hY]
          have hfun (x : α) : (A i).indicator F (e.symm (x,Y))=
            S.indicator (fun x=>ENNReal.ofReal ‖(u+∑ j,f (Y j))+f x‖) x := by
            by_cases hx : x∈S
            · rw [indicator_of_mem ((he x Y).mpr ⟨hx,hY⟩),indicator_of_mem hx,hform]
            · rw [indicator_of_notMem (fun hh=>hx ((he x Y).mp hh).1),indicator_of_notMem hx]
          simp_rw [hfun]
          rw [lintegral_indicator hS]
          exact separated_mass_lower μ f _ U V hU hV d hd p hμU hμV hsep
        · rw [indicator_of_notMem hY];exact zero_le
      calc
        _=∫⁻ Y,B.indicator (fun _=>ENNReal.ofReal (d/2)*p) Y ∂ν := by
          rw [lintegral_indicator_const hB]
          have heB : B=Set.pi univ (fun _ : Fin n=>Sᶜ) := by ext Y;simp [B]
          rw [heB,Measure.pi_pi]
          simp [Finset.prod_const]
        _≤_ := lintegral_mono hpoint
    calc
      _=∑ _i : Fin (n+1),ENNReal.ofReal (d/2)*p*(μ Sᶜ)^n := by simp [S,Finset.sum_const,nsmul_eq_mul,mul_assoc]
      _≤∑ i : Fin (n+1),∫⁻ X in A i,F X ∂πN := Finset.sum_le_sum fun i _=>hsingle i
      _=∫⁻ X in ⋃ i,A i,F X ∂πN := by rw [lintegral_iUnion hAm hdis,tsum_fintype]
      _≤_ := lintegral_mono' Measure.restrict_le_self le_rfl

end ThermalChaos.PathsProofs
