module
public import ChaosF.Section4.Proofs.ContactWorkSplit
public import ChaosF.Section4.Proofs.ContactBalance

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Filter Classical
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

theorem contact_window_integral (f : ℝ → ℝ) {s t tf : ℝ}
    (hs : 0≤s) (hst : s≤t) (ht : t≤tf) :
    ∫ u in (0:ℝ)..tf,(Ico s t).indicator f u = ∫ u in s..t,f u := by
  rw [intervalIntegral.integral_of_le (hs.trans (hst.trans ht)),setIntegral_indicator measurableSet_Ico,
    intervalIntegral.integral_of_le hst]
  apply setIntegral_congr_set
  filter_upwards [Ico_ae_eq_Ioc (μ:=volume) (a:=s) (b:=t)] with u hu
  change (u∈Ioc 0 tf ∧ u∈Ico s t) ↔ u∈Ioc s t
  have hu' : u∈Ico s t ↔ u∈Ioc s t := hu
  rw [hu']
  exact ⟨fun h=>h.2,fun h=>⟨⟨hs.trans_lt h.1,h.2.trans ht⟩,h⟩⟩

theorem contact_window_integrable (f : ℝ → ℝ) {s t tf : ℝ}
    (htf : 0≤tf) (hf : ContinuousOn f (Icc 0 tf)) :
    IntervalIntegrable ((Ico s t).indicator f) volume 0 tf := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htf]
  exact ((hf.integrableOn_Icc).mono_set Ioc_subset_Icc_self).indicator measurableSet_Ico

theorem contact_Ag_sum {ι : Type*} (A : Finset ι) (F : ι → ℝ × Phase → ℝ)
    (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j)) (u : ℝ) (x v : Pos) :
    Work.Ag (fun u z => ∑ j∈A,F j (u,z)) u x v =
      ∑ j∈A,Work.Ag (fun u z => F j (u,z)) u x v := by
  unfold Work.Ag
  have hsm (j : ι) : ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => F j (u,(x,v))) :=
    (hF j).comp (show ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => (u,(x,v))) by fun_prop)
  exact fderiv_fun_sum (fun j hj => ((hsm j).differentiable (by simp)).differentiableAt)

theorem contact_Ag_gated {ι : Type*} [Fintype ι] (s t : ι → ℝ) (F : ι → ℝ × Phase → ℝ)
    (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j)) (u : ℝ) (x v d : Pos) :
    Work.Ag (contact_test s t F) u x v d =
      ∑ j : ι, (Ico (s j) (t j)).indicator
        (fun a => Work.Ag (fun a z => F j (a,z)) a x v d) u := by
  classical
  have he : Work.Ag (contact_test s t F) u x v =
      ∑ j ∈ contactRight s t u, Work.Ag (fun u z => F j (u,z)) u x v := by
    have h := contact_Ag_sum (contactRight s t u) F hF u x v
    unfold Work.Ag at *
    exact h
  rw [he]
  simp [contactRight,Finset.sum_filter,Set.indicator,mem_Ico]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : s j≤u ∧ u<t j <;> simp [h]

/-- The total difference of contact values, including repeated physical
labels and simultaneous gates, is exactly the full acceleration work. -/
theorem contact_window_balance {ι κ : Type*} [Fintype ι] (U : Finset κ)
    (s t : ι → ℝ) (y : ι → Pos) (γ : Pos → ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (r tf : ℝ) (X V A : κ → ℝ → Pos)
    (htf : 0≤tf) (hwin : ∀ j,0≤s j ∧ s j≤t j ∧ t j≤tf)
    (hX : ∀ i∈U,∀ w∈Icc 0 tf, HasDerivWithinAt (X i) (V i w) (Icc 0 tf) w)
    (hV : ∀ i∈U,∀ w∈Icc 0 tf, HasDerivWithinAt (V i) (A i w) (Icc 0 tf) w)
    (hA : ∀ i∈U,ContinuousOn (A i) (Icc 0 tf)) :
    (∑ j : ι, ∑ i∈U,contact_factor γ r (t j) (y j) (t j) (X i (t j),V i (t j))) -
    (∑ j : ι, ∑ i∈U,contact_factor γ r (t j) (y j) (s j) (X i (s j),V i (s j))) =
      ∫ u in (0:ℝ)..tf,∑ i∈U,Work.Ag
        (contact_test s t (fun j p => contact_factor γ r (t j) (y j) p.1 p.2))
        u (X i u) (V i u) (A i u) := by
  classical
  let F : ι → ℝ × Phase → ℝ := fun j p => contact_factor γ r (t j) (y j) p.1 p.2
  let W : ι → κ → ℝ → ℝ := fun j i u => Work.Ag (fun u z => F j (u,z)) u (X i u) (V i u) (A i u)
  have hF : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j) := fun j => contact_factor_smooth γ hγ r (t j) (y j)
  have hcont (j : ι) (i : κ) (hi : i∈U) : ContinuousOn (W j i) (Icc 0 tf) :=
    contact_Ag_along_continuous (F j) (hF j) (X i) (V i) (A i) _
      (fun w hw => (hX i hi w hw).continuousWithinAt)
      (fun w hw => (hV i hi w hw).continuousWithinAt) (hA i hi)
  have hint (j : ι) (i : κ) (hi : i∈U) :
      IntervalIntegrable ((Ico (s j) (t j)).indicator (W j i)) volume 0 tf :=
    contact_window_integrable _ htf (hcont j i hi)
  have hpoint (u : ℝ) (i : κ) :
      Work.Ag (contact_test s t F) u (X i u) (V i u) (A i u) =
        ∑ j : ι,(Ico (s j) (t j)).indicator (W j i) u := by
    rw [contact_Ag_gated s t F hF]
    apply Finset.sum_congr rfl
    intro j hj
    simp [W,Set.indicator]
  change (∑ j : ι, ∑ i∈U,F j (t j,(X i (t j),V i (t j)))) -
    (∑ j : ι, ∑ i∈U,F j (s j,(X i (s j),V i (s j)))) = _
  rw [← Finset.sum_sub_distrib]
  have hbalance (j : ι) : (∑ i∈U,F j (t j,(X i (t j),V i (t j)))) -
      (∑ i∈U,F j (s j,(X i (s j),V i (s j)))) =
        ∑ i∈U,∫ u in (0:ℝ)..tf,(Ico (s j) (t j)).indicator (W j i) u := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [contact_window_integral (W j i) (hwin j).1 (hwin j).2.1 (hwin j).2.2]
    exact contact_factor_ftc γ hγ (X i) (V i) (A i) r (t j) (s j) (t j) tf (y j)
      (hwin j).1 (hwin j).2.1 (hwin j).2.2 (hX i hi) (hV i hi) (hA i hi)
  simp_rw [hbalance]
  have hSum (j : ι) : IntervalIntegrable (fun u => ∑ i∈U,(Ico (s j) (t j)).indicator (W j i) u) volume 0 tf := by
    convert IntervalIntegrable.sum U (fun i hi => hint j i hi) using 1
    funext u
    simp
  have hInt := intervalIntegral.integral_finsetSum (s:=Finset.univ) (f:=fun j u =>
      ∑ i∈U,(Ico (s j) (t j)).indicator (W j i) u) (fun j _ => hSum j)
  calc
    _ = ∑ j : ι, ∫ u in (0:ℝ)..tf,∑ i∈U,(Ico (s j) (t j)).indicator (W j i) u := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (intervalIntegral.integral_finsetSum (fun i hi => hint j i hi)).symm
    _ = ∫ u in (0:ℝ)..tf,∑ j : ι,∑ i∈U,(Ico (s j) (t j)).indicator (W j i) u := hInt.symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u hu
      change (∑ j : ι,∑ i∈U,(Ico (s j) (t j)).indicator (W j i) u) = _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      exact (hpoint u i).symm

end ChaosF.Proofs
