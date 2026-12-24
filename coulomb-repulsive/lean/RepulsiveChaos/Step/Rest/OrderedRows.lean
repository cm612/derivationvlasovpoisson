module
public import RepulsiveChaos.Step.Rest.InternalRows
public import RepulsiveChaos.Step.Rest.RowColumn

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Nonnegative row sum (rather than norm of the sum) bounded by canonical
incident edges, for antisymmetric vectors with no intercomponent entries. -/
theorem ordered_incident_row {N : ℕ} (s : PhysicalStep N) (S : Finset (Fin N))
    (hS : WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S)
    (A : Fin N → Fin N → Pos) (hodd : ∀ i j,A j i=-A i j)
    (i : Fin N) (hi : i ∈ S)
    (hzero : ∀ j,¬sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j → A i j=0)
    (hdiag : A i i=0) :
    (∑ j ∈ S,‖A i j‖) ≤ ∑ e ∈ (internalEdges s S).filter (fun e => e.1=i ∨ e.2=i),‖A e.1 e.2‖ := by
  let J := (S.filter (fun j => j ≠ i)).filter (fun j => sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j)
  have heq₁ : (∑ j ∈ S,‖A i j‖) = ∑ j ∈ S.filter (fun j => j ≠ i),‖A i j‖ := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : j=i
    · subst j; simp [hdiag]
    · simp [h]
  have heq : (∑ j ∈ S.filter (fun j => j ≠ i),‖A i j‖) = ∑ j ∈ J,‖A i j‖ := by
    unfold J
    rw [Finset.sum_filter (s:=S.filter (fun j => j ≠ i))]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs with h
    · rfl
    · rw [hzero j h,norm_zero]
  have hnorm (j : Fin N) : ‖A i j‖=‖A (sortedEdge i j).1 (sortedEdge i j).2‖ := by
    unfold sortedEdge
    split_ifs
    · rfl
    · rw [hodd i j,norm_neg]
  rw [heq₁,heq]
  calc
    _ = ∑ j ∈ J,‖A (sortedEdge i j).1 (sortedEdge i j).2‖ := Finset.sum_congr rfl fun j _ => hnorm j
    _ = ∑ e ∈ J.image (sortedEdge i),‖A e.1 e.2‖ := by rw [Finset.sum_image (fun _ _ _ _ h => sortedEdge_injective i h)]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
        have hh := Finset.mem_filter.mp hj
        have hne := (Finset.mem_filter.mp hh.1).2
        refine Finset.mem_filter.mpr ⟨sortedEdge_mem s S i j hi (hS i hi j hh.2) hne.symm hh.2,?_⟩
        unfold sortedEdge
        split_ifs <;> simp
      · intro e _ _
        exact norm_nonneg _

/-- Symmetric nonnegative pair costs with endpoint weights can be grouped
into weighted rows. -/
theorem ordered_weighted_symm {ι : Type*} (S : Finset ι) (d : ι → ℝ) (g : ι → ι → ℝ)
    (hs : ∀ i j,g i j=g j i) :
    (∑ i ∈ S,∑ j ∈ S,(d i+d j)*g i j)=2*(∑ i ∈ S,d i*(∑ j ∈ S,g i j)) := by
  have he (i : ι) : (∑ j ∈ S,(d i+d j)*g i j)=d i*(∑ j ∈ S,g i j)+∑ j ∈ S,d j*g i j := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib,Finset.mul_sum]
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_comm (s:=S) (t:=S)]
  have hEq (j : ι) : (∑ i ∈ S,d j*g i j)=d j*(∑ i ∈ S,g j i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hs i j]
  simp_rw [hEq]
  ring

/-- A complete phase error is controlled by its scaled norm when D≤1. -/
theorem label_phase_error_le {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c)
    (back : Bool) (i : Fin N) (t : ℝ) (ht : t ∈ Icc s.a s.b) :
    ‖physical s t i-refStep s back t i‖ ≤ maxStepError s back i := by
  have hN := hs.1
  have hn : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hD : spacingD N ≤ 1 := by unfold spacingD; exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hD' := label_displacement_le T pad C c s hs back i t ht
  have hv := (norm_snd_le (scaledError s back t i)).trans ((scaled_error_extrema T pad C c s hs back i).2 ⟨t,ht,rfl⟩)
  rw [Prod.norm_def]
  exact max_le (hD'.trans (mul_le_of_le_one_left (maxStepError_nonneg T pad C c s hs back i) hD)) hv

end RepulsiveChaos.StepRest
