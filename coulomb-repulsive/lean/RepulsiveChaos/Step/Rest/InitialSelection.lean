module
public import RepulsiveChaos.Step.Rest.SizeRemoval
public import RepulsiveChaos.Step.Rest.SpeedTail
public import RepulsiveChaos.Step.Rest.ComponentFamily

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

theorem whole_nonlarge {N : ℕ} (s : PhysicalStep N) :
    WholeComponents (physical s) s.a s.b (stepSide s.tuning N) (Finset.univ\largeLabels s.tuning (physical s) s.a s.b) := by
  intro i hi j hij
  have hi' := (Finset.mem_sdiff.mp hi).2
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  intro hj
  exact hi' (largeLabels_whole s.tuning (physical s) s.a s.b j hj i
    ((sameComponent_equiv (physical s) s.a s.b (stepSide s.tuning N)).symm hij))

theorem componentLabels_whole {N : ℕ} (s : PhysicalStep N) (i : Fin N) :
    WholeComponents (physical s) s.a s.b (stepSide s.tuning N)
      (componentLabels (physical s) s.a s.b (stepSide s.tuning N) i) := by
  intro j hj k hjk
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sameComponent_equiv _ _ _ _).trans (Finset.mem_filter.mp hj).2 hjk⟩

theorem nonlarge_size {N : ℕ} (s : PhysicalStep N) (i : Fin N)
    (hi : i∉largeLabels s.tuning (physical s) s.a s.b) :
    (componentSize (physical s) s.a s.b (stepSide s.tuning N) i:ℝ)≤s.tuning.sizeC*logScale N :=
  le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem componentLabels_nonempty_count {N : ℕ} (s : PhysicalStep N) (i : Fin N) :
    1≤(componentLabels (physical s) s.a s.b (stepSide s.tuning N) i).card :=
  Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sameComponent_equiv _ _ _ _).refl _⟩⟩

/-- Initial small, slow component list. -/
theorem small_slow_selection {N : ℕ} (s : PhysicalStep N) (hN : 2≤N) (ht : s.tuning.Valid)
    (CL CS C₃ : ℝ) (hCL : 0≤CL) (hCS : 0≤CS) (h₃ : 1≤C₃)
    (hLarge : ((largeLabels s.tuning (physical s) s.a s.b).card:ℝ)≤CL*likelihoodScale s.δ N)
    (hTail : speedTail (C₃*logScale N) (physical s s.a)+speedTail (C₃*logScale N) (physical s s.b)≤CS*likelihoodScale s.δ N) :
    ∃ S : Finset (Fin N), WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S ∧
      Disjoint S (largeLabels s.tuning (physical s) s.a s.b) ∧
      ((N-S.card:ℕ):ℝ)≤(CL+s.tuning.sizeC*CS)*logScale N*likelihoodScale s.δ N ∧
      (∀ i∈S, ‖(physical s s.a i).2‖≤C₃*logScale N ∧ ‖(physical s s.b i).2‖≤C₃*logScale N) := by
  let S₀ := Finset.univ\largeLabels s.tuning (physical s) s.a s.b
  let R := Finset.univ.filter (fun i : Fin N => C₃*logScale N<‖(physical s s.a i).2‖ ∨ C₃*logScale N<‖(physical s s.b i).2‖)
  have hL := step_logScale_one_le hN
  have hL0 : 0≤logScale N := by linarith
  have hp : 0≤likelihoodScale s.δ N := by unfold likelihoodScale;positivity
  have hR : (R.card:ℝ)≤CS*likelihoodScale s.δ N :=
    (speedTail_count _ (one_le_mul_of_one_le_of_one_le h₃ hL) (physical s s.a) (physical s s.b)).trans hTail
  have hsize (i : Fin N) (hi : i∈S₀) := nonlarge_size s i (Finset.mem_sdiff.mp hi).2
  obtain ⟨S,hsub,hdis,hwhole,hcount⟩ := remove_components_by_size s S₀ R s.tuning.sizeC 0
    (whole_nonlarge s) hsize (mul_nonneg ht.2.2.2.2.le hL0)
  refine ⟨S,hwhole,?_,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun i hi hlarge => (Finset.mem_sdiff.mp (hsub hi)).2 hlarge
  · have hS₀ : N-S₀.card=(largeLabels s.tuning (physical s) s.a s.b).card := by
      unfold S₀
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
      have hh : (largeLabels s.tuning (physical s) s.a s.b).card≤N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
      omega
    have hs₀ : S₀.card≤N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
    have he : N-S.card=(N-S₀.card)+(S₀.card-S.card) := by have := Finset.card_le_card hsub;omega
    rw [he,Nat.cast_add,hS₀]
    exact (add_le_add hLarge (hcount.trans (mul_le_mul_of_nonneg_left hR (mul_nonneg ht.2.2.2.2.le hL0)))).trans (by nlinarith [mul_le_mul_of_nonneg_left hL (mul_nonneg hCL hp)])
  · intro i hi
    have hnot : i∉R := fun hir => Finset.disjoint_left.mp hdis hi hir
    exact ⟨le_of_not_gt fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl h⟩),
      le_of_not_gt fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr h⟩)⟩

/-- Endpoint speeds of any omitted list are paid by the whole-law weighted
speed tail plus the ordinary logarithmic threshold. -/
theorem omitted_speed_sum {N : ℕ} (R : Finset (Fin N)) (Z : Config N) (c : ℝ) (hc : 0≤c) :
    (∑ j∈R,‖(Z j).2‖)≤(R.card:ℝ)*c+speedTail c Z := by
  have h (j : Fin N) : ‖(Z j).2‖≤c+(if c<‖(Z j).2‖ then ‖(Z j).2‖ else 0) := by
    split_ifs with h
    · linarith
    · exact (le_of_not_gt h).trans_eq (add_zero _).symm
  calc
    _ ≤ ∑ j∈R,(c+(if c<‖(Z j).2‖ then ‖(Z j).2‖ else 0)) := Finset.sum_le_sum fun j _ => h j
    _ = (R.card:ℝ)*c+∑ j∈R,(if c<‖(Z j).2‖ then ‖(Z j).2‖ else 0) := by simp [Finset.sum_add_distrib,nsmul_eq_mul]
    _ ≤ _ := add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => by split_ifs;exact norm_nonneg _;exact le_rfl) _

end RepulsiveChaos.StepRest
