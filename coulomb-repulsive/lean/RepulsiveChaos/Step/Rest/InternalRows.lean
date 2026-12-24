module
public import RepulsiveChaos.Step.Rest.Incident
public import RepulsiveChaos.Step.Rest.RowL2

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Bound a row of antisymmetric internal vectors by its canonical incident
edges. This is used for both the forces and their actual/ref differences. -/
theorem incident_row_norm {N : ℕ} (s : PhysicalStep N) (S : Finset (Fin N))
    (hS : WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S)
    (A : Fin N → Fin N → Pos) (hodd : ∀ i j,A j i=-A i j)
    (i : Fin N) (hi : i ∈ S)
    (hzero : ∀ j,¬sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j → A i j=0) :
    ‖∑ j ∈ Finset.univ.filter (fun j => j ≠ i),A i j‖ ≤
      ∑ e ∈ (internalEdges s S).filter (fun e => e.1=i ∨ e.2=i),‖A e.1 e.2‖ := by
  let J := (Finset.univ.filter (fun j => j ≠ i)).filter (fun j => sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j)
  have heq : (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),A i j) = ∑ j ∈ J,A i j := by
    unfold J
    rw [Finset.sum_filter (s:=Finset.univ.filter (fun j : Fin N => j ≠ i))]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs with h
    · rfl
    · exact hzero j h
  have hnorm (j : Fin N) : ‖A i j‖=‖A (sortedEdge i j).1 (sortedEdge i j).2‖ := by
    unfold sortedEdge
    split_ifs
    · rfl
    · rw [hodd i j,norm_neg]
  rw [heq]
  calc
    _ ≤ ∑ j ∈ J,‖A i j‖ := norm_sum_le _ _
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

noncomputable def smallInternalRow {N : ℕ} (χ : ℝ → ℝ) (δ σ : ℝ) (s : PhysicalStep N)
    (Y : ℝ → Config N) (t : ℝ) (i : Fin N) : Pos :=
    ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),charge N • radialForce χ (coreForce (coreRadius δ N) σ)
      (stepSide s.tuning N/4) ((Y t i).1-(Y t j).1)

theorem small_radial_odd (χ : ℝ → ℝ) (ε σ d : ℝ) (x : Pos) :
    radialForce χ (coreForce ε σ) (d/4) (-x) = -radialForce χ (coreForce ε σ) (d/4) x := by
  unfold radialForce
  rw [norm_neg,coreForce_odd_proof,smul_neg]

theorem internal_row_support {N : ℕ} (T pad C c Cgeom : ℝ) (Kgeom : ℕ) (s : PhysicalStep N) (hs : s.Valid T pad C c)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (δ σ : ℝ) (S : Finset (Fin N))
    (hS : GeometricStepOutput s S Cgeom Kgeom) (back : Bool) (Y : ℝ → Config N)
    (hY : Y ∈ ({physical s,refStep s back} : Set (ℝ → Config N))) (t : ℝ) (ht : t ∈ Icc s.a s.b)
    (i : Fin N) (hi : i ∈ S) (j : Fin N)
    (hne : ¬sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j) :
    radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4) ((Y t i).1-(Y t j).1) = 0 := by
  have hN := hs.1
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hD : 0 < spacingD N := by unfold spacingD; positivity
  have hside : 0 < stepSide s.tuning N := by unfold stepSide; exact mul_pos hs.2.2.2.2.2.1.1 hD
  have hne' : j ≠ i := by
    intro he
    subst j
    exact hne ((sameComponent_equiv _ _ _ _).refl i)
  apply small_radial_zero χ hχ δ σ _ hside
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hY
  rcases hY with rfl|rfl
  · have hγ : ContinuousOn (physical s) (Icc s.a s.b) := (particleFlow_cont_all s.δ s.σ s.initial).continuousOn
    have hh := (component_geometry (physical s) s.a s.b (stepSide s.tuning N) (ht.1.trans ht.2) hside hγ).2.2.2.1 i j hne t ht
    linarith
  · by_contra! hh
    exact hne (hS.2.2.2.2.1 back i hi j hne' ⟨t,ht,hh⟩)

theorem smallInternalRow_continuousOn {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Y : ℝ → Config N)
    (hY : ContinuousOn Y (Icc s.a s.b)) (i : Fin N) :
    ContinuousOn (fun t => smallInternalRow χ s.δ s.σ s Y t i) (Icc s.a s.b) := by
  have h1 := exterior_split s.δ s.σ χ hχ (N:=N) (stepSide s.tuning N) s.f
  have he (t : ℝ) : smallInternalRow χ s.δ s.σ s Y t i =
      (∑ j, forceRow s.δ s.σ s.f t (Y t) i j)-exteriorStepRow χ s.δ s.σ (stepSide s.tuning N) s.f t (Y t) Finset.univ i := by
    rw [h1 t (Y t) i]
    unfold smallInternalRow
    abel
  simp_rw [he]
  exact (continuousOn_finsetSum _ fun j _ => step_forceRow_continuousOn T pad C c s hs Y hY i j).sub
    (step_exterior_row_continuousOn T pad C c s hs χ hχ Y hY i)

end RepulsiveChaos.StepRest
