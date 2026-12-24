module
public import RepulsiveChaos.Step.Rest.ReferenceDwell
public import RepulsiveChaos.Step.Rest.ForceSecant

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Canonical unordered edge associated with two labels. -/
def sortedEdge {N : ℕ} (i j : Fin N) : EdgeLabel N :=
  if i<j then (i,j) else (j,i)

theorem sortedEdge_injective {N : ℕ} (i : Fin N) : Function.Injective (sortedEdge i) := by
  intro x y h
  unfold sortedEdge at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem sortedEdge_mem {N : ℕ} (s : PhysicalStep N) (S : Finset (Fin N))
    (i j : Fin N) (hi : i ∈ S)
    (hj : j ∈ S) (hne : i ≠ j)
    (hc : sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j) :
    sortedEdge i j ∈ internalEdges s S := by
  unfold sortedEdge internalEdges
  split_ifs with h
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,h,hc⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj,hi⟩,lt_of_le_of_ne (le_of_not_gt h) hne.symm,(sameComponent_equiv _ _ _ _).symm hc⟩

noncomputable def edgeForceNorm {N : ℕ} (s : PhysicalStep N) (t : ℝ) (e : EdgeLabel N) : ℝ :=
  charge N*‖coreForce (coreRadius s.δ N) s.σ ((physical s t e.1).1-(physical s t e.2).1)‖

theorem edgeForceNorm_sorted {N : ℕ} (s : PhysicalStep N) (t : ℝ) (i j : Fin N) :
    edgeForceNorm s t (sortedEdge i j) =
      ‖charge N • coreForce (coreRadius s.δ N) s.σ ((physical s t i).1-(physical s t j).1)‖ := by
  rw [norm_smul,Real.norm_of_nonneg (by unfold charge; positivity)]
  unfold edgeForceNorm sortedEdge
  split_ifs
  · rfl
  · rw [← neg_sub,coreForce_odd_proof,norm_neg]

/-- Internal/exterior row decomposition, with the diagonal omitted. -/
theorem force_sub_exterior {N : ℕ} (s : PhysicalStep N) (t : ℝ) (i : Fin N) :
    force s.δ s.σ (physical s t) i - exteriorAcceleration s t i =
      ∑ j ∈ (Finset.univ.erase i).filter (fun j => sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j),
        charge N • coreForce (coreRadius s.δ N) s.σ ((physical s t i).1-(physical s t j).1) := by
  unfold force CoulombCutoff.particleForce exteriorAcceleration charge
  rw [Finset.smul_sum]
  have he : (Finset.univ : Finset (Fin N)).filter (fun j => ¬ sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j) =
      (Finset.univ.erase i).filter (fun j => ¬ sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
    constructor
    · intro h
      have hne : j ≠ i := by
        intro he
        subst j
        exact h ((sameComponent_equiv _ _ _ _).refl i)
      exact ⟨⟨hne,trivial⟩,h⟩
    · intro h
      exact h.2
  rw [he]
  have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i)
    (fun j => sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j)
    (fun j => (N:ℝ)⁻¹ • coreForce (coreRadius s.δ N) s.σ ((physical s t i).1-(physical s t j).1))
  rw [← hsum]
  abel

/-- Bound one internal row by all canonical edges in its component. -/
theorem internal_force_row_le {N : ℕ} (s : PhysicalStep N) (S : Finset (Fin N))
    (hS : WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S)
    (t : ℝ) (e : EdgeLabel N) (i : Fin N) (hi : i ∈ S)
    (hcomp : sameComponent (physical s) s.a s.b (stepSide s.tuning N) e.1 i) :
    ‖force s.δ s.σ (physical s t) i - exteriorAcceleration s t i‖ ≤
      ∑ f ∈ (internalEdges s S).filter (edgesInSameComponent s e),edgeForceNorm s t f := by
  let J := (Finset.univ.erase i).filter (fun j => sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j)
  rw [force_sub_exterior]
  change ‖∑ j ∈ J,charge N • coreForce (coreRadius s.δ N) s.σ ((physical s t i).1-(physical s t j).1)‖ ≤ _
  calc
    _ ≤ ∑ j ∈ J,edgeForceNorm s t (sortedEdge i j) := by
      simp_rw [edgeForceNorm_sorted]
      exact norm_sum_le _ _
    _ = ∑ f ∈ J.image (sortedEdge i),edgeForceNorm s t f := by
      rw [Finset.sum_image (fun _ _ _ _ h => sortedEdge_injective i h)]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro f hf
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hf
        have hh := Finset.mem_filter.mp hj
        have hne := (Finset.mem_erase.mp hh.1).1
        refine Finset.mem_filter.mpr ⟨sortedEdge_mem s S i j hi (hS i hi j hh.2) hne.symm hh.2,?_⟩
        unfold edgesInSameComponent sortedEdge
        split_ifs
        · exact hcomp
        · exact (sameComponent_equiv _ _ _ _).trans hcomp hh.2
      · intro f _ _
        unfold edgeForceNorm charge
        positivity

/-- Relative physical acceleration: internal self plus other component
edges (each counted at most twice) and the already controlled exterior
relative acceleration. -/
theorem relative_force_split {N : ℕ} (s : PhysicalStep N) (S : Finset (Fin N))
    (hS : WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S)
    (t : ℝ) (e : EdgeLabel N) (he : e ∈ internalEdges s S) :
    ‖force s.δ s.σ (physical s t) e.1-force s.δ s.σ (physical s t) e.2‖ ≤
      2*edgeForceNorm s t e+
      2*(∑ f ∈ (internalEdges s S).filter (fun f => f ≠ e ∧ edgesInSameComponent s e f),edgeForceNorm s t f)+
      ‖exteriorAcceleration s t e.1-exteriorAcceleration s t e.2‖ := by
  have ⟨hi,hj,hij,hcomp⟩ := internalEdges_mem s S he
  let H := (internalEdges s S).filter (edgesInSameComponent s e)
  have heH : e ∈ H := Finset.mem_filter.mpr ⟨he,(sameComponent_equiv _ _ _ _).refl _⟩
  have hrowi := internal_force_row_le s S hS t e e.1 hi ((sameComponent_equiv _ _ _ _).refl _)
  have hrowj := internal_force_row_le s S hS t e e.2 hj hcomp
  have hsum : (∑ f ∈ H,edgeForceNorm s t f) = edgeForceNorm s t e +
      (∑ f ∈ (internalEdges s S).filter (fun f => f ≠ e ∧ edgesInSameComponent s e f),edgeForceNorm s t f) := by
    have hh : H.erase e = (internalEdges s S).filter (fun f => f ≠ e ∧ edgesInSameComponent s e f) := by
      ext f
      simp only [H,Finset.mem_erase,Finset.mem_filter]
      aesop
    rw [← hh,← Finset.add_sum_erase _ _ heH]
  have htriangle :
      ‖force s.δ s.σ (physical s t) e.1-force s.δ s.σ (physical s t) e.2‖ ≤
        ‖force s.δ s.σ (physical s t) e.1-exteriorAcceleration s t e.1‖+
        ‖force s.δ s.σ (physical s t) e.2-exteriorAcceleration s t e.2‖+
        ‖exteriorAcceleration s t e.1-exteriorAcceleration s t e.2‖ := by
    let A := force s.δ s.σ (physical s t) e.1-exteriorAcceleration s t e.1
    let B := force s.δ s.σ (physical s t) e.2-exteriorAcceleration s t e.2
    let G := exteriorAcceleration s t e.1-exteriorAcceleration s t e.2
    have hEq : force s.δ s.σ (physical s t) e.1-force s.δ s.σ (physical s t) e.2=A-B+G := by dsimp [A,B,G]; abel
    rw [hEq]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le A B) _)
  change _ ≤ _ at htriangle
  change _ ≤ ∑ f ∈ H,edgeForceNorm s t f at hrowi hrowj
  rw [hsum] at hrowi hrowj
  linarith

end RepulsiveChaos.StepRest
