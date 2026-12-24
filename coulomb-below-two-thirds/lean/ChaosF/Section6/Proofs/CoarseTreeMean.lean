module
public import ChaosF.Level1.Proofs.TreeMean

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical
open scoped ENNReal

/-- Ordered connected witness, with a parent among earlier indices. -/
def coarseTreeEvent {α : Type*} (E : α → α → Prop) (m : ℕ) : Set (Fin (m+1) → α) :=
  {Z | ∃ p : Fin m → Fin (m+1), (∀ i, (p i).val < i.val+1) ∧ ∀ i, E (Z (p i)) (Z i.succ)}

theorem coarseTree_mean {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (E : α → α → Prop) (hE : MeasurableSet {p : α × α | E p.1 p.2})
    (ρ : ℝ≥0∞) (hρ : ∀ x, μ {y | E x y} ≤ ρ) (m : ℕ) :
    (Measure.pi fun _ : Fin (m+1) => μ) (coarseTreeEvent E m) ≤ (m+1 : ℝ≥0∞)^m * ρ^m := by
  classical
  let θ : α → α → ℝ≥0∞ := fun x y => if E x y then 1 else 0
  have hθ : Measurable (Function.uncurry θ) := by
    change Measurable (fun p : α × α => if E p.1 p.2 then (1 : ℝ≥0∞) else 0)
    exact measurable_const.indicator hE
  have hmean (x : α) : ∫⁻ y, θ x y ∂μ ≤ ρ := by
    have hm : MeasurableSet {y | E x y} := (measurable_const.prodMk measurable_id) hE
    have he : θ x = ({y | E x y}).indicator (1 : α → ℝ≥0∞) := by funext y; by_cases h : E x y <;> simp [θ,h]
    rw [he,lintegral_indicator_one hm]
    exact hρ x
  let A := fun p : Fin m → Fin (m+1) => {Z : Fin (m+1) → α | (∀ i, (p i).val < i.val+1) ∧ ∀ i, E (Z (p i)) (Z i.succ)}
  have hA (p : Fin m → Fin (m+1)) : (Measure.pi fun _ : Fin (m+1) => μ) (A p) ≤ ρ^m := by
    by_cases hp : ∀ i, (p i).val < i.val+1
    · have hM : MeasurableSet (A p) := by
        have he : A p = ⋂ i : Fin m, (fun Z : Fin (m+1) → α => (Z (p i),Z i.succ)) ⁻¹' {v : α × α | E v.1 v.2} := by
          ext Z
          simp only [A,mem_setOf_eq,mem_iInter,mem_preimage]
          exact ⟨fun h => h.2,fun h => ⟨hp,h⟩⟩
        rw [he]
        exact MeasurableSet.iInter fun i => ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) hE
      rw [←lintegral_indicator_one hM]
      refine (lintegral_mono (g := fun Z => ∏ i : Fin m, θ (Z (p i)) (Z i.succ)) ?_).trans ?_
      · intro Z
        by_cases hZ : Z ∈ A p
        · have h := hZ.2
          simp [Set.indicator_of_mem hZ,θ,h]
        · simp [Set.indicator_of_notMem hZ]
      · simpa using tree_mean_bound_proof μ p hp (fun _ => θ) (fun _ => hθ) (fun _ => ρ) (fun _ x => hmean x)
    · have he : A p = ∅ := by ext Z; simp only [A,mem_setOf_eq,mem_iInter,mem_preimage,hp,forall_const,true_and,false_and,mem_empty_iff_false]
      rw [he,measure_empty]
      exact zero_le
  have he : coarseTreeEvent E m = ⋃ p, A p := by ext Z; simp [coarseTreeEvent,A]
  rw [he]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc
    _ ≤ ∑ _p : Fin m → Fin (m+1), ρ^m := Finset.sum_le_sum fun p _ => hA p
    _ = _ := by simp [Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow]
end ChaosF.Proofs
