module
public import RepulsiveChaos.Step.Rest.RelativeAssembly

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Each canonical internal edge has its two distinct endpoints in S. -/
theorem incident_sum_twice {N : ℕ} (s : PhysicalStep N) (S : Finset (Fin N)) (w : EdgeLabel N → ℝ) :
    (∑ i ∈ S, ∑ e ∈ (internalEdges s S).filter (fun e => e.1=i ∨ e.2=i),w e) =
      2*(∑ e ∈ internalEdges s S,w e) := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.sum_filter]
  have ⟨hi,hj,hij,_⟩ := internalEdges_mem s S he
  have hE : S.filter (fun i => e.1=i ∨ e.2=i) = {e.1,e.2} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro h
      rcases h.2 with h|h <;> simp [← h]
    · intro h
      rcases h with rfl|rfl
      · exact ⟨hi,Or.inl rfl⟩
      · exact ⟨hj,Or.inr rfl⟩
  rw [hE,Finset.sum_insert (by simpa using hij.ne),Finset.sum_singleton]
  ring

/-- Generic finite L² estimate from an L¹ edge budget and a uniform
incident-row bound. Cm≥0 is necessary even when S is empty. -/
theorem incident_square_bound {N : ℕ} (s : PhysicalStep N) (S : Finset (Fin N)) (w : EdgeLabel N → ℝ)
    (P Cm : ℝ) (hCm : 0 ≤ Cm) (hw : ∀ e ∈ internalEdges s S,0 ≤ w e)
    (hP : (∑ e ∈ internalEdges s S,w e) ≤ P)
    (hmax : ∀ i ∈ S,(∑ e ∈ (internalEdges s S).filter (fun e => e.1=i ∨ e.2=i),w e) ≤ Cm) :
    (∑ i ∈ S,(∑ e ∈ (internalEdges s S).filter (fun e => e.1=i ∨ e.2=i),w e)^2) ≤ 2*Cm*P := by
  let a := fun i : Fin N => ∑ e ∈ (internalEdges s S).filter (fun e => e.1=i ∨ e.2=i),w e
  have ha (i : Fin N) : 0 ≤ a i := Finset.sum_nonneg fun e he => hw e (Finset.mem_filter.mp he).1
  change (∑ i ∈ S,(a i)^2) ≤ _
  calc
    _ ≤ ∑ i ∈ S,Cm*a i := Finset.sum_le_sum fun i hi => by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hmax i hi) (ha i)
    _ = Cm*(∑ i ∈ S,a i) := by rw [Finset.mul_sum]
    _ = Cm*(2*(∑ e ∈ internalEdges s S,w e)) := by unfold a; rw [incident_sum_twice]
    _ ≤ Cm*(2*P) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP (by norm_num)) hCm
    _ = _ := by ring

/-- The part of relative comparison needed in CP. -/
def RelPairOutput {N : ℕ} (δ σ : ℝ) (χ : ℝ → ℝ) (s : PhysicalStep N) (S : Finset (Fin N)) (back : Bool) (C : ℝ) (K : ℕ) : Prop :=
  (∀ e ∈ internalEdges s S, relativeError s back e < 1/2) ∧
  ∀ F ∈ ({coreForce (coreRadius δ N) σ, radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4),
      nearForce χ δ σ N} : Set (Pos → Pos)),
    (∀ e ∈ internalEdges s S, IntegrableOn (fun t => charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
        F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖) (Icc s.a s.b) volume) ∧
    (∑ e ∈ internalEdges s S, ∫ t in Icc s.a s.b, charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
        F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖) ≤ C*logScale N^K*spacingD N

/-- CP5 with the necessary nonnegative row-bound premise. -/
theorem internal_L2 {N : ℕ} (δ σ : ℝ) (χ : ℝ → ℝ) (s : PhysicalStep N) (S : Finset (Fin N)) (back : Bool) (C : ℝ) (K : ℕ)
    (hRP : RelPairOutput δ σ χ s S back C K) (hC : 0 ≤ C) (Cm : ℝ) (hCm : 0 ≤ Cm) (hmax : ∀ i ∈ S,
      (∑ e ∈ (internalEdges s S).filter (fun e => e.1 = i ∨ e.2 = i), ∫ t in Icc s.a s.b,
        charge N*‖radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4) ((physical s t e.1).1-(physical s t e.2).1)-
          radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4) ((refStep s back t e.1).1-(refStep s back t e.2).1)‖) ≤ Cm) :
    (∑ i ∈ S, (∑ e ∈ (internalEdges s S).filter (fun e => e.1 = i ∨ e.2 = i), ∫ t in Icc s.a s.b,
        charge N*‖radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4) ((physical s t e.1).1-(physical s t e.2).1)-
          radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4) ((refStep s back t e.1).1-(refStep s back t e.2).1)‖)^2) ≤
      2*Cm*C*logScale N^K*spacingD N := by
  let F := radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4)
  let w := fun e : EdgeLabel N => ∫ t in Icc s.a s.b,charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
    F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖
  have hw (e : EdgeLabel N) : 0 ≤ w e := integral_nonneg fun _ => mul_nonneg (by unfold charge; positivity) (norm_nonneg _)
  have hF : F ∈ ({coreForce (coreRadius δ N) σ,F,nearForce χ δ σ N} : Set (Pos → Pos)) := by simp
  have hP := (hRP.2 F hF).2
  change (∑ e ∈ internalEdges s S,w e) ≤ _ at hP
  exact (incident_square_bound s S w _ Cm hCm (fun e _ => hw e) hP hmax).trans_eq (by ring)

end RepulsiveChaos.StepRest
