module

public import ChaosF.Section7.Proofs.ArrHatDefs

/-! # Summing the simultaneous fixed choices of translated rows -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set MeasureTheory Classical
open scoped ENNReal

theorem arr_hat_branches {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) (E : Set Ω) (A : ι → Bool → Ω → Prop) (Q : ι → Prop)
    (C : ℝ≥0∞)
    (hE : ∀ ω ∈ E, ∀ e, A e false ω ∨ (Q e ∧ A e true ω))
    (hA : ∀ b : ι → Bool, (∀ e, b e = true → Q e) → μ {ω | ∀ e, A e (b e) ω} ≤ C^Fintype.card ι) :
    μ E ≤ (2*C)^Fintype.card ι := by
  let U (b : ι → Bool) := {ω | (∀ e, b e = true → Q e) ∧ ∀ e, A e (b e) ω}
  have hsub : E ⊆ ⋃ b, U b := by
    intro ω hω
    refine mem_iUnion.mpr ⟨fun e => if A e false ω then false else true, ?_, ?_⟩
    · intro e he
      have he' : ¬ A e false ω := by intro h; simp [h] at he
      exact ((hE ω hω e).resolve_left he').1
    · intro e
      change A e (if A e false ω then false else true) ω
      split_ifs with h
      · exact h
      · exact ((hE ω hω e).resolve_left h).2
  have hu (b : ι → Bool) : μ (U b) ≤ C^Fintype.card ι := by
    by_cases hb : ∀ e, b e = true → Q e
    · exact (measure_mono (show U b ⊆ {ω | ∀ e, A e (b e) ω} from fun _ hx => hx.2)).trans (hA b hb)
    · simp only [U,hb,false_and,ofPred_false,measure_empty,zero_le]
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le μ U).trans
    ((Finset.sum_le_sum fun b _ => hu b).trans_eq ?_))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]

end ChaosF.Proofs
