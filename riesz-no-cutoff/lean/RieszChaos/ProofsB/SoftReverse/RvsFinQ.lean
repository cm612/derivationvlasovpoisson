module

public import RieszChaos.ProofsB.SoftReverse.RvsFinP

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

attribute [local instance] Classical.propDecidable

variable {Ω : Type} [MeasurableSpace Ω]

/-- Off-diagonal pair products under `μ^{⊗(m+1)}`: the expectation is `Q` for a matching pair and
zero otherwise. -/
lemma pi_pair_E {μ : Measure Ω} [IsProbabilityMeasure μ] {K : Ω → Ω → ℝ}
    (hKm : Measurable (fun p : Ω × Ω => K p.1 p.2)) (hKb : ∃ C : ℝ, ∀ z z' : Ω, |K z z'| ≤ C)
    (hKs : ∀ z w, K z w = K w z) (hcen : ∀ c : Ω, ∫ x : Ω, K x c ∂μ = 0)
    {m : ℕ} {i j k l : Fin (m + 1)} (hij : i ≠ j) (hkl : k ≠ l) :
    ∫ Z : Fin (m + 1) → Ω, K (Z i) (Z j) * K (Z k) (Z l) ∂(Measure.pi fun _ : Fin (m + 1) => μ) =
      if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then ∫ x : Ω, ∫ y : Ω, K x y ^ 2 ∂μ ∂μ else 0 := by
  have hs : ∀ (Z : Fin (m + 1) → Ω) (a b : Fin (m + 1)), K (Z a) (Z b) = K (Z b) (Z a) :=
    fun Z a b => hKs _ _
  by_cases hA : k = i ∧ l = j
  · rw [if_pos (Or.inl hA), hA.1, hA.2]
    have hsq : ∀ Z : Fin (m + 1) → Ω, K (Z i) (Z j) * K (Z i) (Z j) = K (Z i) (Z j) ^ 2 :=
      fun Z => (sq _).symm
    simp_rw [hsq]
    exact pi_pair_sq hKm hKb hij
  · by_cases hB : k = j ∧ l = i
    · rw [if_pos (Or.inr hB), hB.1, hB.2]
      have hsq : ∀ Z : Fin (m + 1) → Ω, K (Z i) (Z j) * K (Z i) (Z j) = K (Z i) (Z j) ^ 2 :=
        fun Z => (sq _).symm
      simp_rw [hs _ j i, hsq]
      exact pi_pair_sq hKm hKb hij
    · rw [if_neg (fun h => h.elim hA hB)]
      by_cases hki : k = i
      · have hlj : l ≠ j := fun h => hA ⟨hki, h⟩
        rw [hki]
        simp_rw [hs _ i j]
        exact pi_zero_unique hKm hKb (r := j) (s := i) (u := i) (v := l)
          (Ne.symm hij) (Ne.symm hij) (Ne.symm hlj) hcen
      · by_cases hkj : k = j
        · have hli : l ≠ i := fun h => hB ⟨hkj, h⟩
          rw [hkj]
          exact pi_zero_unique hKm hKb (r := i) (s := j) (u := j) (v := l)
            hij hij (Ne.symm hli) hcen
        · by_cases hli : l = i
          · rw [hli]
            simp_rw [hs _ i j]
            exact pi_zero_unique hKm hKb (r := j) (s := i) (u := k) (v := i)
              (Ne.symm hij) (fun h => hkj h.symm) (Ne.symm hij) hcen
          · by_cases hlj : l = j
            · rw [hlj]
              exact pi_zero_unique hKm hKb (r := i) (s := j) (u := k) (v := j)
                hij (fun h => hki h.symm) hij hcen
            · exact pi_zero_unique hKm hKb (r := i) (s := j) (u := k) (v := l)
                hij (fun h => hki h.symm) (fun h => hli h.symm) hcen

end RieszChaos.ProofsB
