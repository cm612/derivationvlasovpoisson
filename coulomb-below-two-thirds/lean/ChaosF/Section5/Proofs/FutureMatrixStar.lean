module
public import ChaosF.Section5.Proofs.FutureMatrixTupleData

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset

/-- The star expansion of J_i b_i². Diagonal matrix and visit
entries are excluded, but repeated off-diagonal edges are retained. -/
noncomputable def futureStarTerm {α : Type} {N : ℕ} (J B : α→α→ℝ)
    (i j k l : Fin N) (Z : Fin N→α) : ℝ :=
  if i≠j ∧ i≠k ∧ i≠l then J (Z i) (Z j)*B (Z i) (Z k)*B (Z i) (Z l) else 0

/-- Expected star term, with equality flags selecting the appropriate
two-, three- or four-label bound. -/
theorem future_star_expect_term {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (J B : α→α→ℝ) (M j₀ b₁ b₂ m₁ m₂ : ℝ) (h : FutureMatrixData μ J B M j₀ b₁ b₂ m₁ m₂)
    {N : ℕ} (i j k l : Fin N) :
    (∫ Z,futureStarTerm J B i j k l Z ∂Measure.pi (fun _ : Fin N=>μ))≤
      j₀*b₁^2+(if j=k then m₁*b₁ else 0)+(if j=l then m₁*b₁ else 0)+
        (if k=l then j₀*b₂ else 0)+(if j=k ∧ j=l then m₂ else 0) := by
  have h₄ : 0≤j₀*b₁^2 := by positivity [h.jpos]
  have h₃a : 0≤m₁*b₁ := mul_nonneg h.m₁pos h.b₁pos
  have h₃b : 0≤j₀*b₂ := mul_nonneg h.jpos h.b₂pos
  by_cases hvalid : i≠j ∧ i≠k ∧ i≠l
  · simp only [futureStarTerm,if_pos hvalid]
    obtain ⟨hij,hik,hil⟩ := hvalid
    by_cases hjk : j=k
    · subst k
      by_cases hjl : j=l
      · subst l
        have he (Z : Fin N→α) : J (Z i) (Z j)*B (Z i) (Z j)*B (Z i) (Z j)=J (Z i) (Z j)*B (Z i) (Z j)^2 := by ring
        simp_rw [he]
        refine (h.two_labels i j hij).trans ?_
        simp
        linarith
      · simp [hjl]
        exact (h.three_labels_mixed i j l hij hil hjl).trans (by linarith)
    · by_cases hjl : j=l
      · subst l
        have he (Z : Fin N→α) : J (Z i) (Z j)*B (Z i) (Z k)*B (Z i) (Z j)=J (Z i) (Z j)*B (Z i) (Z j)*B (Z i) (Z k) := by ring
        simp_rw [he]
        simp [hjk,Ne.symm hjk]
        exact (h.three_labels_mixed i j k hij hik hjk).trans (by linarith)
      · by_cases hkl : k=l
        · subst l
          have he (Z : Fin N→α) : J (Z i) (Z j)*B (Z i) (Z k)*B (Z i) (Z k)=J (Z i) (Z j)*B (Z i) (Z k)^2 := by ring
          simp_rw [he]
          simp [hjk]
          exact (h.three_labels_square i j k hij hik hjk).trans (by linarith)
        · simp [hjk,hjl,hkl]
          simpa only [pow_two,mul_assoc] using h.four_labels i j k l i hij hik hil hjk hjl hkl (Or.inl rfl)
  · simp only [futureStarTerm,if_neg hvalid,integral_zero]
    split_ifs <;> linarith [h.m₂pos]

end ChaosF.Proofs
