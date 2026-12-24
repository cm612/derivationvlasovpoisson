module
public import ChaosF.Section5.Proofs.FutureMatrixStar

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset

/-- Chain expansion of J_i Σ_k B_ik b_k. Diagonal edges are excluded. -/
noncomputable def futureChainTerm {α : Type} {N : ℕ} (J B : α→α→ℝ)
    (i j k l : Fin N) (Z : Fin N→α) : ℝ :=
  if i≠j ∧ i≠k ∧ k≠l then J (Z i) (Z j)*B (Z i) (Z k)*B (Z k) (Z l) else 0

/-- Expected chain term, including the triangle and repeated pair
cases; the two-label term is selected by k=j, l=i. -/
theorem future_chain_expect_term {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (J B : α→α→ℝ) (M j₀ b₁ b₂ m₁ m₂ : ℝ) (h : FutureMatrixData μ J B M j₀ b₁ b₂ m₁ m₂)
    {N : ℕ} (i j k l : Fin N) :
    (∫ Z,futureChainTerm J B i j k l Z ∂Measure.pi (fun _ : Fin N=>μ))≤
      j₀*b₁^2+(if j=k then m₁*b₁ else 0)+(if i=l then j₀*b₂ else 0)+
        (if j=l then j₀*b₂ else 0)+(if j=k ∧ i=l then m₂ else 0) := by
  have h₄ : 0≤j₀*b₁^2 := by positivity [h.jpos]
  have h₃a : 0≤m₁*b₁ := mul_nonneg h.m₁pos h.b₁pos
  have h₃b : 0≤j₀*b₂ := mul_nonneg h.jpos h.b₂pos
  by_cases hvalid : i≠j ∧ i≠k ∧ k≠l
  · simp only [futureChainTerm,if_pos hvalid]
    obtain ⟨hij,hik,hkl⟩ := hvalid
    by_cases hjk : j=k
    · subst k
      by_cases hil : i=l
      · subst l
        have he (Z : Fin N→α) : J (Z i) (Z j)*B (Z i) (Z j)*B (Z j) (Z i)=J (Z i) (Z j)*B (Z i) (Z j)^2 := by rw [h.Bsym (Z j) (Z i)]; ring
        simp_rw [he]
        refine (h.two_labels i j hij).trans ?_
        simp [Ne.symm hij]
        linarith
      · have he (Z : Fin N→α) : J (Z i) (Z j)*B (Z i) (Z j)*B (Z j) (Z l)=J (Z j) (Z i)*B (Z j) (Z i)*B (Z j) (Z l) := by rw [h.Jsym (Z i) (Z j),h.Bsym (Z i) (Z j)]
        simp_rw [he]
        refine (h.three_labels_mixed j i l hij.symm hkl hil).trans ?_
        simp [hil,hkl]
        linarith
    · by_cases hil : i=l
      · subst l
        have he (Z : Fin N→α) : J (Z i) (Z j)*B (Z i) (Z k)*B (Z k) (Z i)=J (Z i) (Z j)*B (Z i) (Z k)^2 := by rw [h.Bsym (Z k) (Z i)]; ring
        simp_rw [he]
        refine (h.three_labels_square i j k hij hik hjk).trans ?_
        simp [hjk,Ne.symm hij]
        linarith
      · by_cases hjl : j=l
        · subst l
          have he (Z : Fin N→α) : J (Z i) (Z j)*B (Z i) (Z k)*B (Z k) (Z j)=J (Z i) (Z j)*B (Z i) (Z k)*B (Z j) (Z k) := by rw [h.Bsym (Z k) (Z j)]
          simp_rw [he]
          refine (h.three_labels_cycle i j k hij hik hjk).trans ?_
          simp [hjk,hij]
          linarith
        · simp [hjk,hil,hjl]
          simpa only [pow_two,mul_assoc] using h.four_labels i j k l k hij hik hil hjk hjl hkl (Or.inr rfl)
  · simp only [futureChainTerm,if_neg hvalid,integral_zero]
    split_ifs <;> linarith [h.m₂pos]

end ChaosF.Proofs
