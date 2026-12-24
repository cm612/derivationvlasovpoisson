module
public import ChaosF.Section5.Proofs.FutureMatrixChain

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset

abbrev FutureQuad (N : ℕ) := Fin N×Fin N×Fin N×Fin N

/-- Sum of the star equality flags: four, three, and two free
labels respectively. -/
theorem future_star_flag_sum (N : ℕ) (A B C D : ℝ) :
    (∑ p : FutureQuad N,(A+(if p.2.1=p.2.2.1 then B else 0)+(if p.2.1=p.2.2.2 then B else 0)+
      (if p.2.2.1=p.2.2.2 then C else 0)+(if p.2.1=p.2.2.1 ∧ p.2.1=p.2.2.2 then D else 0)))=
        (N:ℝ)^4*A+(N:ℝ)^3*(2*B+C)+(N:ℝ)^2*D := by
  classical
  have h₁ (j k : Fin N) : (∑ l : Fin N,if j=k then B else 0)=(if j=k then (N:ℝ)*B else 0) := by split_ifs <;> simp
  have h₂ (j k : Fin N) : (∑ l : Fin N,if j=k ∧ j=l then D else 0)=(if j=k then D else 0) := by
    by_cases hjk : j=k <;> simp [hjk]
  simp only [Fintype.sum_prod_type,Finset.sum_add_distrib]
  simp_rw [h₁,h₂]
  simp
  ring

/-- Sum of the chain equality flags. -/
theorem future_chain_flag_sum (N : ℕ) (A B C D : ℝ) :
    (∑ p : FutureQuad N,(A+(if p.2.1=p.2.2.1 then B else 0)+(if p.1=p.2.2.2 then C else 0)+
      (if p.2.1=p.2.2.2 then C else 0)+(if p.2.1=p.2.2.1 ∧ p.1=p.2.2.2 then D else 0)))=
        (N:ℝ)^4*A+(N:ℝ)^3*(B+2*C)+(N:ℝ)^2*D := by
  classical
  have h₁ (j k : Fin N) : (∑ l : Fin N,if j=k then B else 0)=(if j=k then (N:ℝ)*B else 0) := by split_ifs <;> simp
  have h₂ (i j k : Fin N) : (∑ l : Fin N,if j=k ∧ i=l then D else 0)=(if j=k then D else 0) := by
    by_cases hjk : j=k <;> simp [hjk]
  simp only [Fintype.sum_prod_type,Finset.sum_add_distrib]
  simp_rw [h₁,h₂]
  simp
  ring

/-- Full expected energy bound for both three-edge families, with
all repeated-edge cases accounted for. -/
theorem future_matrix_expect {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (J B : α→α→ℝ) (M j₀ b₁ b₂ m₁ m₂ : ℝ) (h : FutureMatrixData μ J B M j₀ b₁ b₂ m₁ m₂)
    (N : ℕ) :
    (∑ p : FutureQuad N,∫ Z,futureStarTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z ∂Measure.pi (fun _ : Fin N=>μ))≤
      (N:ℝ)^4*(j₀*b₁^2)+(N:ℝ)^3*(2*(m₁*b₁)+j₀*b₂)+(N:ℝ)^2*m₂ ∧
    (∑ p : FutureQuad N,∫ Z,futureChainTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z ∂Measure.pi (fun _ : Fin N=>μ))≤
      (N:ℝ)^4*(j₀*b₁^2)+(N:ℝ)^3*(m₁*b₁+2*(j₀*b₂))+(N:ℝ)^2*m₂ := by
  classical
  exact ⟨(sum_le_sum fun p _=>future_star_expect_term μ J B M j₀ b₁ b₂ m₁ m₂ h p.1 p.2.1 p.2.2.1 p.2.2.2).trans_eq
      (future_star_flag_sum N (j₀*b₁^2) (m₁*b₁) (j₀*b₂) m₂),
    (sum_le_sum fun p _=>future_chain_expect_term μ J B M j₀ b₁ b₂ m₁ m₂ h p.1 p.2.1 p.2.2.1 p.2.2.2).trans_eq
      (future_chain_flag_sum N (j₀*b₁^2) (m₁*b₁) (j₀*b₂) m₂)⟩
end ChaosF.Proofs
