module
public import ChaosF.Section5.Proofs.FutureChainIncidence
public import RepulsiveChaos.Infra.Product

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter Finset
open scoped ENNReal

/-- Both disjoint tuple tests with adaptive list masks. The exceptional
set is for the unrestricted kernels, not an assertion of independence
after selecting the retained list. -/
theorem future_matrix_tuple_test {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (J B : α→α→ℝ) (M j₀ b₁ b₂ m₁ m₂ : ℝ) (h : FutureMatrixData μ J B M j₀ b₁ b₂ m₁ m₂)
    (N n : ℕ) (hn : 1≤n) :
    let P := Measure.pi (fun _ : Fin N=>μ)
    let A := (N:ℝ)^4*(j₀*b₁^2)+(N:ℝ)^3*(2*(m₁*b₁)+j₀*b₂)+(N:ℝ)^2*m₂
    let C := (N:ℝ)^4*(j₀*b₁^2)+(N:ℝ)^3*(m₁*b₁+2*(j₀*b₂))+(N:ℝ)^2*m₂
    ∃ G : Set (Fin N→α),MeasurableSet G ∧ P Gᶜ≤2*ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈G,∀ w : FutureQuad N→ℝ,(∀ p,0≤w p ∧ w p≤1) → ∀ L : ℝ,0≤L →
      ((∀ i,(∑ p∈univ.filter (fun p=>i∈futureQuadSupport p),w p*futureStarTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z)≤L) →
        ∑ p,w p*futureStarTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z≤2*Real.exp 1*A+8*n*L) ∧
      ((∀ i,(∑ p∈univ.filter (fun p=>i∈futureQuadSupport p),w p*futureChainTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z)≤L) →
        ∑ p,w p*futureChainTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z≤2*Real.exp 1*C+8*n*L) := by
  classical
  let P := Measure.pi (fun _ : Fin N=>μ)
  let U := fun p : FutureQuad N=>futureStarTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2
  let V := fun p : FutureQuad N=>futureChainTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2
  have hJm (i j : Fin N) : Measurable (fun Z : Fin N→α=>J (Z i) (Z j)) :=
    h.Jmeas.comp (show Measurable (fun Z : Fin N→α=>(Z i,Z j)) from (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hBm (i j : Fin N) : Measurable (fun Z : Fin N→α=>B (Z i) (Z j)) :=
    h.Bmeas.comp (show Measurable (fun Z : Fin N→α=>(Z i,Z j)) from (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hUm (p : FutureQuad N) : Measurable (U p) := by
    unfold U futureStarTerm
    split
    · exact ((hJm _ _).mul (hBm _ _)).mul (hBm _ _)
    · exact measurable_const
  have hVm (p : FutureQuad N) : Measurable (V p) := by
    unfold V futureChainTerm
    split
    · exact ((hJm _ _).mul (hBm _ _)).mul (hBm _ _)
    · exact measurable_const
  have hB (p : FutureQuad N) (Z : Fin N→α) : 0≤U p Z ∧ U p Z≤M^2 := by
    unfold U futureStarTerm
    split
    · exact ⟨mul_nonneg (mul_nonneg (h.Jbound _ _).1 (h.Bbound _ _).1) (h.Bbound _ _).1,
        (mul_le_mul (mul_le_mul (h.Jbound _ _).2 (h.Bbound _ _).2 (h.Bbound _ _).1 zero_le_one) (h.Bbound _ _).2 (h.Bbound _ _).1 (mul_nonneg zero_le_one h.Mpos)).trans_eq (by ring)⟩
    · exact ⟨le_rfl,sq_nonneg _⟩
  have hB' (p : FutureQuad N) (Z : Fin N→α) : 0≤V p Z ∧ V p Z≤M^2 := by
    unfold V futureChainTerm
    split
    · exact ⟨mul_nonneg (mul_nonneg (h.Jbound _ _).1 (h.Bbound _ _).1) (h.Bbound _ _).1,
        (mul_le_mul (mul_le_mul (h.Jbound _ _).2 (h.Bbound _ _).2 (h.Bbound _ _).1 zero_le_one) (h.Bbound _ _).2 (h.Bbound _ _).1 (mul_nonneg zero_le_one h.Mpos)).trans_eq (by ring)⟩
    · exact ⟨le_rfl,sq_nonneg _⟩
  have hdep (p : FutureQuad N) (Z Z' : Fin N→α) (he : ∀ i∈futureQuadSupport p,Z i=Z' i) : U p Z=U p Z' ∧ V p Z=V p Z' := by
    have h₁ := he p.1 (by simp [futureQuadSupport])
    have h₂ := he p.2.1 (by simp [futureQuadSupport])
    have h₃ := he p.2.2.1 (by simp [futureQuadSupport])
    have h₄ := he p.2.2.2 (by simp [futureQuadSupport])
    simp only [U,V,futureStarTerm,futureChainTerm,h₁,h₂,h₃,h₄,and_self]
  obtain ⟨G,hGm,hGp,hGU⟩ := RepulsiveChaos.disjoint_tuple_test μ (d:=4) (n:=n) (by norm_num) hn
    futureQuadSupport future_quad_support_card U hUm (fun p Z=>(hB p Z).1)
    (fun p=>visit_integrable_bounded P _ (hUm p) _ (hB p)) (fun p Z Z' he=>(hdep p Z Z' he).1)
  obtain ⟨H,hHm,hHp,hHV⟩ := RepulsiveChaos.disjoint_tuple_test μ (d:=4) (n:=n) (by norm_num) hn
    futureQuadSupport future_quad_support_card V hVm (fun p Z=>(hB' p Z).1)
    (fun p=>visit_integrable_bounded P _ (hVm p) _ (hB' p)) (fun p Z Z' he=>(hdep p Z Z' he).2)
  have ⟨hEU,hEV⟩ := future_matrix_expect μ J B M j₀ b₁ b₂ m₁ m₂ h N
  refine ⟨G∩H,hGm.inter hHm,?_,?_⟩
  · rw [compl_inter]
    exact (measure_union_le _ _).trans ((add_le_add hGp hHp).trans_eq (by rw [two_mul]))
  · intro Z hZ w hw L hL
    constructor
    · intro hr
      exact (hGU Z hZ.1 w hw L hL hr).trans (by dsimp only [U] at *; norm_num; linarith only [mul_le_mul_of_nonneg_left hEU (show 0≤2*Real.exp 1 by positivity)])
    · intro hr
      exact (hHV Z hZ.2 w hw L hL hr).trans (by dsimp only [V] at *; norm_num; linarith only [mul_le_mul_of_nonneg_left hEV (show 0≤2*Real.exp 1 by positivity)])
end ChaosF.Proofs
