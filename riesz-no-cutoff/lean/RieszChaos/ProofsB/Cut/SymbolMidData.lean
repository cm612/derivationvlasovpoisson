module

public import RieszChaos.ProofsB.Cut.CoulMixtureShell
public import RieszChaos.ProofsB.Cut.CutMicroEnd

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

noncomputable def cut_symbol_shell_kernel (D : CutTrial) (N : ℕ) : ℝ → Phase → Phase → ℝ :=
  fun s z w => ∑ k ∈ Finset.range (cut_coul_shell_count_at N),
    cut_mid_Q D.T (D.F N) (D.a N) D.χ (cut_coul_shell_top_at N / (2:ℝ)^k) s z w

structure cut_symbol_mid_data (D : CutTrial)
    (P : ℝ → (N : ℕ) → ConfigObservable N) : Prop where
  measurable : ∀ z ∈ cut_coul_midpoint_window, ∀ N, Measurable (Function.uncurry (P z N))
  transport : ∀ z ∈ cut_coul_midpoint_window, ∀ N, TransportDifferentiable D.T (D.S N) (P z N)
  integrable : ∀ z ∈ cut_coul_midpoint_window, ∀ N s, s ∈ Icc 0 D.T →
    MicroIntegrable D.T (D.F N) (D.S N) (P z N)
      (cut_mid_Q D.T (D.F N) (D.a N) D.χ ((expScalesCoulomb z).r N)) s
  bounded : ∃ B : ℝ → ℕ → ℝ,
    (∀ z ∈ cut_coul_midpoint_window, ∀ N s, s ∈ Icc 0 D.T → ∀ Z : Config N,
      |P z N s Z| ≤ B z N) ∧
    ∃ δ : ℝ, 0 < δ ∧ UniformLittlePowerWith cut_coul_midpoint_window δ B (fun _ _ => 1)
  first : UniformShellTimeStarBound cut_coul_midpoint_window D.T
    (fun z N s => configL1Norm (D.F N) s (P z N s))
    (fun z N => Real.sqrt ((expScalesCoulomb z).h N) *
      (expScalesCoulomb z).r N ^ (expScalesCoulomb z).d +
      (expScalesCoulomb z).L N * (expScalesCoulomb z).H N)
  error : ∃ σ : ℝ, 0 < σ ∧ UniformShellTimeStarBound cut_coul_midpoint_window D.T
    (fun z N s => midResidualL1 D.T (D.F N) (D.S N) (P z N)
      (cut_mid_Q D.T (D.F N) (D.a N) D.χ ((expScalesCoulomb z).r N)) s)
    (fun z N => (expScalesCoulomb z).h N ^ (-(1:ℝ)/2) *
      (expScalesCoulomb z).r N ^ (expScalesCoulomb z).d +
      (N:ℝ)^(-σ) * (expScalesCoulomb z).H N)

theorem cut_symbol_mid_data_of_mid (hmid : cut_symbol_mid) (D : CutTrial)
    (hf : BaseProfile 2 D.T D.g) (hp : UniformPolynomialLogDerivativeBounds D.T D.g)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a)
    (hS : ∀ N, IsRieszParticleFlow 2 (D.S N))
    (hF : ∀ N, D.F N = D.g) (hA : ∀ N, D.a N = a) :
    ∃ P, cut_symbol_mid_data D P := by
  obtain ⟨P,h₁,h₂,h₃,h₄,σ,h₆⟩ := hmid hf hp a ha D.χ D.hχ D.S hS
  refine ⟨fun z N => P z N D.g a,fun z hz N => (h₁ z hz N).measurable,
    fun z hz N => (h₁ z hz N).transport,?_,h₃,?_,?_⟩
  · intro z hz N s hs
    rw [hF N,hA N]
    exact h₂ z hz N s hs
  · simp only [hF,expScalesCoulomb,expScales, Real.rpow_zero,mul_one] at h₄ ⊢
    exact h₄
  · simp only [hF,hA,expScalesCoulomb,expScales, Real.rpow_zero,mul_one] at σ ⊢
    exact σ

end RieszChaos.ProofsB
