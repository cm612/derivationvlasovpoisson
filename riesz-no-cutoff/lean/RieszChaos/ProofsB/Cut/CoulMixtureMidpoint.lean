module

public import RieszChaos.ProofsB.Cut.CoulShellError
public import RieszChaos.ProofsB.Cut.CutMicroRows

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

noncomputable def cut_coul_midpoint_window : Set ℝ := Icc ((95:ℝ)/1000) (5457/10000)

/-- The midpoint estimates at a Coulomb shell, using the sampling law of
the given particle number for both the row centring and the error norms. -/
structure cut_coul_mixture_midpoint_data (D : CutTrial)
    (P : ℝ → (N : ℕ) → ConfigObservable N) : Prop where
  measurable : ∀ z ∈ cut_coul_midpoint_window, ∀ N, Measurable (Function.uncurry (P z N))
  transport : ∀ z ∈ cut_coul_midpoint_window, ∀ N, TransportDifferentiable D.T (D.S N) (P z N)
  integrable : ∀ z ∈ cut_coul_midpoint_window, ∀ N s, s ∈ Icc 0 D.T →
    MicroIntegrable D.T (D.F N) (D.S N) (P z N)
      (shellSymmetrisedKernel 2 D.χ ((expScalesCoulomb z).r N) (D.F N)) s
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
      (shellSymmetrisedKernel 2 D.χ ((expScalesCoulomb z).r N) (D.F N)) s)
    (fun z N => (expScalesCoulomb z).h N ^ (-(1:ℝ)/2) *
      (expScalesCoulomb z).r N ^ (expScalesCoulomb z).d +
      (N:ℝ)^(-σ) * (expScalesCoulomb z).H N)

def cut_coul_mixture_midpoint : Prop :=
  ∀ D : CutTrial, D.α = 2 → D.row = scalesRowCoulomb →
    CutMixture D.α D.T D.g D.flow.Φ D.F →
    (∀ N, D.a N = velocityScore (D.F N)) →
    ∃ P, cut_coul_mixture_midpoint_data D P

theorem cut_coul_ae_collisionFree {f : ℝ → Phase → ℝ} {s : ℝ}
    (hf : Measurable (f s)) (N : ℕ) :
    ∀ᵐ Z ∂productLaw f s N, IsCollisionFree Z := by
  rw [ae_iff]
  refine measure_mono_null ?_ (productMeasure_collisionSet_eq_zero hf N)
  intro Z hZ
  simp only [Set.mem_setOf_eq] at hZ
  by_contra h
  exact hZ ((isCollisionFree_iff_not_mem_collisionSet Z).mpr h)

end RieszChaos.ProofsB
