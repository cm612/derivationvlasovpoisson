module

public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.CoulShellSum

/-! # The Coulomb kernels of a mixture trial with a general symbol

Each kernel is the separate centring of `⟪a(z) - a(w), K(x - y)⟫` for a force `K`. It is linear in
`K`, so that the decomposition of the Coulomb force into shells, a small part and an outer part
gives the decomposition of the kernel. -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped InnerProductSpace

/-- The separately centred kernel of the symbol of the trial with the force `K`. -/
noncomputable def cut_coul_part (D : CutTrial) (K : Pos → Pos) (N : ℕ) (s : ℝ) :
    Phase → Phase → ℝ :=
  separatelyCentredKernel (vlasovMeasure (D.F N) s) fun z w =>
    ⟪D.a N s z - D.a N s w, K (position z - position w)⟫_ℝ

/-- The kernel with the full Coulomb force. -/
noncomputable def cut_coul_mix_bare (D : CutTrial) (N : ℕ) : ℝ → Phase → Phase → ℝ :=
  cut_coul_part D (rieszKernel 2) N

/-- The kernel with the force regularised at the largest shell. -/
noncomputable def cut_coul_mixture_outer (D : CutTrial) (N : ℕ) : ℝ → Phase → Phase → ℝ :=
  cut_coul_part D (regularisedKernel 2 D.χ (cut_coul_shell_top_at N)) N

/-- The sum of the shell kernels. -/
noncomputable def cut_coul_mix_shell_kernel (D : CutTrial) (N : ℕ) : ℝ → Phase → Phase → ℝ :=
  fun s z w => ∑ k ∈ Finset.range (cut_coul_shell_count_at N),
    cut_mix_q D (cut_coul_shell_top_at N / (2:ℝ)^k) N s z w

/-- The conclusion of the Coulomb estimate for a mixture trial with its own symbol. -/
def cut_coulomb_symbol_family_at (D : CutTrial) : Prop :=
  ∃ P : (N : ℕ) → ConfigObservable N,
    (∀ N, Measurable (Function.uncurry (P N))) ∧
    (∀ N, TransportDifferentiable D.T (D.S N) (P N)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ Icc 0 D.T → ∀ Z, |P N s Z| ≤ C) ∧
    (∀ N, 1 ≤ N → ∀ s, s ∈ Icc 0 D.T →
      MicroIntegrable D.T (D.F N) (D.S N) (P N) (cut_coul_mix_bare D N) s) ∧
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, microCoulombError D.T (D.F N) (D.S N) (P N)
        (cut_coul_mix_bare D N) s ≤ C * (N : ℝ)^ε

end RieszChaos.ProofsB
