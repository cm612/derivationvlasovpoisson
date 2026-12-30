module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open Filter Topology

namespace RieszChaos.ProofsB

/-- Subsequence criterion (G6 `rvs_subseq`): a family of real numbers indexed by
`(N, i)`, `i : T N`, tends to zero uniformly in `i` if along every strictly increasing
sequence of indices `N_j` and every choice of `i_j` some subsequence tends to zero. -/
theorem rvs_subseq {T : ℕ → Type*} (u : (N : ℕ) → T N → ℝ)
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ i : (j : ℕ) → T (φ j),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun j => u (φ (ψ j)) (i (ψ j))) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ i : T N, |u N i| ≤ ε := by
  intro ε hε
  by_contra hcon
  have hfreq : ∃ᶠ N : ℕ in atTop, ∃ i : T N, ε < |u N i| := by
    refine (Filter.not_eventually.mp hcon).mono fun N hN => ?_
    obtain ⟨i, hi⟩ := not_forall.mp hN
    exact ⟨i, not_le.mp hi⟩
  have hP : ∀ n : ℕ, ∃ᶠ k : ℕ in atTop, ∃ i : T k, ε < |u k i| :=
    fun _ => hfreq
  obtain ⟨φ, hφ, hPφ⟩ := Filter.extraction_forall_of_frequently hP
  have hPφ' : ∀ j : ℕ, ∃ i : T (φ j), ε < |u (φ j) i| := hPφ
  choose i hi using hPφ'
  obtain ⟨ψ, _hψ, ht⟩ := hsub φ hφ i
  have habs : Tendsto (fun j => |u (φ (ψ j)) (i (ψ j))|) atTop (𝓝 0) := by
    simpa using ht.abs
  obtain ⟨j, hj⟩ := ((habs.eventually (gt_mem_nhds hε))).exists
  exact absurd (hi (ψ j)) (not_lt.mpr hj.le)

end RieszChaos.ProofsB

