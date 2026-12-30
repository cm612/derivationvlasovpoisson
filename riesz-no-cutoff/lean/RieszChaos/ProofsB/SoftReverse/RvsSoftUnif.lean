module

public import RieszChaos.ProofsB.SoftReverse.RvsSoftSub
public import RieszChaos.ProofsB.SoftReverse.RvsSubseq
public import RieszChaos.Soft.FractionTV

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set

namespace RieszChaos.ProofsB

/-- The uniform total-variation formula `eq:softTV` (TeX 3029–3033, 3262–3352) follows
from its sequence form `RvsSeqStmt`.  Here `β` is nonnegative and bounded on `[0,T]`
and the one-particle profiles and particle laws are probability measures on `[0,T]`. -/
theorem rvs_soft_tv_of_seq {σ : ℝ} {β : ℝ → ℝ} {T : ℝ} {fin : Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} {S : (N : ℕ) → ℝ → Config N → Config N}
    (hσ : 0 ≤ σ) (hβ0 : ∀ t ∈ softTimeInterval T, 0 ≤ β t)
    (hβbdd : ∃ B : ℝ, ∀ t ∈ softTimeInterval T, β t ≤ B)
    (hP : ∀ N : ℕ, ∀ t ∈ softTimeInterval T, IsProbabilityMeasure (particleLaw (S N) fin t))
    (hF : ∀ N : ℕ, ∀ t ∈ softTimeInterval T,
      IsProbabilityMeasure (oneParticleMeasure (fd N t)))
    (hseq : RvsSeqStmt σ β T fin fd S) :
    SoftUniformTVFormula σ β T fin fd S := by
  obtain ⟨B, hB⟩ := hβbdd
  have hβB : ∀ t ∈ softTimeInterval T, β t ≤ max B 0 :=
    fun t ht => le_trans (hB t ht) (le_max_left _ _)
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  -- the index set: times in `[0,T]` with `1 ≤ k ≤ N`
  let I : ℕ → Type := fun N => {p : ℝ × ℕ // p.1 ∈ softTimeInterval T ∧ 1 ≤ p.2 ∧ p.2 ≤ N}
  let u : (N : ℕ) → I N → ℝ := fun N i =>
    softTVError σ β (S N) fin (fd N) i.1.1 i.1.2 i.2.2.2
  have hsub : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ i : (j : ℕ) → I (φ j),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun j => u (φ (ψ j)) (i (ψ j))) atTop (𝓝 0) := by
    intro φ hφ i
    have hφ' : StrictMono (fun j => φ (j + 3)) := fun a b hab => hφ (by omega)
    have hφ3 : ∀ j, 3 ≤ φ (j + 3) := fun j => by
      have h : j + 3 ≤ φ (j + 3) := hφ.id_le (j + 3)
      omega
    obtain ⟨ψ, hψ, hlim⟩ := rvs_extract
      (rvsZ σ β (fun j => φ (j + 3)) (fun j => (i (j + 3)).1.2) (fun j => (i (j + 3)).1.1))
      (fun j => by
        unfold rvsZ
        exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (Real.sqrt_nonneg _))
    have hφψ : StrictMono (fun j => φ (ψ j + 3)) := fun a b hab => hφ' (hψ hab)
    have hcore := rvs_core_sub (σ := σ) (B := max B 0) (β := β) (T := T) (fin := fin)
      (fd := fd) (S := S)
      (fun j => φ (ψ j + 3)) (fun j => (i (ψ j + 3)).1.2) (fun j => (i (ψ j + 3)).1.1)
      hσ hB0 hφψ (fun j => hφ3 (ψ j))
      (fun j => (i (ψ j + 3)).2.2.2)
      (fun j => (i (ψ j + 3)).2.2.1)
      (fun j => (i (ψ j + 3)).2.1)
      (fun j => hβ0 _ (i (ψ j + 3)).2.1)
      (fun j => hβB _ (i (ψ j + 3)).2.1)
      (fun j => hP _ _ (i (ψ j + 3)).2.1)
      (fun j => hF _ _ (i (ψ j + 3)).2.1)
      hseq hlim
    refine ⟨fun j => ψ j + 3, fun a b hab => by have := hψ hab; simp only; omega, ?_⟩
    exact hcore
  have key := rvs_subseq (T := I) u hsub
  unfold SoftUniformTVFormula
  intro ε hε
  filter_upwards [key ε hε] with N hN
  intro t ht k hk hk1
  exact le_trans (le_abs_self _) (hN ⟨(t, k), ht, hk1, hk⟩)

end RieszChaos.ProofsB
