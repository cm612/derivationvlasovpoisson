module

public import ChaosF.Section3.Proofs.DpLocalB
public import ChaosF.Section3.Proofs.DpPick

/-! # Part F, Section 3: the two separated families `dp_two` (prefix `dp_`)

`dp_two_of_window`: from the partners `Pn` of a recipient (`DpPartners`, with `M ≤ #Pn`) and a bound `M/100` on the
partners in each window of length `4 D''` (the window count of `dp_short`, taken as hypothesis here), there are two
families `A₁, A₂ ⊆ Pn` of at least `M/4` partners each, with `τ i₁ + D'' ≤ τ i₂`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- **Two separated families** (`dp_two`, window bound as hypothesis). -/
theorem dp_two_of_window {D : Block N} {H : Entries N} {j : Fin N} {uj : ℝ} {lg lf lU : ℕ} {b' M : ℝ}
    {Pn : Finset (Fin N)} {τ : Fin N → ℝ} (hP : DpPartners D H j uj lg lf lU b' M Pn τ)
    (D'' : ℝ) (hD : 0 ≤ D'') (hM0 : 0 ≤ M)
    (hwin : ∀ s : ℝ, ((Pn.filter fun i => τ i ∈ Icc s (s + 4 * D'')).card : ℝ) ≤ M / 100) :
    ∃ A₁ A₂ : Finset (Fin N), A₁ ⊆ Pn ∧ A₂ ⊆ Pn ∧ M / 4 ≤ (A₁.card : ℝ) ∧ M / 4 ≤ (A₂.card : ℝ) ∧
      ∀ i₁ ∈ A₁, ∀ i₂ ∈ A₂, τ i₁ + D'' ≤ τ i₂ :=
  dpl_median Pn τ M D'' hM0 hD hP.card hwin

end ChaosF.Proofs

end
