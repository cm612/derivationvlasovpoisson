module

public import RieszChaos.ProofsB.E4Inc.E4IncIncrementDecomp
public import RieszChaos.ProofsB.E4Inc.E4IncTripleKernel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- The truncated force kernel is the centred regularised force kernel plus
the regularised field term (depending only on the first phase variable). -/
lemma truncatedForceKernel_eq_regularisedForceKernel_add_field
    (a s : ℝ) (z z' : Phase) :
    truncatedForceKernel χ a z z' =
      regularisedForceKernel 2 χ a f s z z' +
        regularisedRieszField 2 χ a f s (position z) := by
  unfold truncatedForceKernel regularisedForceKernel
  abel

/-- The regularised field term as a pair kernel independent of the second
variable. -/
noncomputable def forceFieldKernel (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (a s : ℝ) :
    Phase → Phase → Pos :=
  fun z _ => regularisedRieszField 2 χ a f s (position z)

lemma truncatedForceKernel_eq_regularisedForceKernel_add_fieldKernel
    (a s : ℝ) (z z' : Phase) :
    truncatedForceKernel χ a z z' =
      regularisedForceKernel 2 χ a f s z z' + forceFieldKernel χ f a s z z' := by
  unfold forceFieldKernel
  exact truncatedForceKernel_eq_regularisedForceKernel_add_field a s z z'

/-- Addition linearity of the ordered repeated-pair sum in the kernel. -/
lemma forceRepeatedPairSum_add_right {N : ℕ}
    (g L₁ L₂ : Phase → Phase → Pos) (Z : Config N) :
    forceRepeatedPairSum g (fun x y => L₁ x y + L₂ x y) N Z =
      forceRepeatedPairSum g L₁ N Z + forceRepeatedPairSum g L₂ N Z := by
  unfold forceRepeatedPairSum
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i ≠ j
  · rw [ite_eq_left hij, ite_eq_left hij, ite_eq_left hij, inner_add_right]
  · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right hij, add_zero]

/-- Addition linearity of the triple dot kernel in its force kernel. -/
lemma tripleDotKernel_add_right (g L₁ L₂ : Phase → Phase → Pos)
    (z₁ z₂ z₃ : Phase) :
    tripleDotKernel g (fun x y => L₁ x y + L₂ x y) z₁ z₂ z₃ =
      tripleDotKernel g L₁ z₁ z₂ z₃ + tripleDotKernel g L₂ z₁ z₂ z₃ := by
  unfold tripleDotKernel
  rw [inner_add_right]

/-- Addition linearity of the normalized distinct-triple sum in its scalar
three-variable kernel. -/
lemma indeA_add (m₁ m₂ : Phase → Phase → Phase → ℝ) (N : ℕ) (W : Config N) :
    indeA (fun a b c => m₁ a b c + m₂ a b c) N W =
      indeA m₁ N W + indeA m₂ N W := by
  unfold indeA
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : i ≠ j ∧ j ≠ k ∧ i ≠ k <;> simp [h]

/-- Addition linearity of the triple sum in its force kernel. -/
lemma tripleDotSum_add_right (g L₁ L₂ : Phase → Phase → Pos)
    (N : ℕ) (W : Config N) :
    tripleDotSum g (fun x y => L₁ x y + L₂ x y) N W =
      tripleDotSum g L₁ N W + tripleDotSum g L₂ N W := by
  unfold tripleDotSum
  have hfun : (fun a b c : Phase =>
        tripleDotKernel g (fun x y => L₁ x y + L₂ x y) a b c) =
      fun a b c : Phase => tripleDotKernel g L₁ a b c + tripleDotKernel g L₂ a b c := by
    funext a b c
    exact tripleDotKernel_add_right g L₁ L₂ a b c
  change indeA (fun a b c : Phase =>
    tripleDotKernel g (fun x y => L₁ x y + L₂ x y) a b c) N W = _
  rw [hfun, indeA_add]

/-- A one-variable force kernel (independent of the second slot) contributes to
the normalized distinct-triple sum as `(N - 2)` times the repeated-pair sum. -/
lemma tripleDotSum_fieldKernel_eq {N : ℕ} (hN : 2 ≤ N)
    (g : Phase → Phase → Pos) (a s : ℝ) (W : Config N) :
    tripleDotSum g (forceFieldKernel χ f a s) N W =
      ((N : ℝ) - 2) * forceRepeatedPairSum g (forceFieldKernel χ f a s) N W := by
  unfold tripleDotSum indeA forceRepeatedPairSum tripleDotKernel forceFieldKernel
  let c : Fin N → Fin N → ℝ := fun i j =>
    inner ℝ (g (W i) (W j)) (regularisedRieszField 2 χ a f s (position (W i)))
  have hinner : ∀ i j : Fin N,
      (∑ k : Fin N,
          if i ≠ j ∧ j ≠ k ∧ i ≠ k then c i j else 0) =
        if i ≠ j then ((N : ℝ) - 2) * c i j else 0 := by
    intro i j
    by_cases hij : i ≠ j
    · rw [ite_eq_left hij]
      have hfilt : Finset.univ.filter (fun k : Fin N => i ≠ j ∧ j ≠ k ∧ i ≠ k) =
          (Finset.univ.erase i).erase j := by
        ext k
        simp [Finset.mem_erase, hij, ne_comm, and_assoc, and_comm]
      have hcard : (((Finset.univ.erase i).erase j).card : ℝ) = (N : ℝ) - 2 := by
        have hjmem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [Finset.card_erase_of_mem hjmem,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]
        have hsub : N - 1 - 1 = N - 2 := by omega
        rw [hsub, Nat.cast_sub hN]
        norm_num
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, hcard]
    · rw [ite_eq_right hij]
      apply Finset.sum_eq_zero
      intro k _
      simp [hij]
  have hstep1 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then c i j else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then ((N : ℝ) - 2) * c i j else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact hinner i j
  have hstep2 : (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then ((N : ℝ) - 2) * c i j else 0) =
      ((N : ℝ) - 2) * ∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then c i j else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i ≠ j <;> simp [hij]
  change ((N : ℝ)⁻¹) ^ 2 * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      if i ≠ j ∧ j ≠ k ∧ i ≠ k then c i j else 0) =
    ((N : ℝ) - 2) * (((N : ℝ)⁻¹) ^ 2 *
      ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then c i j else 0)
  rw [hstep1, hstep2]
  ring

/-- Splitting the truncated force term into the centred regularised force
kernel and its one-variable field contribution. -/
lemma truncatedForce_forceRepeatedPair_add_triple_split {N : ℕ} (hN : 2 ≤ N)
    (Q : Phase → Phase → ℝ) (a s : ℝ) (W : Config N) :
    forceRepeatedPairSum (beG Q) (truncatedForceKernel χ a) N W +
        tripleDotSum (beG Q) (truncatedForceKernel χ a) N W =
      (forceRepeatedPairSum (beG Q) (regularisedForceKernel 2 χ a f s) N W +
          tripleDotSum (beG Q) (regularisedForceKernel 2 χ a f s) N W) +
        ((N : ℝ) - 1) * forceRepeatedPairSum (beG Q) (forceFieldKernel χ f a s) N W := by
  have hrep : forceRepeatedPairSum (beG Q) (truncatedForceKernel χ a) N W =
      forceRepeatedPairSum (beG Q) (regularisedForceKernel 2 χ a f s) N W +
        forceRepeatedPairSum (beG Q) (forceFieldKernel χ f a s) N W := by
    have hfun : truncatedForceKernel χ a =
        fun x y : Phase =>
          regularisedForceKernel 2 χ a f s x y + forceFieldKernel χ f a s x y := by
      funext x y
      exact truncatedForceKernel_eq_regularisedForceKernel_add_fieldKernel a s x y
    rw [hfun, forceRepeatedPairSum_add_right]
  have htri : tripleDotSum (beG Q) (truncatedForceKernel χ a) N W =
      tripleDotSum (beG Q) (regularisedForceKernel 2 χ a f s) N W +
        ((N : ℝ) - 2) * forceRepeatedPairSum (beG Q) (forceFieldKernel χ f a s) N W := by
    have hfun : truncatedForceKernel χ a =
        fun x y : Phase =>
          regularisedForceKernel 2 χ a f s x y + forceFieldKernel χ f a s x y := by
      funext x y
      exact truncatedForceKernel_eq_regularisedForceKernel_add_fieldKernel a s x y
    rw [hfun, tripleDotSum_add_right, tripleDotSum_fieldKernel_eq hN]
  rw [hrep, htri]
  ring

end RieszChaos.ProofsB.E4Inc
