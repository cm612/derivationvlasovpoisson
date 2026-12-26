module

public import RieszChaos.ProofsB.S5.Additive.AdditiveDefs
public import RieszChaos.ProofsB.S5.Additive.AdditiveRecurrence
public import RieszChaos.ProofsB.S5.S5Induction
public import RieszChaos.ProofsB.S5.Variation.S5InitialVariation
public import RieszChaos.ProofsB.S5.Tested.KernelComparison

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10

/-- The boundary value of `𝒯` on one `testedPath` update: Newton's
acceleration at the tested mark minus the predicted acceleration at offset
`0`. -/
noncomputable def testedStepBoundary (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (N : ℕ) (i j : Fin N) (Z : Config N) : Pos :=
  newtonAccel α N Z i -
    (1 / (N : ℝ)) • ∑ k ∈ predictionIndexSet i j,
      predictionQ α χ row N (signB row N)
        (position (Z i - Z k)) (velocity (Z i - Z k))

/-- The derivative forcing in `𝒯` on one tested update, evaluated at offset
`r`: the chain rule contribution of `𝒯` through the previous tested and
background variations. -/
noncomputable def testedStepDerivVariation (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N)
    (t : ℕ) (Z : Config N) (r : ℝ) : Pos :=
  (1 / (N : ℝ)) • ∑ k ∈ predictionIndexSet i j,
    fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N (signB row N) p.1 p.2)
      (position (testedPath α χ row Φ n s N i j i t r Z -
          backgroundPath α χ row Φ n s N i j n k r Z),
        velocity (testedPath α χ row Φ n s N i j i t r Z -
          backgroundPath α χ row Φ n s N i j n k r Z))
      (testedVariation α χ row Φ n s N i j i t r Z -
        backgroundVariation α χ row Φ n s N i j n k r Z)

/-- The velocity component of `𝒯` on the next tested update, written as its
boundary value plus the integral of the derivative forcing. -/
noncomputable def testedStepVelocityVariation (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N)
    (t : ℕ) (Z : Config N) (v : ℝ) : Pos :=
  testedStepBoundary α χ row N i j Z +
    ∫ r in (0 : ℝ)..v, testedStepDerivVariation α χ row Φ n s N i j t Z r

lemma predictionJ_eq_kernel_of_ne (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N)
    (hik : i ≠ k) :
    predictionJ row N lval Φ s i k Z =
      (1 / (N : ℝ)) * predictionJKernel row N lval Φ s (Z i) (Z k) := by
  simp [predictionJ, hik]

/-- The boundary norm is bounded by the exact `predictionSource` term of
`S10Defs`. -/
lemma norm_testedStepBoundary_le_source
    (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (i j : Fin N) (Z : Config N)
    (hij : i ≠ j) :
    ‖testedStepBoundary α χ row N i j Z‖ ≤
      predictionSource α χ row N i j Z := by
  classical
  let I : Finset (Fin N) := predictionIndexSet i j
  have hjnot : j ∉ I := by
    simp [I, predictionIndexSet]
  have hsumsplit : (∑ p ∈ Finset.univ.erase i,
        rieszKernel α (position (Z i) - position (Z p))) =
      rieszKernel α (position (Z i) - position (Z j)) +
        ∑ k ∈ I, rieszKernel α (position (Z i) - position (Z k)) := by
    have hset : Finset.univ.erase i = insert j I := by
      ext p
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_univ, and_true]
      by_cases hpj : p = j
      · subst hpj; simp [I, predictionIndexSet, hij.symm]
      · have : p ≠ j := hpj
        simp [I, predictionIndexSet, this, and_comm]
    rw [hset, Finset.sum_insert hjnot]
  have hnewton : newtonAccel α N Z i =
      (1 / (N : ℝ)) • (rieszKernel α (position (Z i) - position (Z j)) +
        ∑ k ∈ I, rieszKernel α (position (Z i) - position (Z k))) := by
    unfold newtonAccel
    rw [hsumsplit]
  have hQvec : (∑ k ∈ I,
      predictionQ α χ row N (signB row N)
        (position (Z i - Z k)) (velocity (Z i - Z k))) =
      ∑ k ∈ I, predictionQ α χ row N (signB row N)
        (position (Z i) - position (Z k)) (velocity (Z i) - velocity (Z k)) := by
    rfl
  have hsub : testedStepBoundary α χ row N i j Z =
      (1 / (N : ℝ)) •
        (rieszKernel α (position (Z i) - position (Z j)) +
          ∑ k ∈ I, (rieszKernel α (position (Z i) - position (Z k)) -
            predictionQ α χ row N (signB row N)
              (position (Z i) - position (Z k))
              (velocity (Z i) - velocity (Z k)))) := by
    unfold testedStepBoundary
    rw [hnewton]
    simp only [I]
    rw [← smul_sub]
    congr 1
    rw [hQvec, Finset.sum_sub_distrib]
    abel
  rw [hsub]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hNpos)]
  have hnorm_sum : ‖rieszKernel α (position (Z i) - position (Z j)) +
        ∑ k ∈ I, (rieszKernel α (position (Z i) - position (Z k)) -
          predictionQ α χ row N (signB row N)
            (position (Z i) - position (Z k))
            (velocity (Z i) - velocity (Z k)))‖ ≤
      ‖rieszKernel α (position (Z i) - position (Z j))‖ +
        ∑ k ∈ I, ‖rieszKernel α (position (Z i) - position (Z k)) -
          predictionQ α χ row N (signB row N)
            (position (Z i) - position (Z k))
            (velocity (Z i) - velocity (Z k))‖ := by
    calc _ ≤ ‖rieszKernel α (position (Z i) - position (Z j))‖ +
          ‖∑ k ∈ I, (rieszKernel α (position (Z i) - position (Z k)) -
            predictionQ α χ row N (signB row N)
              (position (Z i) - position (Z k))
              (velocity (Z i) - velocity (Z k)))‖ := norm_add_le _ _
      _ ≤ ‖rieszKernel α (position (Z i) - position (Z j))‖ +
          ∑ k ∈ I, ‖(rieszKernel α (position (Z i) - position (Z k)) -
            predictionQ α χ row N (signB row N)
              (position (Z i) - position (Z k))
              (velocity (Z i) - velocity (Z k)))‖ := by
          have hns := norm_sum_le (s := I) (f := fun k =>
            rieszKernel α (position (Z i) - position (Z k)) -
              predictionQ α χ row N (signB row N)
                (position (Z i) - position (Z k))
                (velocity (Z i) - velocity (Z k)))
          exact add_le_add le_rfl hns
  have hsrc : predictionSource α χ row N i j Z =
      (1 / (N : ℝ)) * (‖rieszKernel α (position (Z i) - position (Z j))‖ +
        ∑ k ∈ I, ‖rieszKernel α (position (Z i) - position (Z k)) -
          predictionQ α χ row N (signB row N)
            (position (Z i) - position (Z k))
            (velocity (Z i) - velocity (Z k))‖) := by
    unfold predictionSource
    simp only [I, predictionIndexSet]
    rw [add_comm]
  rw [hsrc]
  exact mul_le_mul_of_nonneg_left hnorm_sum (one_div_pos.mpr hNpos).le

end RieszChaos.ProofsB.S5Additive
