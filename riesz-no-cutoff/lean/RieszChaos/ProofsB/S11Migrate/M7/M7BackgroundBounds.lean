module

public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundDefs

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

lemma m7BackgroundStepBoundary_norm_le_predictionW
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {N : ℕ} (hN : 1 ≤ N) (i j k : Fin N)
    (hk : k ∈ predictionIndexSet i j) (lval : ℝ) (Z : Config N) :
    ‖m7BackgroundStepBoundary α χ row N i j k lval Z‖ ≤
      predictionW α χ row N lval i j k Z := by
  classical
  let S : Finset (Fin N) := (predictionIndexSet i j).erase k
  let R : Finset (Fin N) := (Finset.univ.erase k) \ S
  let K : Fin N → Pos := fun p => rieszKernel α (position (Z k) - position (Z p))
  let Q : Fin N → Pos := fun p =>
    predictionQ α χ row N lval
      (position (Z k) - position (Z p)) (velocity (Z k) - velocity (Z p))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hSsub : S ⊆ Finset.univ.erase k := by
    intro p hp
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ p⟩
    have hpS : p ∈ (predictionIndexSet i j).erase k := by simpa [S] using hp
    exact (Finset.mem_erase.mp hpS).1
  have hsumsplit : (∑ p ∈ Finset.univ.erase k, K p) =
      (∑ p ∈ S, K p) + (∑ p ∈ R, K p) := by
    have h := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ.erase k) (f := K) hSsub
    dsimp [R]
    rw [← h]
    abel
  have hnewton : newtonAccel α N Z k =
      (1 / (N : ℝ)) • ((∑ p ∈ S, K p) + ∑ p ∈ R, K p) := by
    unfold newtonAccel
    rw [hsumsplit]
  have hQeq : ∀ p : Fin N,
      predictionQ α χ row N lval
        (position (Z k - Z p)) (velocity (Z k - Z p)) = Q p := by
    intro p
    simp [Q, position, velocity]
  have hboundary : m7BackgroundStepBoundary α χ row N i j k lval Z =
      (1 / (N : ℝ)) • ((∑ p ∈ S, (K p - Q p)) + ∑ p ∈ R, K p) := by
    unfold m7BackgroundStepBoundary
    rw [hnewton]
    have hQsum : (∑ p' ∈ (predictionIndexSet i j).erase k,
        predictionQ α χ row N lval
          (position (Z k - Z p')) (velocity (Z k - Z p'))) =
        ∑ p' ∈ S, Q p' := by
      dsimp [S]
      exact Finset.sum_congr rfl (fun p _ => hQeq p)
    rw [hQsum]
    have hsumsub : (∑ p ∈ S, (K p - Q p)) = (∑ p ∈ S, K p) - ∑ p ∈ S, Q p :=
      Finset.sum_sub_distrib K Q
    rw [hsumsub]
    simp only [smul_add, smul_sub]
    abel
  have htri : ‖(∑ p ∈ S, (K p - Q p)) + ∑ p ∈ R, K p‖ ≤
      (∑ p ∈ S, ‖K p - Q p‖) + ∑ p ∈ R, ‖K p‖ := by
    calc ‖(∑ p ∈ S, (K p - Q p)) + ∑ p ∈ R, K p‖
        ≤ ‖∑ p ∈ S, (K p - Q p)‖ + ‖∑ p ∈ R, K p‖ := norm_add_le _ _
      _ ≤ (∑ p ∈ S, ‖K p - Q p‖) + ∑ p ∈ R, ‖K p‖ :=
          add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
  have hRsub : R ⊆ ({i, j} : Finset (Fin N)) := by
    intro p hp
    have hp' := Finset.mem_sdiff.mp hp
    have hpk : p ∈ Finset.univ.erase k := hp'.1
    have hpnotS : p ∉ S := hp'.2
    have hpkne : p ≠ k := (Finset.mem_erase.mp hpk).1
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    have hpi : p ≠ i := fun h => hnot (Or.inl h)
    have hpj : p ≠ j := fun h => hnot (Or.inr h)
    have hpI : p ∈ predictionIndexSet i j := by
      simp [predictionIndexSet, hpi, hpj]
    have hpS : p ∈ S := by
      dsimp [S]
      exact Finset.mem_erase.mpr ⟨hpkne, hpI⟩
    exact hpnotS hpS
  have hpair : (∑ p ∈ ({i, j} : Finset (Fin N)), ‖K p‖) ≤ ‖K i‖ + ‖K j‖ := by
    by_cases hij : i = j
    · subst j
      have hset : ({i, i} : Finset (Fin N)) = {i} := by ext p; simp
      rw [hset, Finset.sum_singleton]
      have hnn : 0 ≤ ‖K i‖ := norm_nonneg _
      linarith
    · exact le_of_eq (Finset.sum_pair hij)
  have hRsum_le : (∑ p ∈ R, ‖K p‖) ≤ ‖K i‖ + ‖K j‖ := by
    calc (∑ p ∈ R, ‖K p‖)
        ≤ ∑ p ∈ ({i, j} : Finset (Fin N)), ‖K p‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hRsub (fun _ _ _ => norm_nonneg _)
      _ ≤ ‖K i‖ + ‖K j‖ := hpair
  have hcoef : (1 / (N : ℝ)) * ((∑ p ∈ S, ‖K p - Q p‖) + ∑ p ∈ R, ‖K p‖) ≤
      (1 / (N : ℝ)) *
        ((∑ p ∈ S, ‖K p - Q p‖) + ‖K i‖ + ‖K j‖) := by
    have h0 : 0 ≤ (1 / (N : ℝ)) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ h0
    linarith
  calc ‖m7BackgroundStepBoundary α χ row N i j k lval Z‖
      = ‖(1 / (N : ℝ)) • ((∑ p ∈ S, (K p - Q p)) + ∑ p ∈ R, K p)‖ := by
          rw [hboundary]
    _ = (1 / (N : ℝ)) *
          ‖(∑ p ∈ S, (K p - Q p)) + ∑ p ∈ R, K p‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ (1 / (N : ℝ)) * ((∑ p ∈ S, ‖K p - Q p‖) + ∑ p ∈ R, ‖K p‖) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
    _ ≤ (1 / (N : ℝ)) *
          ((∑ p ∈ S, ‖K p - Q p‖) + ‖K i‖ + ‖K j‖) := hcoef
    _ = predictionW α χ row N lval i j k Z := by
          unfold predictionW
          dsimp [S, K, Q]

end RieszChaos.ProofsB.S11Migrate.M7
