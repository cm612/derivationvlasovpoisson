module

public import RieszChaos.ProofsB.EnergySeparation

/-!
# Sharp separation from the energy at the exponent `α = 2` (TeX 2405-2408)

In the ordered-pair sum of `ProofsB.rieszEnergy` each unordered pair is counted twice, hence a pair at the
distance `r` contributes `2/(2 N r) = 1/(N r)` to the energy, and `E ≤ N²` gives `r ≥ N⁻³`, as in the paper.
-/

@[expose] public section

open MeasureTheory

namespace RieszChaos

/-- Energy at most `N²`: all pair separations are at least `N⁻³`. -/
lemma minSeparationAtLeast_of_energy_le {N : ℕ} (hN : 2 ≤ N) {Z : Config N} (hZ : IsCollisionFree Z)
    (hE : ProofsB.rieszEnergy 2 N Z ≤ (N : ℝ) ^ 2) : minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) Z := by
  intro i j hij
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set V : Fin N → Fin N → ℝ := fun i j => ProofsB.rieszPotential 2 (configPosition Z i - configPosition Z j) with hV
  have hV0 : ∀ i j, 0 ≤ V i j := fun i j => ProofsB.rieszPotential_nonneg (by norm_num) _
  have hsymm : V j i = V i j := by simp only [hV, ProofsB.rieszPotential, norm_sub_rev (configPosition Z j)]
  have h1 : ∀ a b : Fin N, a ≠ b → V a b ≤ ∑ k ∈ Finset.univ.erase a, V a k := fun a b hab =>
    Finset.single_le_sum (f := fun k => V a k) (fun k _ => hV0 a k) (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ _⟩)
  have h2 : 2 * V i j ≤ ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, V a k := by
    have h3 : ∑ a ∈ ({i, j} : Finset (Fin N)), ∑ k ∈ Finset.univ.erase a, V a k ≤ ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, V a k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => Finset.sum_nonneg fun k _ => hV0 a k
    rw [Finset.sum_pair hij] at h3
    linarith [h1 i j hij, h1 j i hij.symm]
  have hkin : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin N, ‖configVelocity Z i‖ ^ 2 := by positivity
  have hE' : (2 * (N : ℝ))⁻¹ * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, V a k ≤ (N : ℝ) ^ 2 := by
    unfold ProofsB.rieszEnergy at hE; linarith
  have hVle : V i j ≤ (N : ℝ) ^ 3 := by
    rw [inv_mul_le_iff₀ (by positivity)] at hE'
    nlinarith [h2, hE']
  have hr : 0 < ‖configPosition Z i - configPosition Z j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hZ i j hij))
  have hVeq : V i j = ‖configPosition Z i - configPosition Z j‖⁻¹ := by
    simp only [hV, ProofsB.rieszPotential]
    rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  rw [hVeq, inv_le_comm₀ hr (by positivity)] at hVle
  rw [show (N : ℝ) ^ (-(3 : ℝ)) = ((N : ℝ) ^ 3)⁻¹ by
    rw [Real.rpow_neg hN0.le]; congr 1; exact_mod_cast Real.rpow_natCast (N : ℝ) 3]
  simpa [configPosition] using hVle

/-- Along a particle flow with initial energy at most `N²`, all distances stay at least `N⁻³`. -/
lemma minSeparationAtLeast_flow_of_energy_le {N : ℕ} (hN : 2 ≤ N) {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {Z0 : Config N} (hZ0 : IsCollisionFree Z0) (hE : ProofsB.rieszEnergy 2 N Z0 ≤ (N : ℝ) ^ 2) :
    ∀ s : ℝ, 0 ≤ s → minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S s Z0) := by
  intro s hs
  have hfree : ∀ r : ℝ, IsCollisionFree (S r Z0) := fun r => hS.preserves_collisionFree r Z0 hZ0
  have hcons : ProofsB.rieszEnergy 2 N (S s Z0) = ProofsB.rieszEnergy 2 N Z0 := by
    have h := ProofsB.rieszEnergy_eq_of_solution (by norm_num : (1 : ℝ) < 2) hN (fun r => hS.deriv r Z0 hZ0) hfree
      (a := 0) (b := s) (t := s) ⟨hs, le_rfl⟩
    simpa [hS.zero Z0] using h
  exact minSeparationAtLeast_of_energy_le hN (hfree s) (by rw [hcons]; exact hE)

end RieszChaos
