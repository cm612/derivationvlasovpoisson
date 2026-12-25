module

public import RieszChaos.ProofsB.RieszFlowAux
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Loss.PathLossFieldDefs

/-!
# Energy-to-separation corollary at the Coulomb exponent `α = 2`

`ProofsB.riesz_sep_bound` gives `(2 N E)^{-1} ≤ |x_i - x_j|` for `α = 2`.
Consequently the sufficient energy threshold for the frozen cutoff
`N^{-3}` is `E ≤ N² / 2`, not `E ≤ N²`: the factor `2` is lost in
`ProofsB.rieszEnergy`'s ordered-pair potential `(2N)⁻¹ Σ_{i≠j} |x_i-x_j|⁻¹`.
This file records the exact corollary along a Riesz particle flow.
-/

@[expose] public section

open MeasureTheory
open scoped Topology

namespace RieszChaos

/-- At `N ≥ 2`, collision-free configuration, and energy `E ≤ N²/2`, all
pair separations are at least `N^{-3}`. -/
lemma minSeparationAtLeast_of_energy_le_half {N : ℕ} (hN : 2 ≤ N)
    {Z : Config N} (hZ : IsCollisionFree Z)
    (hE : ProofsB.rieszEnergy 2 N Z ≤ (N : ℝ) ^ 2 / 2) :
    minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) Z := by
  intro i j hij
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsep := ProofsB.riesz_sep_bound (by norm_num : (1 : ℝ) < 2) hN hZ hij
  have hEpos : 0 < ProofsB.rieszEnergy 2 N Z := ProofsB.rieszEnergy_pos (by norm_num) hN hZ
  have hexp : (1 / (1 - (2 : ℝ)) : ℝ) = -1 := by norm_num
  rw [hexp] at hsep
  have hbase : (2 * (N : ℝ) * (2 - 1) * ProofsB.rieszEnergy 2 N Z) =
      2 * (N : ℝ) * ProofsB.rieszEnergy 2 N Z := by ring
  rw [hbase] at hsep
  have hle : 2 * (N : ℝ) * ProofsB.rieszEnergy 2 N Z ≤ (N : ℝ) ^ 3 := by
    have : 2 * (N : ℝ) * ProofsB.rieszEnergy 2 N Z ≤
        2 * (N : ℝ) * ((N : ℝ) ^ 2 / 2) := by
      exact mul_le_mul_of_nonneg_left hE (by positivity)
    calc 2 * (N : ℝ) * ProofsB.rieszEnergy 2 N Z
        ≤ 2 * (N : ℝ) * ((N : ℝ) ^ 2 / 2) := this
      _ = (N : ℝ) ^ 3 := by ring
  have hpos1 : 0 < 2 * (N : ℝ) * ProofsB.rieszEnergy 2 N Z := by positivity
  have hpowpos : 0 < (N : ℝ) ^ 3 := by positivity
  have hineq : ((N : ℝ) ^ 3)⁻¹ ≤ (2 * (N : ℝ) * ProofsB.rieszEnergy 2 N Z)⁻¹ :=
    inv_anti₀ hpos1 hle
  have hN3 : ((N : ℝ) ^ 3)⁻¹ = (N : ℝ) ^ (-(3 : ℝ)) := by
    rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg_natCast, zpow_neg, zpow_natCast]
  rw [hN3] at hineq
  have hsep' : (2 * (N : ℝ) * ProofsB.rieszEnergy 2 N Z)⁻¹ ≤
      ‖position (Z i) - position (Z j)‖ := by
    have hneg1 : (2 * (N : ℝ) * ProofsB.rieszEnergy 2 N Z) ^ (-1 : ℝ) =
        (2 * (N : ℝ) * ProofsB.rieszEnergy 2 N Z)⁻¹ := by
      rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg_natCast, zpow_neg, zpow_natCast]
      simp
    rw [hneg1] at hsep
    simpa [configPosition] using hsep
  exact hineq.trans hsep'

/-- Along a Riesz particle flow, if the initial energy is at most `N²/2`
then the frozen truncation separation holds at every time. -/
lemma minSeparationAtLeast_flow_of_energy_le_half {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {Z0 : Config N} (hZ0 : IsCollisionFree Z0)
    (hE : ProofsB.rieszEnergy 2 N Z0 ≤ (N : ℝ) ^ 2 / 2) :
    ∀ s : ℝ, 0 ≤ s → minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S s Z0) := by
  intro s hs
  have hfree : ∀ r : ℝ, IsCollisionFree (S r Z0) :=
    fun r => hS.preserves_collisionFree r Z0 hZ0
  have htraj : ∀ r : ℝ, HasDerivAt (fun t => S t Z0)
      (rieszParticleField 2 (S r Z0)) r :=
    fun r => hS.deriv r Z0 hZ0
  have hcons : ProofsB.rieszEnergy 2 N (S s Z0) = ProofsB.rieszEnergy 2 N Z0 := by
    have h := ProofsB.rieszEnergy_eq_of_solution (by norm_num : (1 : ℝ) < 2) hN htraj hfree
      (a := 0) (b := s) (t := s) ⟨hs, le_rfl⟩
    simpa [hS.zero Z0] using h
  exact minSeparationAtLeast_of_energy_le_half hN (hfree s) (by rw [hcons]; exact hE)

end RieszChaos
