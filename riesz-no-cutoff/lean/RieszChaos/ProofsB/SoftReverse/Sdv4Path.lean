module

public import RieszChaos.ProofsB.SoftReverse.Sdv4Flow
public import RieszChaos.ProofsB.SoftReverse.SdvaDensity
public import RieszChaos.ProofsB.SoftReverse.Sde3Final

/-! # The path log-ratio and the reversed trajectories (prefix `sdv4_`, H2 and H4)

* `sdv4_path` (H2): `pathLogRatio S̃ g̃ (g̃ 0) t₀ (F Z) = - pathLogRatio S g (g 0) t₀ (S (-t₀) Z)`.
* `sdv4_log_rho` : `log (sdvaRho S g t₀ Z) = pathLogRatio S g (g 0) t₀ (S (-t₀) Z)`.
* `sdv4_point` (H4): `S̃ s (F (S t₀ Z₀)) = F (S (t₀ - s) Z₀)`, and the Vlasov coordinates of the
  reversed flow at `F (S t₀ Z₀)` are `Φ̃ 0 s (sdyFlip (S (t₀ - s) Z₀ i))`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- **H2.**  The path log-ratio of the reversed data at the reversed configuration is the negative of
the path log-ratio of the data. -/
theorem sdv4_path {χ : ℝ → ℝ} {d : ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ d S) (g : ℝ → Phase → ℝ) (t₀ : ℝ) (Z : Config N) :
    pathLogRatio (sdv4_Sr S) (sdyRevG t₀ g) (sdyRevG t₀ g 0) t₀ (sdv4_F Z)
      = -pathLogRatio S g (g 0) t₀ (S (-t₀) Z) := by
  have hr : S t₀ (S (-t₀) Z) = Z := sdva_right hS t₀ Z
  have e1 : sdv4_Sr S t₀ (sdv4_F Z) = sdv4_F (S (-t₀) Z) := by
    unfold sdv4_Sr
    rw [sdv4_F_F]
  unfold pathLogRatio
  rw [← Finset.sum_neg_distrib, e1, hr]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sdyRevG, sdv4_F, sub_zero, sub_self, sdy_flip_flip]
  ring

/-- The log of the density is the path log-ratio. -/
lemma sdv4_log_rho {N : ℕ} (S : ℝ → Config N → Config N) (g : ℝ → Phase → ℝ) (t₀ : ℝ)
    (Z : Config N) :
    Real.log (sdvaRho S g t₀ Z) = pathLogRatio S g (g 0) t₀ (S (-t₀) Z) := by
  unfold sdvaRho
  rw [Real.log_exp]

/-- **H4, positions.**  For `Z = F (S t₀ Z₀)` the reversed flow runs back along the trajectory. -/
lemma sdv4_point {χ : ℝ → ℝ} {d : ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ d S) (t₀ : ℝ) (Z₀ : Config N) (s : ℝ) :
    sdv4_Sr S s (sdv4_F (S t₀ Z₀)) = sdv4_F (S (t₀ - s) Z₀) := by
  unfold sdv4_Sr
  rw [sdv4_F_F, ← hS.flow_add, show -s + t₀ = t₀ - s by ring]

/-- **H4, Vlasov coordinates.**  The coordinates `sdeξ` of the reversed data at `F (S t₀ Z₀)`. -/
lemma sdv4_xi {χ : ℝ → ℝ} {d : ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ d S) (t₀ : ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (Z₀ : Config N) (s : ℝ) (i : Fin N) :
    sdeξ (sdyRevΦ t₀ Φ) (sdv4_Sr S) s (sdv4_F (S t₀ Z₀)) i
      = sdyRevΦ t₀ Φ 0 s (sdyFlip (S (t₀ - s) Z₀ i)) := by
  simp only [sdeξ]
  rw [sdv4_point hS]
  rfl

end RieszChaos.ProofsB
