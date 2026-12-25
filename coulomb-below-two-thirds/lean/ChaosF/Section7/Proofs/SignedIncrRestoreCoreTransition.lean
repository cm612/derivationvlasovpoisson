module

public import ChaosF.Section7.Proofs.SignedIncrRestoreCoreRegions
public import ChaosF.Section7.Proofs.SignedIncrRestoreCutoffJets
public import ChaosF.Section7.Proofs.SignedIncrAmplitudeProduct
public import ChaosF.Section6.Proofs.FrozenMeanCompactJets

@[expose] public section
namespace ChaosF.S7
open Set Metric Filter S6
open scoped Topology

/-- Uniform first and second derivatives of the unit core in the
transition annulus. No constant depends on the chosen cutoff profile. -/
theorem signed_incr_restore_core_transition (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ : ℝ → ℝ), Cutoff ζ → CutoffBound Cf ζ →
      ∀ x : Pos, 3/4 ≤ ‖x‖ → ‖x‖ ≤ 1 →
      ∀ j ≤ (2:ℕ), ‖iteratedFDeriv ℝ j (coreForce ζ 1) x‖ ≤ C := by
  let p (a : ℝ) (x : Pos) := ‖x‖^a • x
  let g : Pos → Pos := p (-3)
  let v : Pos → Pos := fun x => p (-sigmaStar) x-g x
  let U : Set Pos := {x | 1/2 < ‖x‖} ∩ {x | ‖x‖ < 2}
  let K : Set Pos := closedBall (0:Pos) 2 ∩ {x | 1/2 ≤ ‖x‖}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hUK : U ⊆ K := by
    intro x hx
    exact ⟨by simpa [mem_closedBall,dist_zero_right] using hx.2.le,show 1/2 ≤ ‖x‖ from (show 1/2 < ‖x‖ from hx.1).le⟩
  have hp (a : ℝ) (x : Pos) (hx : x ≠ 0) : ContDiffAt ℝ 2 (p a) x :=
    ((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  have hxK (x : Pos) (hx : x ∈ K) : x ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hx.2)
  have hG (x : Pos) (hx : x ∈ K) : ContDiffAt ℝ 2 g x := hp (-3) x (hxK x hx)
  have hV (x : Pos) (hx : x ∈ K) : ContDiffAt ℝ 2 v x :=
    (hp (-sigmaStar) x (hxK x hx)).sub (hG x hx)
  obtain ⟨D₀,hD₀,hGJ⟩ := frozen_uniform_jet_on_compact g K hK 2 2 le_rfl hG
  obtain ⟨D₁,hD₁,hVJ⟩ := frozen_uniform_jet_on_compact v K hK 2 2 le_rfl hV
  obtain ⟨B,hB,hcut⟩ := signed_incr_restore_cutoff_jets
  refine ⟨D₀+4*(B*Cf)*D₁,by positivity,?_⟩
  intro ζ hζ hζb x hx hy j hj
  let w : Pos → ℝ := fun x => ζ ‖x‖
  have hX : x ∈ U := ⟨show 1/2 < ‖x‖ by linarith,show ‖x‖ < 2 by linarith⟩
  have hw y (hy : y ∈ U) := hcut ζ Cf hCf hζ hζb y (show 1/2 ≤ ‖y‖ from (show 1/2 < ‖y‖ from hy.1).le)
  obtain ⟨hprod,hprodJ⟩ := signed_incr_smul_jet_budget w v U hU
    (B*Cf) D₁ (by positivity) hD₁
    (fun y hy => (hw y hy).1.contDiffWithinAt)
    (fun y hy => (hV y (hUK hy)).contDiffWithinAt)
    (fun y hy => (hw y hy).2) (fun y hy => hVJ y (hUK hy))
  have he : coreForce ζ 1 =ᶠ[𝓝 x] fun y => g y+w y • v y := by
    filter_upwards [hU.mem_nhds hX] with y hy
    exact signed_incr_restore_core_unit_formula ζ y (hxK y (hUK hy))
  have hj' : (j : WithTop ENat) ≤ 2 := by exact_mod_cast hj
  have hadd := fun_iteratedFDeriv_add_apply ((hG x (hUK hX)).of_le hj')
    ((hprod.contDiffAt (hU.mem_nhds hX)).of_le hj')
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds,hadd]
  exact (norm_add_le _ _).trans (add_le_add (hGJ x (hUK hX) j hj) (hprodJ x hX j hj))

end ChaosF.S7
