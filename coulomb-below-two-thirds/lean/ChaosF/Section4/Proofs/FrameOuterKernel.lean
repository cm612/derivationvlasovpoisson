module
public import ChaosF.Section4.StepDefs
public import ChaosF.Section5.Proofs.LightFarCatalogueRates
public import ChaosF.Section2.Proofs.ExtKernel
public import RepulsiveChaos.Likelihood.Outer.A04

@[expose] public section
namespace ChaosF.Proofs
open Set

/-- Auxiliary Part D radius parameter chosen solely so its averaging
radius equals the Part F radius R. This is not a change of physical
cutoff exponent or confidence scale. -/
noncomputable def frameOuterDelta : ℝ := 1-6*100194*eta

theorem frame_outer_tau (N : ℕ) : RepulsiveChaos.avgTau frameOuterDelta N=scTau N := by
  unfold RepulsiveChaos.avgTau frameOuterDelta scTau powScale eta
  congr 1
  norm_num

/-- Both regularisations coincide with the uncut kernel where the
outer radial factor is nonzero. Thus the already verified Part D
centred moment bounds can be reused at exactly the F radius. -/
theorem frame_outer_kernel {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (N : ℕ) (hN : 2≤N) :
    (fun x=>E.K N x-nearK E χ N x)=RepulsiveChaos.outerForce χ frameOuterDelta (1/2) N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hn _
  have hR : 0<scTau N := (future_step_scales N hN).2.1
  have hεR : E.ε N≤scTau N := by
    unfold Env.ε coreRadius scTau powScale
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta]; linarith [hE.beta.1])
  have heD : 0<RepulsiveChaos.coreRadius frameOuterDelta N := Real.rpow_pos_of_pos hn _
  have heDR : RepulsiveChaos.coreRadius frameOuterDelta N≤scTau N := by
    unfold RepulsiveChaos.coreRadius frameOuterDelta scTau powScale
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  funext x
  unfold nearK RepulsiveChaos.outerForce
  rw [frame_outer_tau]
  by_cases hx : ‖x‖≤scTau N
  · have hc : χ (‖x‖/scTau N)=1 := hχ.inner _ ((div_le_one hR).2 hx)
    simp [radialForce,hc]
  · have hxf : E.ε N≤‖x‖ := hεR.trans (not_le.mp hx).le
    have hxd : RepulsiveChaos.coreRadius frameOuterDelta N≤‖x‖ := heDR.trans (not_le.mp hx).le
    have he := xt_coreForce_far hE.cut hε hxf
    rw [←xt_K_eq] at he
    change E.K N x=CoulombCutoff.coulombKernel 1 x at he
    unfold radialForce
    rw [he,RepulsiveChaos.core_of_ge heD hxd]

end ChaosF.Proofs
