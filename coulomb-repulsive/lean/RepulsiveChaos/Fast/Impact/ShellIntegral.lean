module
public import RepulsiveChaos.Fast.Impact.ShellMeas

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

theorem shell_force_integral {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho c R L C K W : ℝ) (hR : 1 ≤ R) (hL : 0 ≤ L) (hC : 0 ≤ C) (hK : 1 ≤ K) (hW : 0 ≤ W)
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (hrow : ∀ τ ∈ Icc 0 (H*s), ∀ i : Fin n, (∑ j,shellQ p a H s rho c τ i j) ≤ L)
    (hgeom : ∀ τ ∈ Icc 0 (H*s), ∀ i j, 0 < goodDuration p a H s rho c τ i j →
      1/(K*goodDuration p a H s rho c τ i j) ≤ ‖scaledW a H τ i j‖ ∧ ‖scaledW a H τ i j‖ ≤ 2)
    (pred : ℝ → Fin n → Fin n → Prop)
    (hpred : ∀ τ ∈ Icc 0 (H*s), ∀ i l, pred τ i l →
      scaledR a H τ i l ≤ 2*R ∧ ‖scaledW a H τ i l‖ ≤ 1)
    (hshell : ∀ τ ∈ Icc 0 (H*s), ∀ i l, l ≠ i → pred τ i l →
      0 < scaledR a H τ i l ∧ Real.sqrt (scaledForce p a H τ i l/scaledR a H τ i l) ≤ W)
    (hCube : ∀ k : Fin 3, ∀ offset : Pos, (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal ((cubeMatrix p a (pressurePlane k) H τ b (cubeLabels a H τ (16*R) offset b Q)).det^(1/2:ℝ))) ≤
      ENNReal.ofReal (C*(16*R)*(stressJReal p a s)^(3/2:ℝ))) :
    (∫⁻ τ in Icc 0 (H*s), forceDirPart p a H s rho c pred τ) ≤
      ENNReal.ofReal (2304*L*C*K*W*R*(stressJReal p a s)^(3/2:ℝ)) := by
  calc
    _ ≤ ∫⁻ τ in Icc 0 (H*s), ENNReal.ofReal (K*W) *
      (∑ i,∑ j,∑ l,ENNReal.ofReal (shellTriple p a H s rho c τ pred i j l)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=H*s))] with τ hτ
      exact shell_force_pointwise p a ha.valid H s rho c τ K W hK hW pred (fun i j hd => (hgeom τ hτ i j hd).1) (hshell τ hτ)
    _ = ENNReal.ofReal (K*W)*(∫⁻ τ in Icc 0 (H*s), ∑ i,∑ j,∑ l,
          ENNReal.ofReal (shellTriple p a H s rho c τ pred i j l)) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (K*W)*ENNReal.ofReal (2304*L*C*R*(stressJReal p a s)^(3/2:ℝ)) :=
      mul_le_mul_right (shellTriple_grid_bound p a ha H s rho c R L C hR hL hC hH hs hrho hrow
        (fun τ hτ i j hd => (hgeom τ hτ i j hd).2) pred hpred hCube) _
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

end RepulsiveChaos
