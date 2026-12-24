module
public import ThermalChaos.Stop.Smooth.Derivative
public import ThermalChaos.Stop.Smooth.VariationReal
public import ThermalChaos.Infra.Flow.Events

@[expose] public section
namespace ThermalChaos.StopSmoothProofs
open ThermalChaos ThermalChaos.FlowProofs ThermalChaos.GreenProofs MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

theorem ldotLift_continuous (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) :
    Continuous (fun Y : LiftConfig N => Ldot g a ρ (projectConfig g Y)) := by
  simp_rw [ldotLift_unwrapped]
  have hG := smooth_grad_cont (ge_smooth g hg a ha)
  have hR := row_gradient_continuous g hg Cρ a hCρ ha ρ hρ
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i hi
  apply continuous_finsetSum
  intro j hj
  exact ((hG.comp ((continuous_fst.comp (continuous_apply i)).sub (continuous_fst.comp (continuous_apply j)))).sub
    (hR.comp (continuous_fst.comp (continuous_apply i)))).inner (continuous_snd.comp (continuous_apply i))

theorem lvalLift_continuous (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) :
    Continuous (fun Y : LiftConfig N => LvalLift g a ρ Y) := by
  have hR : Continuous (smoothRowPotential g a ρ) :=
    continuous_iff_continuousAt.mpr fun x => (smoothRowPotential_gradient g hg Cρ a hCρ ha ρ hρ x).hasFDerivAt.continuousAt
  have hG := (ge_smooth g hg a ha).continuous
  simp_rw [lvalLift_unwrapped]
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i hi
  apply continuous_finsetSum
  intro j hj
  exact (((hG.comp ((continuous_fst.comp (continuous_apply i)).sub (continuous_fst.comp (continuous_apply j)))).sub
    (hR.comp (continuous_fst.comp (continuous_apply i)))).sub
    (hR.comp (continuous_fst.comp (continuous_apply j)))).add continuous_const

theorem L_exit_variation_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ a : ℝ)
    (hCρ : 0 < Cρ) (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (M A T : ℝ) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∀ Z ∈ exitEvent g s a ρ M A T N (fun t Y => Kfun M A t ≤ |Lval g a ρ (configPos Y)|),
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ stopTime g s a ρ M A Z = ENNReal.ofReal t ∧
        ENNReal.ofReal M ≤ ∫⁻ u in Icc 0 t,
          Set.indicator {u | A * Kfun M A u < |Ldot g a ρ (liveFlow g s u Z)|}
            (fun u => ENNReal.ofReal |Ldot g a ρ (liveFlow g s u Z)|) u := by
  intro Z hZ
  obtain ⟨hinit,t,ht,hT,hstop,hs,hexit⟩ := hZ
  refine ⟨t,ht,hT,hstop,?_⟩
  let ℓ := fun u => LvalLift g a ρ (liveLift g s u Z)
  let d := fun u => Ldot g a ρ (liveFlow g s u Z)
  have hc : ContinuousOn (fun u => liveLift g s u Z) (Icc 0 t) := by
    obtain ⟨_,S,htS,γ,hγ⟩ := hs
    let U := (t+S)/2
    have htU : t < U := by dsimp [U];linarith
    have hUS : U < S := by dsimp [U];linarith
    exact (fb_trajectory_restrict g hg s N Z U (ht.trans_lt htU) ⟨ht.trans htU.le,S,hUS,γ,hγ⟩).2.2.1.mono
      (Icc_subset_Icc le_rfl htU.le)
  have h0 : liveLift g s 0 Z = liftConfig g Z := by
    obtain ⟨_,S,htS,γ,hγ⟩ := hs
    have hγ' : TrajectoryOn g s (liftConfig g Z) S γ := hγ
    rw [liveLift_eq_liftFlow,fb_liftFlow_eq g hg s (liftConfig g Z) S γ hγ' 0 ⟨le_rfl,hγ.1.le⟩ ⟨le_rfl,S,hγ.1,γ,hγ'⟩,hγ'.2.1]
  have h0' : |ℓ 0| ≤ M := by
    change |LvalLift g a ρ (liveLift g s 0 Z)| ≤ M
    rw [h0]
    have he (i : Fin N) : wrap g (liftConfig g Z i).1 = (Z i).1 := by
      have hh := gf_proj_lift g (Z i)
      exact congrArg Prod.fst hh
    unfold LvalLift
    simp_rw [he]
    exact hinit.2.1
  have hℓ : ContinuousOn ℓ (Icc 0 t) := (lvalLift_continuous g hg Cρ a hCρ ha ρ hρ N).comp_continuousOn hc
  have hd : ContinuousOn d (Icc 0 t) := (ldotLift_continuous g hg Cρ a hCρ ha ρ hρ N).comp_continuousOn hc
  have hD (u : ℝ) (hu : u ∈ Ico 0 t) : HasDerivWithinAt ℓ (d u) (Ici u) u :=
    L_derivative_proof g hg s Cρ a hCρ ha ha' ρ hρ N hN Z u hu.1 (fe_survives_mono g s t u Z hs ⟨hu.1,hu.2.le⟩)
  have hlast : 2*M*Real.exp (A*t) ≤ |ℓ t| := by
    change 2*M*Real.exp (A*t) ≤ |LvalLift g a ρ (liveLift g s t Z)|
    rw [lvalLift_liveFlow]
    exact hexit
  exact lev_real ℓ d t M A ht hM hA hℓ hD hd h0' hlast

end ThermalChaos.StopSmoothProofs
