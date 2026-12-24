module
public import ThermalChaos.Stop.Moments
public import ThermalChaos.Stop.Velocity.Assembly
public import ThermalChaos.Stop.Velocity.RelEnergy
public import ThermalChaos.Stop.Shared.PairMeasurable
public import ThermalChaos.Stop.Shared.Path
public import ThermalChaos.Stop.Shared.MarkedPairAssembly
public import ThermalChaos.Infra.Flow.PathEvents
public import ThermalChaos.Infra.Torus.Bounds

/-! Step 4 of the velocity-integration plan: `work_estimate` (A7c, `eq:work`).
Helpers are prefixed `wk_`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- Measurability of the lifted configuration map `Y ↦ (fun l => lift g (Y l))`. -/
theorem wk_lift_meas (g : Geometry) (N : ℕ) :
    Measurable (fun Y : Config g N => fun l => ThermalChaos.lift g (Y l)) := by
  refine measurable_pi_iff.mpr (fun l => ?_)
  unfold ThermalChaos.lift
  exact ((measurable_subtypeVal.comp measurable_fst).comp (measurable_pi_apply l)).prodMk
    (measurable_snd.comp (measurable_pi_apply l))

/-- Measurability of the relative force along a configuration of positions and velocities. -/
theorem wk_relForce_meas (g : Geometry) (s : Sign) (N : ℕ) (i j : Fin N) :
    Measurable (fun Z : LiftConfig N => relForce g s Z i j) := by
  unfold relForce
  have hd : Measurable (fun Z : LiftConfig N => distance g (Z i).1 (Z j).1) := by
    have hp : Measurable (fun Z : LiftConfig N => ((Z i).1, (Z j).1)) :=
      ((measurable_fst.comp (measurable_pi_apply i)).prodMk
        (measurable_fst.comp (measurable_pi_apply j)))
    have hcont : Continuous (fun p : Pos × Pos => distance g p.1 p.2) := dist_continuous_pos g
    have hm : Measurable (fun p : Pos × Pos => distance g p.1 p.2) := hcont.measurable
    exact Measurable.comp (g := fun p : Pos × Pos => distance g p.1 p.2)
      (f := fun Z : LiftConfig N => ((Z i).1, (Z j).1)) hm hp
  have hc : Measurable (fun Z : LiftConfig N => (2 * s.val * q N) / (distance g (Z i).1 (Z j).1) ^ 3) :=
    measurable_const.div (hd.pow_const 3)
  have hrv : Measurable (fun Z : LiftConfig N => relVec g ((Z i).1 - (Z j).1)) := by
    cases g with
    | trap ω =>
      unfold relVec
      exact (measurable_fst.comp (measurable_pi_apply i)).sub
        (measurable_fst.comp (measurable_pi_apply j))
    | torus =>
      unfold relVec
      exact GreenProofs.gc_nearRep_measurable.comp
        (((measurable_fst.comp (measurable_pi_apply i)).sub
          (measurable_fst.comp (measurable_pi_apply j))))
  exact ((FlowProofs.fe_accel_meas g s N i).sub (FlowProofs.fe_accel_meas g s N j)).add (hc.smul hrv)

theorem workDensity_measurable (g : Geometry) (_hg : ValidGeometry g) (s : Sign) (N : ℕ) :
    Measurable (workDensity g s (N := N)) := by
  unfold workDensity
  refine Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_))
  have hw : Measurable (fun Y : Config g N => ‖(Y i).2 - (Y j).2‖) :=
    ((pmz_cfg_vel g i).sub (pmz_cfg_vel g j)).norm
  have hF : Measurable (fun Y : Config g N => ‖relForce g s (fun l => ThermalChaos.lift g (Y l)) i j‖) :=
    (wk_relForce_meas g s N i j).comp (wk_lift_meas g N) |>.norm
  exact Measurable.ite (measurableSet_le (pmz_pairDist_cfg g N i j) measurable_const)
    (ENNReal.measurable_ofReal.comp (hw.mul hF)) measurable_const

/-- Time integration of the pointwise work bound (`work_estimate` from `work_pointwise`):
`K(t) ≤ K(T)` for `t ≤ T`, `β(M + 2Me^{AT}) ≤ 3β M e^{AT} ≤ C' M e^{AT}` with `C' = max C (3β)`. -/
theorem wk_work_estimate_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (hpt : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M A' : ℝ, 1 ≤ M → 0 ≤ A' → ∀ t : ℝ, 0 ≤ t →
        stoppedExpect g s β a ρ M A' N t (workDensity g s) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A' t)) * (N:ℝ)^2 * (q N)^3)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
        ∫⁻ t in Icc 0 T, stoppedExpect g s β a ρ M A N t (workDensity g s) ≤
          ENNReal.ofReal (timeWeight C M A T * (N:ℝ)^2 * (q N)^3) := by
  obtain ⟨C, hC, N₀, hpt'⟩ := hpt
  refine ⟨max C (3 * β), lt_max_of_lt_left hC, N₀, fun T hT ρ heq N hN hN2 M hM => ?_⟩
  have hq0 : 0 ≤ (q N)^3 := by
    have : 0 ≤ q N := by unfold q; positivity
    positivity
  have hN0 : (0:ℝ) ≤ (N:ℝ)^2 := by positivity
  have hKmono : ∀ t ∈ Icc (0:ℝ) T, Kfun M A t ≤ Kfun M A T := by
    intro t ht
    unfold Kfun
    have hM0 : (0:ℝ) ≤ M := by linarith
    have : Real.exp (A * t) ≤ Real.exp (A * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hA)
    nlinarith
  have hbound : ∀ t ∈ Icc (0:ℝ) T,
      stoppedExpect g s β a ρ M A N t (workDensity g s) ≤
        ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A T)) * (N:ℝ)^2 * (q N)^3) := by
    intro t ht
    refine (hpt' ρ heq N hN hN2 M A hM hA t ht.1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hC0 : 0 ≤ C := hC.le
    have hE : Real.exp (β * (M + Kfun M A t)) ≤ Real.exp (β * (M + Kfun M A T)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hKmono t ht]) hβ.le)
    have hA1 : 0 ≤ C * (N:ℝ)^2 * (q N)^3 := by positivity
    calc C * Real.exp (β * (M + Kfun M A t)) * (N:ℝ)^2 * (q N)^3
        = (C * (N:ℝ)^2 * (q N)^3) * Real.exp (β * (M + Kfun M A t)) := by ring
      _ ≤ (C * (N:ℝ)^2 * (q N)^3) * Real.exp (β * (M + Kfun M A T)) :=
          mul_le_mul_of_nonneg_left hE hA1
      _ = C * Real.exp (β * (M + Kfun M A T)) * (N:ℝ)^2 * (q N)^3 := by ring
  calc ∫⁻ t in Icc 0 T, stoppedExpect g s β a ρ M A N t (workDensity g s)
      ≤ ∫⁻ _t in Icc 0 T, ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A T)) * (N:ℝ)^2 * (q N)^3) :=
        setLIntegral_mono' measurableSet_Icc hbound
    _ = ENNReal.ofReal (T * (C * Real.exp (β * (M + Kfun M A T)) * (N:ℝ)^2 * (q N)^3)) := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero,
          ENNReal.ofReal_mul hT]
        exact mul_comm _ _
    _ ≤ ENNReal.ofReal (timeWeight (max C (3 * β)) M A T * (N:ℝ)^2 * (q N)^3) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hCmax : C ≤ max C (3 * β) := le_max_left _ _
        have h3 : 3 * β ≤ max C (3 * β) := le_max_right _ _
        have hMe : 0 ≤ M * Real.exp (A * T) := by
          have : (0:ℝ) ≤ M := by linarith
          positivity
        have hE : Real.exp (β * (M + Kfun M A T)) ≤
            Real.exp (max C (3 * β) * M * Real.exp (A * T)) := by
          apply Real.exp_le_exp.2
          unfold Kfun
          have hM0 : (0:ℝ) ≤ M := by linarith
          have he1 : 1 ≤ Real.exp (A * T) := Real.one_le_exp (mul_nonneg hA hT)
          have hbM : 0 ≤ β * M := mul_nonneg hβ.le hM0
          have hmono : β * M * 1 ≤ β * M * Real.exp (A * T) :=
            mul_le_mul_of_nonneg_left he1 hbM
          have h3e : 3 * β * (M * Real.exp (A * T)) ≤
              max C (3 * β) * (M * Real.exp (A * T)) :=
            mul_le_mul_of_nonneg_right h3 hMe
          have hexp : β * (M + 2 * M * Real.exp (A * T)) ≤ 3 * β * (M * Real.exp (A * T)) := by
            nlinarith
          have hC' : 3 * β * (M * Real.exp (A * T)) = β * (3 * (M * Real.exp (A * T))) := by ring
          have hfin : max C (3 * β) * M * Real.exp (A * T) =
              max C (3 * β) * (M * Real.exp (A * T)) := by ring
          linarith
        unfold timeWeight
        have hX : 0 ≤ (N:ℝ)^2 * (q N)^3 := by positivity
        have hC0 : 0 ≤ C := hC.le
        have key : T * (C * Real.exp (β * (M + Kfun M A T))) ≤
            max C (3 * β) * (1 + T) * Real.exp (max C (3 * β) * M * Real.exp (A * T)) := by
          have hT1 : T ≤ 1 + T := by linarith
          have hEpos : 0 ≤ Real.exp (β * (M + Kfun M A T)) := (Real.exp_pos _).le
          have hCC : 0 ≤ max C (3 * β) := le_trans hC0 hCmax
          calc T * (C * Real.exp (β * (M + Kfun M A T)))
              ≤ (1 + T) * (max C (3 * β) * Real.exp (max C (3 * β) * M * Real.exp (A * T))) := by
                apply mul_le_mul hT1 _ (by positivity) (by positivity)
                exact mul_le_mul hCmax hE hEpos hCC
            _ = max C (3 * β) * (1 + T) * Real.exp (max C (3 * β) * M * Real.exp (A * T)) := by ring
        calc T * (C * Real.exp (β * (M + Kfun M A T)) * (N:ℝ)^2 * (q N)^3)
            = (T * (C * Real.exp (β * (M + Kfun M A T)))) * ((N:ℝ)^2 * (q N)^3) := by ring
          _ ≤ (max C (3 * β) * (1 + T) * Real.exp (max C (3 * β) * M * Real.exp (A * T))) *
              ((N:ℝ)^2 * (q N)^3) := mul_le_mul_of_nonneg_right key hX
          _ = max C (3 * β) * (1 + T) * Real.exp (max C (3 * β) * M * Real.exp (A * T)) *
              (N:ℝ)^2 * (q N)^3 := by ring

end ThermalChaos.StopProofs
