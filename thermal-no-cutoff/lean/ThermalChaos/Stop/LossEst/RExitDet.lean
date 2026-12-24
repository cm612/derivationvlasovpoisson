module
public import ThermalChaos.Stop.Shared.LastExit
public import ThermalChaos.Stop.Shared.SpeedBig
public import ThermalChaos.Stop.Shared.Positions
public import ThermalChaos.Stop.Shared.RFlow
public import ThermalChaos.Stop.Shared.Path
public import ThermalChaos.Stop.Defs

/-! Gate E2b, ST-7.  Plan lemma `R_exit_det`: at an exit through `R ≥ 100` (with initial `R ≤ 50`), the big-R speed
integrates to at least `50/(C N²)` before the exit time.  Route: `last_exit_strict` for the last time `R ≤ 50`
before the exit, `R_lipschitz_flow` on that interval (increment `≥ 50`), and the speed set `{R > 50}` on `(s₁, t]`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem R_exit_det_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (ρ : Position g → ℝ) (M A T : ℝ), ∀ Z ∈ exitEvent g s a ρ M A T N
          (fun _ Y => 100 ≤ Rval g a (configPos Y)),
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ ENNReal.ofReal t ≤ stopTime g s a ρ M A Z ∧
          ENNReal.ofReal (50 / (C * (N:ℝ)^2)) ≤ ∫⁻ u in Icc 0 t, speedOnBigR g a ρ (liveFlow g s u Z) := by
  obtain ⟨Cf, hCf, hflow⟩ := R_lipschitz_flow_proof g hg s
  obtain ⟨Cp, hCp, hpos⟩ := R_lipschitz_positions g hg
  refine ⟨Cf, hCf, fun a ha ha' => ?_⟩
  obtain ⟨N₁, h1⟩ := hflow a ha ha'
  obtain ⟨N₂, h2⟩ := hpos a ha ha'
  refine ⟨max N₁ N₂, fun N hN hN2 ρ M A T Z hZ => ?_⟩
  have hN1 : N₁ ≤ N := le_of_max_le_left hN
  have hN2' : N₂ ≤ N := le_of_max_le_right hN
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨hI, te, hte0, hteT, hτ, hsurv, hc⟩ := hZ
  have hc' : 100 ≤ Rval g a (configPos (liveFlow g s te Z)) := hc
  have hR0 : Rval g a (configPos Z) ≤ 50 := hI.2.2.1
  have hte_pos : 0 < te := by
    rcases eq_or_lt_of_le hte0 with h | h
    · exfalso
      subst h
      rw [liveFlow_zero g hg s Z hsurv] at hc'
      linarith
    · exact h
  have hT := FlowProofs.fb_trajectory_restrict g hg s N Z te hte_pos hsurv
  have hs0 : survives g s 0 Z := ⟨le_rfl, te, hte_pos, _, hT⟩
  have hf0 : Rval g a (configPos (liveFlow g s 0 Z)) ≤ 50 := by
    rw [liveFlow_zero g hg s Z hs0]
    exact hR0
  have hfc : ContinuousOn (fun u => Rval g a (configPos (liveFlow g s u Z))) (Icc 0 te) :=
    R_flow_continuousOn g hg s a Z te hte_pos hsurv (Cp * (N:ℝ)^2)
      (fun X Y => h2 N hN2' hN2 X Y)
  obtain ⟨s₁, hs₁0, hs₁t, hfs, hgt⟩ := last_exit_strict
    (fun u => Rval g a (configPos (liveFlow g s u Z))) hte_pos.le hfc hf0
    (show (50:ℝ) < Rval g a (configPos (liveFlow g s te Z)) by linarith)
  have hfs' : Rval g a (configPos (liveFlow g s s₁ Z)) ≤ 50 := hfs
  have hflowb := h1 N hN1 hN2 Z s₁ te hs₁0 hs₁t.le hsurv
  have hbig : 50 ≤ Cf * (N:ℝ)^2 * ∫ u in Icc s₁ te, ∑ i, ‖(liveFlow g s u Z i).2‖ := by
    have := (le_abs_self _).trans hflowb
    linarith
  have hKpos : 0 < Cf * (N:ℝ)^2 := mul_pos hCf (pow_pos hNpos 2)
  have hdiv : 50 / (Cf * (N:ℝ)^2) ≤ ∫ u in Icc s₁ te, ∑ i, ‖(liveFlow g s u Z i).2‖ := by
    rw [div_le_iff₀ hKpos, mul_comm]
    exact hbig
  have hint : ∀ i : Fin N, IntegrableOn (fun u => ‖(liveFlow g s u Z i).2‖) (Icc s₁ te) := by
    intro i
    have hc2 : ContinuousOn (fun u => ‖(liveFlow g s u Z i).2‖) (Icc s₁ te) :=
      ((traj_vel_continuousOn g s (FlowProofs.liftConfig g Z) te (fun t => liveLift g s t Z) hT i).norm).mono
        (Icc_subset_Icc hs₁0 le_rfl)
    exact hc2.integrableOn_Icc
  have hintS : IntegrableOn (fun u => ∑ i, ‖(liveFlow g s u Z i).2‖) (Icc s₁ te) :=
    integrable_finsetSum Finset.univ (fun i _ => hint i)
  have hnonneg : ∀ u, 0 ≤ ∑ i, ‖(liveFlow g s u Z i).2‖ :=
    fun u => Finset.sum_nonneg (fun i _ => norm_nonneg _)
  refine ⟨te, hte_pos.le, hteT, hτ.ge, ?_⟩
  calc ENNReal.ofReal (50 / (Cf * (N:ℝ)^2))
      ≤ ENNReal.ofReal (∫ u in Icc s₁ te, ∑ i, ‖(liveFlow g s u Z i).2‖) :=
        ENNReal.ofReal_le_ofReal hdiv
    _ = ∫⁻ u in Icc s₁ te, ENNReal.ofReal (∑ i, ‖(liveFlow g s u Z i).2‖) :=
        ofReal_integral_eq_lintegral_ofReal hintS (ae_of_all _ hnonneg)
    _ = ∫⁻ u in Ioc s₁ te, ENNReal.ofReal (∑ i, ‖(liveFlow g s u Z i).2‖) :=
        (setLIntegral_congr Ioc_ae_eq_Icc).symm
    _ = ∫⁻ u in Ioc s₁ te, speedOnBigR g a ρ (liveFlow g s u Z) :=
        setLIntegral_congr_fun measurableSet_Ioc (fun u hu => by
          unfold speedOnBigR
          rw [if_pos (hgt u hu)]
          exact ENNReal.ofReal_sum_of_nonneg (f := fun i => ‖(liveFlow g s u Z i).2‖)
            (fun i _ => norm_nonneg _))
    _ ≤ ∫⁻ u in Icc 0 te, speedOnBigR g a ρ (liveFlow g s u Z) :=
        lintegral_mono_set (fun u hu => ⟨hs₁0.trans hu.1.le, hu.2⟩)

end ThermalChaos.StopProofs
