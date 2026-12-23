module

public import VPFPChaos.Infra.ODE.RegFlow
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The antilipschitz regularised flow and the preimage volume bound (blueprint B1)

For a globally `L`-Lipschitz force `F`, the map `z_0 ↦ regSol c F w z_0 t` is antilipschitz with constant
`exp((1 + L) t)` (`regSol_antilipschitz`): the two shifted solutions of the same non-autonomous ODE are
compared backwards in time by Gronwall's inequality (`dist_le_of_trajectories_ODE`, applied to the reversed
trajectories `s ↦ Ξ(t - s)`). Hence the preimages of sets under this map have volume bounded by a constant
times the volume of the set (`AntilipschitzWith.hausdorffMeasure_preimage_le` and the uniqueness of Haar
measure), with a constant uniform in the noise `w` and in `t ∈ [0, T]` (`regSol_preimage_volume_le_uniform`).
The blueprint statement `regSol_preimage_volume_le` follows from it.

Main declarations: `regSol_antilipschitz`, `regSol_preimage_volume_le_uniform`, `regSol_preimage_volume_le`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal

variable {N : ℕ}

/-- The components of `regSol` differ from those of the shifted solution `Ξ = solODE` by the same noise, which
cancels in the difference: the distances agree componentwise. -/
theorem regSol_pi_dist_eq (c : ℝ) (F : Config N → Fin N → Pos) (w : Fin N → C(ℝ≥0, Pos))
    (z0 z0' : Config N) (t : ℝ) (i : Fin N) :
    dist (regSol c F w z0 t i) (regSol c F w z0' t i) = dist (solODE c F w z0 t i) (solODE c F w z0' t i) := by
  simp only [regSol, Prod.dist_eq, dist_add_right]

/-- The shifted solutions are no further apart than the regularised ones. -/
theorem solODE_dist_le_regSol (c : ℝ) (F : Config N → Fin N → Pos) (w : Fin N → C(ℝ≥0, Pos))
    (z0 z0' : Config N) (t : ℝ) :
    dist (solODE c F w z0 t) (solODE c F w z0' t) ≤ dist (regSol c F w z0 t) (regSol c F w z0' t) := by
  refine (dist_pi_le_iff dist_nonneg).2 (fun i => ?_)
  rw [← regSol_pi_dist_eq]
  exact dist_le_pi_dist _ _ i

/-- Backward Gronwall: `dist(z_0, z_0') ≤ e^{(1+L)t} dist(Ξ_t, Ξ'_t)` for `t ≥ 0`, where `Ξ = solODE` from `z_0`. -/
theorem solODE_backward_dist {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F) (c : ℝ)
    (w : Fin N → C(ℝ≥0, Pos)) (z0 z0' : Config N) {t : ℝ} (ht : 0 ≤ t) :
    dist z0 z0' ≤ Real.exp (((1 + L : ℝ≥0) : ℝ) * t) *
      dist (solODE c F w z0 t) (solODE c F w z0' t) := by
  have hΞ := solODE_spec hF c w z0
  have hΞ' := solODE_spec hF c w z0'
  have hc := solODE_continuous hF c w z0
  have hc' := solODE_continuous hF c w z0'
  have hgr := dist_le_of_trajectories_ODE (E := Config N)
    (v := fun s => -regField c F w (t - s)) (K := 1 + L)
    (f := fun s => solODE c F w z0 (t - s)) (g := fun s => solODE c F w z0' (t - s))
    (a := 0) (b := t) (δ := dist (solODE c F w z0 t) (solODE c F w z0' t))
    (fun s => (regField_lipschitz hF c w (t - s)).neg)
    (hc.comp (continuous_const.sub continuous_id)).continuousOn
    (fun s _ => (HasDerivAt.comp_const_sub t s (hΞ.2 (t - s))).hasDerivWithinAt)
    (hc'.comp (continuous_const.sub continuous_id)).continuousOn
    (fun s _ => (HasDerivAt.comp_const_sub t s (hΞ'.2 (t - s))).hasDerivWithinAt)
    (le_of_eq (by simp only [sub_zero]))
  have h := hgr t ⟨ht, le_rfl⟩
  simp only [sub_self, hΞ.1, hΞ'.1, sub_zero] at h
  exact h.trans (le_of_eq (mul_comm _ _))

/-- **Antilipschitz flow** (paper-free, blueprint B1). For a globally `L`-Lipschitz force, the map
`z_0 ↦ regSol c F w z_0 t` (fixed noise `w`, `t ≥ 0`) is antilipschitz with constant `e^{(1+L)t}`. -/
theorem regSol_antilipschitz {L : ℝ≥0} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F) (c : ℝ)
    (w : Fin N → C(ℝ≥0, Pos)) {t : ℝ} (ht : 0 ≤ t) :
    AntilipschitzWith (Real.toNNReal (Real.exp ((1 + (L : ℝ)) * t))) (fun z0 : Config N => regSol c F w z0 t) := by
  refine AntilipschitzWith.of_le_mul_dist (fun z0 z0' => ?_)
  rw [Real.coe_toNNReal _ (Real.exp_nonneg _)]
  have hb := solODE_backward_dist hF c w z0 z0' ht
  have hd := solODE_dist_le_regSol c F w z0 z0' t
  have hexp : ((1 + L : ℝ≥0) : ℝ) = 1 + (L : ℝ) := by push_cast; ring
  rw [hexp] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hd (Real.exp_nonneg _))

/-- The volume on `Config N` is an additive Haar measure: it is the product measure of the Haar measures of
`Phase = Pos × Pos`, and the pi measure of Haar measures is Haar. -/
theorem config_volume_isAddHaarMeasure (N : ℕ) : (volume : Measure (Config N)).IsAddHaarMeasure := by
  have _hP : (volume : Measure Phase).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure Pos) (volume : Measure Pos)
  exact Measure.pi.isAddHaarMeasure (fun _ : Fin N => (volume : Measure Phase))

/-- The Hausdorff measure of dimension `dim Config N` is a constant multiple of the volume on `Config N`
(uniqueness of Haar measure, `Measure.isAddLeftInvariant_eq_smul`). -/
theorem hausdorff_eq_smul_volume (N : ℕ) :
    ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧
      ∀ A : Set (Config N), μH[((Module.finrank ℝ (Config N) : ℕ) : ℝ)] A = κ * volume A := by
  have _hvol := config_volume_isAddHaarMeasure N
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℝ≥0, 0 < k ∧
      μH[((Module.finrank ℝ (Config N) : ℕ) : ℝ)] = k • (volume : Measure (Config N)) :=
    ⟨Measure.addHaarScalarFactor (μH[((Module.finrank ℝ (Config N) : ℕ) : ℝ)]) volume,
      Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
      Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨(k : ℝ≥0∞), ENNReal.coe_ne_zero.2 hk0.ne', ENNReal.coe_ne_top, fun A => ?_⟩
  rw [hk, smul_apply, ENNReal.smul_def, smul_eq_mul]

/-- **Uniform preimage bound.** There is `Cv < ∞` such that, for every noise `w` and every `t ∈ [0, T]`,
`volume(Φ_{w,t}^{-1} s) ≤ Cv · volume s` for measurable `s`, where `Φ_{w,t} = regSol c F w · t`. -/
theorem regSol_preimage_volume_le_uniform {L : ℝ≥0} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) (T : ℝ) :
    ∃ Cv : ℝ≥0∞, Cv ≠ ⊤ ∧ ∀ w : Fin N → C(ℝ≥0, Pos), ∀ t ∈ Icc (0 : ℝ) T, ∀ s : Set (Config N),
      MeasurableSet s → volume ((fun z0 : Config N => regSol c F w z0 t) ⁻¹' s) ≤ Cv * volume s := by
  obtain ⟨κ, hκ0, hκtop, hκ⟩ := hausdorff_eq_smul_volume N
  have hd0 : (0 : ℝ) ≤ ((Module.finrank ℝ (Config N) : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨((Real.toNNReal (Real.exp ((1 + (L : ℝ)) * T)) : ℝ≥0) : ℝ≥0∞) ^
      ((Module.finrank ℝ (Config N) : ℕ) : ℝ), ENNReal.rpow_ne_top_of_nonneg hd0 ENNReal.coe_ne_top, ?_⟩
  intro w t ht s _
  have hAL := regSol_antilipschitz hF c w ht.1
  have hpre := hAL.hausdorffMeasure_preimage_le hd0 s
  rw [hκ, hκ] at hpre
  have hKle : Real.toNNReal (Real.exp ((1 + (L : ℝ)) * t)) ≤ Real.toNNReal (Real.exp ((1 + (L : ℝ)) * T)) :=
    Real.toNNReal_le_toNNReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
  have hpow : ((Real.toNNReal (Real.exp ((1 + (L : ℝ)) * t)) : ℝ≥0) : ℝ≥0∞) ^ ((Module.finrank ℝ (Config N) : ℕ) : ℝ) ≤
      ((Real.toNNReal (Real.exp ((1 + (L : ℝ)) * T)) : ℝ≥0) : ℝ≥0∞) ^ ((Module.finrank ℝ (Config N) : ℕ) : ℝ) :=
    ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 hKle) hd0
  have h2 : volume ((fun z0 : Config N => regSol c F w z0 t) ⁻¹' s) * κ ≤
      (((Real.toNNReal (Real.exp ((1 + (L : ℝ)) * t)) : ℝ≥0) : ℝ≥0∞) ^ ((Module.finrank ℝ (Config N) : ℕ) : ℝ) *
        volume s) * κ := by
    calc volume ((fun z0 : Config N => regSol c F w z0 t) ⁻¹' s) * κ
        = κ * volume ((fun z0 : Config N => regSol c F w z0 t) ⁻¹' s) := mul_comm _ _
      _ ≤ _ := hpre
      _ = _ := by ring
  have h3 := (ENNReal.mul_le_mul_iff_left hκ0 hκtop).1 h2
  exact h3.trans (mul_le_mul_of_nonneg_right hpow zero_le)

/-- **Preimage volume bound** (blueprint B1, `regSol_preimage_volume_le`): for fixed noise and `t ≥ 0` the image
of the law under `regSol c F w · t` has a bounded density, i.e. preimages of measurable sets have volume at most
`Cv` times the volume. -/
theorem regSol_preimage_volume_le {L : ℝ≥0} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F) (c : ℝ)
    (w : Fin N → C(ℝ≥0, Pos)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ Cv : ℝ≥0∞, Cv ≠ ⊤ ∧ ∀ s : Set (Config N), MeasurableSet s →
      volume ((fun z0 : Config N => regSol c F w z0 t) ⁻¹' s) ≤ Cv * volume s := by
  obtain ⟨Cv, hCv, h⟩ := regSol_preimage_volume_le_uniform hF c t
  exact ⟨Cv, hCv, fun s hs => h w t ⟨ht, le_rfl⟩ s hs⟩

end VPFPChaos
