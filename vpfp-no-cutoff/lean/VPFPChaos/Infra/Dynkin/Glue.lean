module

public import VPFPChaos.Infra.Dynkin.Space
public import VPFPChaos.Infra.Dynkin.System
public import VPFPChaos.Infra.ODE.RegKernel
public import VPFPChaos.Infra.ODE.RegFlow
public import VPFPChaos.Infra.ODE.Measurability
public import VPFPChaos.Infra.ODE.OnePath
public import VPFPChaos.Infra.ODE.Uniqueness
public import VPFPChaos.Setting.Particles
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Probability.Process.Stopping

/-!
# Glue between the Dynkin probability space and the particle ODE (blueprint D11)

Blueprint `harness/blueprint/DYNKIN.md`, section D11. The regularised process is
`Zr t p = regSol (√(2σ)) (force with kernel Kt) p.2 (z0 p.1) t`, the solution of the globally
Lipschitz system of `Infra/ODE/RegFlow.lean`. The results:

* `IsRegProcess`: the integral equations of the regularised system, adapted to `filt`;
* `exists_regProcess` (O1): such a process exists, for every regularised kernel;
* `regProcess_eq_solOf` (O3): on a separated time interval the process is the particle solution;
* `stoppedSys_of_regProcess` (glue): the first `k` particles frozen at a stopping time form a
  `StoppedSys`.

The force is written `forceKt Kt N` (the blueprint's `forceReg Kt N`). The ODE file's
`VPFPChaos.forceReg I N ρ` is tied to the kernel `regKernel I ρ`, so it cannot be used for a
general `Kt`; `forceKt_regKernel` identifies the two. The separation predicate is the ODE's
`VPFPChaos.IsSep`.

Main declarations: `forceKt`, `IsRegProcess`, `exists_regProcess`, `regProcess_eq_solOf`,
`stoppedSys_of_regProcess`.
-/

@[expose] public section

namespace VPFPChaos.Dynkin

open CoulombCutoff MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped NNReal ENNReal

/-- The regularised mean-field force with the regularised kernel `Kt`:
`(1/N) ∑_{j ≠ i} Kt(x_i - x_j)` (blueprint `forceReg Kt N`). -/
noncomputable def forceKt (Kt : Pos → Pos) (N : ℕ) (z : Config N) (i : Fin N) : Pos :=
  ((N : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i, Kt ((z i).1 - (z j).1)

/-- The force with the kernel `regKernel I ρ` is the ODE file's `forceReg`. -/
theorem forceKt_regKernel (I : Interaction) (ρ : ℝ) (N : ℕ) (z : Config N) (i : Fin N) :
    forceKt (regKernel I ρ) N z i = forceReg I N ρ z i := rfl

/-- The regularised force depends only on the positions. -/
theorem forceKt_congr_pos (Kt : Pos → Pos) (N : ℕ) {z z' : Config N}
    (h : ∀ j, (z j).1 = (z' j).1) : forceKt Kt N z = forceKt Kt N z' := by
  funext i
  simp only [forceKt, h]

/-- The regularised force with a regularised kernel is globally Lipschitz. -/
theorem forceKt_lipschitz {I : Interaction} {ρ : ℝ} {Kt : Pos → Pos} (hK : RegKernel I ρ Kt)
    (N : ℕ) : ∃ L : ℝ≥0, LipschitzWith L (forceKt Kt N) := by
  obtain ⟨Lk, hLk⟩ := hK.lip
  refine ⟨Lk * 2, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
  have hd0 : (0 : ℝ) ≤ dist z z' := dist_nonneg
  have hLk0 : (0 : ℝ) ≤ (Lk : ℝ) := NNReal.coe_nonneg _
  have hpos : ∀ i, dist (z i).1 (z' i).1 ≤ dist z z' := fun i => by
    have h1 : dist (z i).1 (z' i).1 ≤ dist (z i) (z' i) := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    exact le_trans h1 (dist_le_pi_dist z z' i)
  refine (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) hd0)).2 (fun i => ?_)
  unfold forceKt
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))]
  have hterm : ∀ j ∈ Finset.univ.erase i,
      dist (Kt ((z i).1 - (z j).1)) (Kt ((z' i).1 - (z' j).1))
        ≤ (Lk : ℝ) * (2 * dist z z') := fun j _ => by
    refine le_trans (hLk.dist_le_mul _ _) (mul_le_mul_of_nonneg_left ?_ hLk0)
    refine le_trans (dist_sub_sub_le' _ _ _ _) ?_
    linarith [hpos i, hpos j]
  have hsum : dist (∑ j ∈ Finset.univ.erase i, Kt ((z i).1 - (z j).1))
      (∑ j ∈ Finset.univ.erase i, Kt ((z' i).1 - (z' j).1))
      ≤ ((Finset.univ.erase i).card : ℝ) * ((Lk : ℝ) * (2 * dist z z')) := by
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.univ.erase i, (Kt ((z i).1 - (z j).1) - Kt ((z' i).1 - (z' j).1))‖
        ≤ ∑ j ∈ Finset.univ.erase i, ‖Kt ((z i).1 - (z j).1) - Kt ((z' i).1 - (z' j).1)‖ :=
          norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase i, dist (Kt ((z i).1 - (z j).1)) (Kt ((z' i).1 - (z' j).1)) := by
          simp only [dist_eq_norm]
      _ ≤ ∑ j ∈ Finset.univ.erase i, (Lk : ℝ) * (2 * dist z z') :=
          Finset.sum_le_sum hterm
      _ = ((Finset.univ.erase i).card : ℝ) * ((Lk : ℝ) * (2 * dist z z')) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a := i)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hX : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg N)
  have hN : (N : ℝ)⁻¹ * (N : ℝ) ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos'
    · subst h0; simp
    · exact le_of_eq (inv_mul_cancel₀ (Nat.cast_pos.2 hpos').ne')
  have hXc : (N : ℝ)⁻¹ * ((Finset.univ.erase i).card : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hcard hX).trans hN
  have hQ : (0 : ℝ) ≤ (Lk : ℝ) * (2 * dist z z') := by positivity
  calc (N : ℝ)⁻¹ * dist (∑ j ∈ Finset.univ.erase i, Kt ((z i).1 - (z j).1))
          (∑ j ∈ Finset.univ.erase i, Kt ((z' i).1 - (z' j).1))
      ≤ (N : ℝ)⁻¹ * (((Finset.univ.erase i).card : ℝ) * ((Lk : ℝ) * (2 * dist z z'))) :=
        mul_le_mul_of_nonneg_left hsum hX
    _ = ((N : ℝ)⁻¹ * ((Finset.univ.erase i).card : ℝ)) * ((Lk : ℝ) * (2 * dist z z')) := by ring
    _ ≤ 1 * ((Lk : ℝ) * (2 * dist z z')) := mul_le_mul_of_nonneg_right hXc hQ
    _ = ((Lk * 2 : ℝ≥0) : ℝ) * dist z z' := by push_cast; ring

/-- **The regularised process** (blueprint D11): the integral equations of the regularised system
with kernel `Kt`, started from `z0 p.1` with noise `p.2`, the process adapted to `filt`. -/
structure IsRegProcess {U : Type*} [MeasurableSpace U] {N : ℕ} (Kt : Pos → Pos)
    (z0 : U → Config N) (σ : ℝ) (ν : Measure U) (W : Measure C(ℝ≥0, Pos))
    (Zr : ℝ≥0 → Samp U N → Config N) : Prop where
  /-- Each path is continuous in time. -/
  cont : ∀ p, Continuous fun t => Zr t p
  /-- The process at time `t` is `filt t`-measurable. -/
  adapted : ∀ t, Measurable[filt t] (Zr t)
  /-- The initial condition. -/
  start : ∀ p, Zr 0 p = z0 p.1
  /-- The position equation. -/
  position : ∀ᵐ p ∂(Pr ν W), ∀ (t : ℝ≥0) (i : Fin N), (Zr t p i).1 = (Zr 0 p i).1 +
    ∫ u in (0 : ℝ)..(t : ℝ), (Zr u.toNNReal p i).2
  /-- The velocity equation with the noise increment. -/
  velocity : ∀ᵐ p ∂(Pr ν W), ∀ (t : ℝ≥0) (i : Fin N), (Zr t p i).2 = (Zr 0 p i).2 +
    (∫ u in (0 : ℝ)..(t : ℝ), forceKt Kt N (Zr u.toNNReal p) i) +
    Real.sqrt (2 * σ) • (p.2 i t - p.2 i 0)

/-- The map `(z0, w) ↦ regSol` at a fixed time is continuous (from `regPath_continuous`). -/
theorem regSol_continuous_init {N : ℕ} {L : NNReal} {F : Config N → Fin N → Pos}
    (hF : LipschitzWith L F) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous fun q : Config N × (Fin N → C(ℝ≥0, Pos)) => regSol c F q.2 q.1 t :=
  (continuous_eval_const (⟨t, ⟨ht, le_rfl⟩⟩ : Icc (0 : ℝ) t)).comp
    (regPath_continuous hF c ht)

/-- Causality of the regularised solution: its value at time `t` only uses the noise on `[0,t]`. -/
theorem regSol_past {N : ℕ} {L : NNReal} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) (t : ℝ≥0) (w : Fin N → C(ℝ≥0, Pos)) (z0 : Config N) :
    regSol c F (fun i => stopPath t (w i)) z0 (t : ℝ) = regSol c F w z0 (t : ℝ) := by
  have hw : ∀ i, ∀ r ∈ Icc (0 : ℝ) (t : ℝ), noiseAt (stopPath t (w i)) r = noiseAt (w i) r := by
    intro i r hr
    have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    show (w i) (min r.toNNReal t) = (w i) r.toNNReal
    rw [min_eq_left hrt]
  exact regSol_eq_of_noise_eq hF c (fun i => stopPath t (w i)) w z0 hw ⟨t.2, le_rfl⟩

/-- On `[0, t]` the real time `u` is the coercion of `u.toNNReal`. -/
theorem coe_toNNReal_eqOn (t : ℝ≥0) :
    Set.EqOn (fun u : ℝ => ((u.toNNReal : ℝ≥0) : ℝ)) id (Set.uIcc 0 (t : ℝ)) := by
  intro u hu
  rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hu
  exact Real.coe_toNNReal u hu.1

/-- **O1.** The regularised process exists for every regularised kernel and every measurable
initial datum (blueprint `exists_regProcess`; the process is defined pathwise by `regSol`, its
adaptedness from causality and the measurability of `(z0, w) ↦ regSol`). -/
theorem exists_regProcess {U : Type*} [MeasurableSpace U] {N : ℕ} (I : Interaction) {ρ : ℝ}
    {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) {ν : Measure U} [IsFiniteMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (_hW : IsWienerMeasure W) (z0 : U → Config N)
    (hz0 : Measurable z0) :
    ∃ Zr : ℝ≥0 → Samp U N → Config N, IsRegProcess Kt z0 I.σ ν W Zr := by
  obtain ⟨L, hL⟩ := forceKt_lipschitz hK N
  refine ⟨fun t p => regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) (t : ℝ), ?_⟩
  refine
    { cont := fun p => (regSol_continuous hL _ p.2 (z0 p.1)).comp NNReal.continuous_coe
      adapted := fun t => ?_
      start := fun p => ?_
      position := Filter.Eventually.of_forall fun p t i => ?_
      velocity := Filter.Eventually.of_forall fun p t i => ?_ }
  · -- adaptedness: the process at time `t` is a measurable function of the past at time `t`
    have hGm : Measurable fun q : Samp U N =>
        regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) q.2 (z0 q.1) (t : ℝ) :=
      (regSol_continuous_init hL _ (t := (t : ℝ)) t.2).measurable.comp
        ((hz0.comp measurable_fst).prodMk measurable_snd)
    show Measurable[filt t] fun p : Samp U N =>
        regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) (t : ℝ)
    have hfun : (fun p : Samp U N => regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) (t : ℝ))
        = (fun q : Samp U N => regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) q.2 (z0 q.1) (t : ℝ))
          ∘ past t := by
      funext p
      exact (regSol_past hL _ t p.2 (z0 p.1)).symm
    rw [hfun]
    exact hGm.comp (comap_measurable (past t))
  · show regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) ((0 : ℝ≥0) : ℝ) = z0 p.1
    rw [NNReal.coe_zero]
    exact regSol_zero hL _ p.2 (z0 p.1)
  · -- position equation
    show (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) (t : ℝ) i).1 =
      (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) ((0 : ℝ≥0) : ℝ) i).1 +
        ∫ u in (0 : ℝ)..(t : ℝ),
          (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) ((u.toNNReal : ℝ≥0) : ℝ) i).2
    rw [NNReal.coe_zero, regSol_zero hL _ p.2 (z0 p.1),
      regSol_position hL _ p.2 (z0 p.1) i (t : ℝ)]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu' := hu
    rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hu'
    simp only [Real.coe_toNNReal u hu'.1]
  · -- velocity equation
    show (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) (t : ℝ) i).2 =
      (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) ((0 : ℝ≥0) : ℝ) i).2 +
        (∫ u in (0 : ℝ)..(t : ℝ),
          forceKt Kt N (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1)
            ((u.toNNReal : ℝ≥0) : ℝ)) i) +
        Real.sqrt (2 * I.σ) • (p.2 i t - p.2 i 0)
    have hn : noiseInc (Real.sqrt (2 * I.σ)) p.2 (t : ℝ) i =
        Real.sqrt (2 * I.σ) • (p.2 i t - p.2 i 0) := by
      simp only [noiseInc, noiseAt, Real.toNNReal_coe, Real.toNNReal_zero]
    have hint : (∫ u in (0 : ℝ)..(t : ℝ),
          forceKt Kt N (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1)
            ((u.toNNReal : ℝ≥0) : ℝ)) i) =
        ∫ u in (0 : ℝ)..(t : ℝ), forceKt Kt N (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2
          (z0 p.1) u) i := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have h := coe_toNNReal_eqOn t hu
      simp only [id] at h
      simp only [h]
    rw [NNReal.coe_zero, regSol_zero hL _ p.2 (z0 p.1),
      regSol_velocity hL (fun z z' h => forceKt_congr_pos Kt N h) _ p.2 (z0 p.1) i (t : ℝ),
      hint, hn]

/-- Off the singular set the regularised force is the particle force (on a separated
configuration). -/
theorem forceKt_eq_force {I : Interaction} {ρ : ℝ} {Kt : Pos → Pos} (hK : RegKernel I ρ Kt)
    {N : ℕ} {z : Config N} (h : ∀ i j, i ≠ j → ρ < perDist I ((z i).1 - (z j).1)) (i : Fin N) :
    forceKt Kt N z i = force I N z i := by
  unfold forceKt force
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  exact hK.eq_off _ (fun y hy => le_perDist_iff.1 (h i j hij).le y hy)

/-- A deterministic criterion: a continuous path that solves the regularised integral equations
and is separated on `[0,T]` (with `ρ > 0`) is a particle solution on `[0,T]`. -/
theorem isParticleSol_of_forceKt {I : Interaction} {ρ : ℝ} {Kt : Pos → Pos}
    (hK : RegKernel I ρ Kt) (hρ : 0 < ρ) {N : ℕ} {w : Fin N → C(ℝ≥0, Pos)}
    {z0 : Config N} {T : ℝ≥0} {Y : ℝ → Config N} (hY : Continuous Y)
    (hY0 : Y 0 = z0)
    (hsep : ∀ s ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ρ < perDist I ((Y s i).1 - (Y s j).1))
    (hpos : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, (Y t i).1 = (z0 i).1 + ∫ s in (0 : ℝ)..t, (Y s i).2)
    (hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, (Y t i).2 = (z0 i).2 +
      (∫ s in (0 : ℝ)..t, forceKt Kt N (Y s) i) + Real.sqrt (2 * I.σ) • noiseAt (w i) t) :
    IsParticleSol I w z0 T Y := by
  obtain ⟨L, hL⟩ := forceKt_lipschitz hK N
  have hforce : ∀ s ∈ Icc (0 : ℝ) T, ∀ i, forceKt Kt N (Y s) i = force I N (Y s) i :=
    fun s hs i => forceKt_eq_force hK (fun i j hij => hsep s hs i j hij) i
  have hc : ∀ i, Continuous fun s => forceKt Kt N (Y s) i := fun i =>
    (continuous_apply i).comp ((hL.continuous).comp hY)
  refine
    { continuousOn := hY.continuousOn
      start := hY0
      mem_collisionFree := ?_
      intervalIntegrable_force := ?_
      position := fun i t ht => hpos i t ht
      velocity := ?_ }
  · intro t ht i j hij hmem
    have h := hsep t ht i j hij
    rw [perDist_eq_zero hmem] at h
    linarith [hρ]
  · intro i
    refine IntervalIntegrable.congr ?_ ((hc i).intervalIntegrable 0 T)
    intro s hs
    rw [Set.uIoc_of_le (NNReal.coe_nonneg T)] at hs
    exact hforce s ⟨hs.1.le, hs.2⟩ i
  · intro i t ht
    have hint : (∫ s in (0 : ℝ)..t, forceKt Kt N (Y s) i) =
        ∫ s in (0 : ℝ)..t, force I N (Y s) i := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.1] at hs
      exact hforce s ⟨hs.1, hs.2.trans ht.2⟩ i
    rw [hvel i t ht, hint]

/-- A continuous separated path on `[0,T]` stays separated on a slightly longer interval
(compactness of `[0,T]`). -/
theorem exists_sep_extension {N : ℕ} (I : Interaction) {ρ : ℝ} {Y : ℝ → Config N}
    (hY : Continuous Y) {T : ℝ≥0}
    (hsep0 : ∀ s ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ρ < perDist I ((Y s i).1 - (Y s j).1)) :
    ∃ T' : ℝ≥0, T < T' ∧ ∀ s ∈ Icc (0 : ℝ) T', ∀ i j, i ≠ j →
      ρ < perDist I ((Y s i).1 - (Y s j).1) := by
  have hcij : ∀ i j : Fin N, Continuous fun s : ℝ => perDist I ((Y s i).1 - (Y s j).1) := by
    intro i j
    refine (perDist_lipschitz I).continuous.comp ?_
    refine Continuous.sub ?_ ?_
    · exact (continuous_fst.comp (continuous_apply i)).comp hY
    · exact (continuous_fst.comp (continuous_apply j)).comp hY
  have hSo : IsOpen {s : ℝ | ∀ i j, i ≠ j → ρ < perDist I ((Y s i).1 - (Y s j).1)} := by
    have heq : {s : ℝ | ∀ i j, i ≠ j → ρ < perDist I ((Y s i).1 - (Y s j).1)} =
        ⋂ i, ⋂ j, {s : ℝ | i ≠ j → ρ < perDist I ((Y s i).1 - (Y s j).1)} := by
      ext s; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ne_eq, not_false_eq_true, true_implies]
      exact isOpen_lt continuous_const (hcij i j)
  have hIcc : Icc (0 : ℝ) T ⊆ {s : ℝ | ∀ i j, i ≠ j → ρ < perDist I ((Y s i).1 - (Y s j).1)} :=
    fun s hs => hsep0 s hs
  obtain ⟨δ, hδ, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hSo hIcc
  have hval : ((Real.toNNReal ((T : ℝ) + δ / 2) : ℝ≥0) : ℝ) = (T : ℝ) + δ / 2 :=
    Real.coe_toNNReal _ (by positivity)
  refine ⟨Real.toNNReal ((T : ℝ) + δ / 2), ?_, ?_⟩
  · apply NNReal.coe_lt_coe.1
    rw [hval]
    linarith
  · intro s hs i j hij
    have hsS : s ∈ Metric.thickening δ (Icc (0 : ℝ) T) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨min s T, ⟨le_min hs.1 (NNReal.coe_nonneg T), min_le_right _ _⟩, ?_⟩
      have hs2 := hs.2
      rw [hval] at hs2
      rcases le_total s T with h1 | h1
      · rw [min_eq_left h1, dist_self]
        exact hδ
      · rw [min_eq_right h1, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h1)]
        linarith
    exact (hthick hsS) i j hij

/-- Almost every noise path vanishes at time `0`, for the product law `Pr ν W`. -/
theorem ae_noise_start {U : Type*} [MeasurableSpace U] {N : ℕ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) :
    ∀ᵐ p ∂(Pr ν W : Measure (Samp U N)), ∀ i, p.2 i 0 = 0 := by
  haveI : IsProbabilityMeasure W := hW.isProbabilityMeasure
  have h1 : ∀ᵐ w ∂(Measure.pi fun _ : Fin N => W), ∀ i, w i 0 = 0 := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => W) i).ae (wiener_ae_zero hW)
  exact (Measure.quasiMeasurePreserving_snd (μ := ν)
    (ν := Measure.pi fun _ : Fin N => W)).ae h1

/-- **O3.** Almost surely, while the regularised process is separated on `[0,T]` (and `ρ > 0`),
`T` is below the lifetime and the particle solution equals the process (blueprint
`regProcess_eq_solOf`; the process is compared with the particle solution through its own
integral equations, so no uniqueness for the regularised system is needed). -/
theorem regProcess_eq_solOf {U : Type*} [MeasurableSpace U] {N : ℕ} (I : Interaction)
    {ρ : ℝ} {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) (hρ : 0 < ρ) {ν : Measure U}
    [IsFiniteMeasure ν] {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) {z0 : U → Config N}
    {Zr : ℝ≥0 → Samp U N → Config N} (hZ : IsRegProcess Kt z0 I.σ ν W Zr) :
    ∀ᵐ p ∂(Pr ν W), ∀ T : ℝ≥0, (∀ t ≤ T, IsSep I ρ (Zr t p)) →
      ((T : ℝ≥0∞) < lifetime I p.2 (z0 p.1) ∧
        ∀ (h : (T : ℝ≥0∞) < lifetime I p.2 (z0 p.1)) (t : ℝ≥0), t ≤ T →
          solOf I h t = Zr t p) := by
  filter_upwards [hZ.position, hZ.velocity, ae_noise_start (N := N) (ν := ν) hW] with p hpos hvel hw0
    T hsepT
  set Y : ℝ → Config N := fun s => Zr s.toNNReal p with hYdef
  have hYc : Continuous Y := (hZ.cont p).comp continuous_real_toNNReal
  have hY0 : Y 0 = z0 p.1 := by
    show Zr (0 : ℝ).toNNReal p = z0 p.1
    rw [Real.toNNReal_zero]
    exact hZ.start p
  have hsepY : ∀ s ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ρ < perDist I ((Y s i).1 - (Y s j).1) := by
    intro s hs i j hij
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hs.2
    exact (isSep_iff_perDist I ρ (Zr s.toNNReal p)).1 (hsepT _ hsT) i j hij
  have hposY : ∀ i (t : ℝ), 0 ≤ t → (Y t i).1 = (z0 p.1 i).1 + ∫ s in (0 : ℝ)..t, (Y s i).2 := by
    intro i t ht
    have h := hpos t.toNNReal i
    rw [Real.coe_toNNReal t ht, hZ.start p] at h
    exact h
  have hvelY : ∀ i (t : ℝ), 0 ≤ t → (Y t i).2 = (z0 p.1 i).2 +
      (∫ s in (0 : ℝ)..t, forceKt Kt N (Y s) i) + Real.sqrt (2 * I.σ) • noiseAt (p.2 i) t := by
    intro i t ht
    have h := hvel t.toNNReal i
    rw [Real.coe_toNNReal t ht, hZ.start p, hw0 i, sub_zero] at h
    exact h
  have hsol : ∀ T' : ℝ≥0, (∀ s ∈ Icc (0 : ℝ) T', ∀ i j, i ≠ j →
      ρ < perDist I ((Y s i).1 - (Y s j).1)) → IsParticleSol I p.2 (z0 p.1) T' Y :=
    fun T' hs' => isParticleSol_of_forceKt hK hρ hYc hY0 hs'
      (fun i t ht => hposY i t ht.1) (fun i t ht => hvelY i t ht.1)
  obtain ⟨T', hTT', hsepT'⟩ := exists_sep_extension I hYc hsepY
  have hlt : (T : ℝ≥0∞) < lifetime I p.2 (z0 p.1) :=
    lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hTT')
      (le_iSup_of_le T' (le_iSup_of_le ⟨Y, hsol T' hsepT'⟩ le_rfl))
  refine ⟨hlt, fun h t ht => ?_⟩
  have hsolOf := solOf_spec I h
  have hYT := hsol T hsepY
  have heq := isParticleSol_unique I hsolOf hYT (t : ℝ) ⟨NNReal.coe_nonneg t, by exact_mod_cast ht⟩
  rw [heq]
  show Zr (t : ℝ).toNNReal p = Zr t p
  rw [Real.toNNReal_coe]

/-! ### The stopped system -/

open Classical

/-- The filtration `filt` of the sample space, as a Mathlib `Filtration`. -/
noncomputable def sampFilt (U : Type*) [MeasurableSpace U] (N : ℕ) :
    MeasureTheory.Filtration ℝ≥0 (inferInstance : MeasurableSpace (Samp U N)) :=
  ⟨fun t => filt t, fun _ _ h => filt_mono h, fun t => filt_le t⟩

/-- `toNNReal` of a finite extended real is below `s` iff the value is. -/
theorem toNNReal_le_iff_coe' {m : ℝ≥0∞} (hm : m ≠ ⊤) (s : ℝ≥0) :
    m.toNNReal ≤ s ↔ m ≤ (s : ℝ≥0∞) := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hm]

/-- `stopT ζ 0 = 0`. -/
theorem stopT_zero' (ζ' : ℝ≥0∞) : stopT ζ' 0 = 0 := by
  unfold stopT
  simp

/-- `stopT ζ t ≤ t`. -/
theorem stopT_le' (ζ' : ℝ≥0∞) (t : ℝ≥0) : stopT ζ' t ≤ t :=
  (toNNReal_le_iff_coe' (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)) t).2
    (min_le_left _ _)

/-- `t ↦ stopT ζ t` is continuous. -/
theorem stopT_continuous' (ζ' : ℝ≥0∞) : Continuous fun t : ℝ≥0 => stopT ζ' t := by
  have hc : Continuous fun t : ℝ≥0 => min (t : ℝ≥0∞) ζ' :=
    ENNReal.continuous_coe.min continuous_const
  have hne : ∀ t : ℝ≥0, min (t : ℝ≥0∞) ζ' ∈ {a : ℝ≥0∞ | a ≠ ⊤} := fun t =>
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  exact ContinuousOn.comp_continuous ENNReal.continuousOn_toNNReal hc hne

/-- `stopT ζ t = ζ.toNNReal` when `ζ ≤ t`. -/
theorem stopT_eq_of_le' {ζ' : ℝ≥0∞} {t : ℝ≥0} (h : ζ' ≤ (t : ℝ≥0∞)) :
    stopT ζ' t = ζ'.toNNReal := by
  unfold stopT
  rw [min_eq_right h]

/-- `stopT ζ t = t` when `t < ζ`. -/
theorem stopT_of_lt' {ζ' : ℝ≥0∞} {t : ℝ≥0} (h : (t : ℝ≥0∞) < ζ') : stopT ζ' t = t := by
  unfold stopT
  rw [min_eq_left h.le, ENNReal.toNNReal_coe]

/-- A map into `Fin k → β` is measurable for a given σ-algebra if each coordinate is. -/
theorem measurable_fn_fin {α β : Type*} {m : MeasurableSpace α} [MeasurableSpace β] {k : ℕ}
    {f : α → Fin k → β} (h : ∀ i : Fin k, Measurable[m] fun a => f a i) : Measurable[m] f :=
  @Measurable.of_eval α (Fin k) (fun _ => β) m (fun _ => inferInstance) f h

/-- A stopping time is measurable in the ambient σ-algebra. -/
theorem measurable_stopTime' {U : Type*} [MeasurableSpace U] {N : ℕ} {ζ' : Samp U N → ℝ≥0∞}
    (hstop : IsStopTime ζ') : Measurable ζ' := by
  refine measurable_of_Iic fun x => ?_
  by_cases hx : x = ⊤
  · subst hx
    simp
  · have hx' : x = ((x.toNNReal : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_toNNReal hx).symm
    have hs : MeasurableSet ({p | ζ' p ≤ (x.toNNReal : ℝ≥0∞)}) :=
      filt_le _ _ (hstop _)
    rw [hx']
    exact hs

/-- The stopped time `stopT ζ t` is a stopping time for `sampFilt`. -/
theorem isStoppingTime_stopT' {U : Type*} [MeasurableSpace U] {N : ℕ} {ζ' : Samp U N → ℝ≥0∞}
    (hstop : IsStopTime ζ') (t : ℝ≥0) :
    MeasureTheory.IsStoppingTime (sampFilt U N)
      (fun p => ((stopT (ζ' p) t : ℝ≥0) : WithTop ℝ≥0)) := by
  intro s
  have hset : {p : Samp U N | ((stopT (ζ' p) t : ℝ≥0) : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} =
      {p | (t : ℝ≥0∞) ≤ (s : ℝ≥0∞) ∨ ζ' p ≤ (s : ℝ≥0∞)} := by
    ext p
    simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe]
    unfold stopT
    rw [toNNReal_le_iff_coe' (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)) s,
      min_le_iff]
  show MeasurableSet[filt s]
    {p : Samp U N | ((stopT (ζ' p) t : ℝ≥0) : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)}
  rw [hset]
  by_cases h : (t : ℝ≥0∞) ≤ (s : ℝ≥0∞)
  · have : {p : Samp U N | (t : ℝ≥0∞) ≤ (s : ℝ≥0∞) ∨ ζ' p ≤ (s : ℝ≥0∞)} = univ := by
      ext p; simp [h]
    rw [this]
    exact MeasurableSet.univ
  · have : {p : Samp U N | (t : ℝ≥0∞) ≤ (s : ℝ≥0∞) ∨ ζ' p ≤ (s : ℝ≥0∞)} =
        {p | ζ' p ≤ (s : ℝ≥0∞)} := by
      ext p; simp [h]
    rw [this]
    exact hstop s

/-- A bounded measurable function is interval integrable on `[x, y]` (Banach-valued). -/
theorem intervalIntegrable_of_bdd' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ → E} (hf : Measurable f) {B x y : ℝ} (hxy : x ≤ y)
    (hB : ∀ u ∈ Icc x y, ‖f u‖ ≤ B) : IntervalIntegrable f volume x y := by
  rw [intervalIntegrable_iff, Set.uIoc_of_le hxy]
  refine Measure.integrableOn_of_bounded (M := B) (by simp) hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact hB u ⟨hu.1.le, hu.2⟩

/-- The live integrand of a continuous function is interval integrable. -/
theorem live_intervalIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ζ' : ℝ≥0∞} {g : ℝ → E} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun u => if live ζ' u then g u else 0) volume a b := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hg.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB a ⟨le_rfl, hab⟩)
  have hm : Measurable fun u : ℝ => if live ζ' u then g u else 0 :=
    Measurable.ite (measurableSet_lt (Measurable.coe_nnreal_ennreal measurable_real_toNNReal)
      measurable_const) hg.measurable measurable_const
  refine intervalIntegrable_of_bdd' hm hab (B := B) (fun u hu => ?_)
  split_ifs
  · exact hB u hu
  · simpa using hB0

/-- Nested live indicators collapse on the live set. -/
theorem live_ite_ite {E : Type*} [AddCommGroup E] {ζ' : ℝ≥0∞} (u : ℝ) (F : ℝ → E) :
    (if live ζ' u then (if (u.toNNReal : ℝ≥0∞) < ζ' then F u else 0) else 0) =
      if live ζ' u then F u else 0 := by
  by_cases h : live ζ' u
  · have h' : (u.toNNReal : ℝ≥0∞) < ζ' := h
    simp only [h, h', ↓reduceIte]
  · simp only [h, ↓reduceIte]

/-- On the live set, the stopped path and the path agree at `u`. -/
theorem live_stopT_congr {E : Type*} [AddCommGroup E] {ζ' : ℝ≥0∞} (u : ℝ) (G : ℝ≥0 → E) :
    (if live ζ' u then G (stopT ζ' u.toNNReal) else 0) = if live ζ' u then G u.toNNReal else 0 := by
  by_cases h : live ζ' u
  · have h' : (u.toNNReal : ℝ≥0∞) < ζ' := h
    simp only [h, ↓reduceIte, stopT_of_lt' h']
  · simp only [h, ↓reduceIte]

/-- **Live integral identity.** The live part of `[0,t]` integrates to the integral over `[0, t ∧ ζ]`. -/
theorem live_integral_stopT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ζ' : ℝ≥0∞} (t : ℝ≥0) {g : ℝ → E} (hg : Continuous g) :
    ∫ u in (0 : ℝ)..(t : ℝ), (if live ζ' u then g u else 0) =
      ∫ u in (0 : ℝ)..((stopT ζ' t : ℝ≥0) : ℝ), g u := by
  set τ : ℝ≥0 := stopT ζ' t with hτdef
  have hτt : τ ≤ t := stopT_le' ζ' t
  have hτt' : (τ : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.2 hτt
  have hτ0 : (0 : ℝ) ≤ (τ : ℝ) := NNReal.coe_nonneg τ
  have hτcoe : ((τ : ℝ≥0) : ℝ≥0∞) = min (t : ℝ≥0∞) ζ' :=
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (live_intervalIntegrable (ζ' := ζ') hg (a := 0) (b := (τ : ℝ)) hτ0)
    (live_intervalIntegrable (ζ' := ζ') hg (a := (τ : ℝ)) (b := (t : ℝ)) hτt')
  rw [← hsplit]
  have hA : ∫ u in (0 : ℝ)..(τ : ℝ), (if live ζ' u then g u else 0) =
      ∫ u in (0 : ℝ)..(τ : ℝ), g u := by
    rw [intervalIntegral.integral_of_le hτ0, intervalIntegral.integral_of_le hτ0,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hlive : live ζ' u := by
      have h1 : ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < ((τ : ℝ≥0) : ℝ≥0∞) := by
        apply ENNReal.coe_lt_coe.2
        apply (NNReal.coe_lt_coe).1
        rw [Real.coe_toNNReal u hu.1.le]
        exact hu.2
      unfold live
      rw [hτcoe] at h1
      exact lt_of_lt_of_le h1 (min_le_right _ _)
    simp only [hlive, ↓reduceIte]
  have hB : ∫ u in (τ : ℝ)..(t : ℝ), (if live ζ' u then g u else 0) = 0 := by
    rw [intervalIntegral.integral_of_le hτt', integral_Ioc_eq_integral_Ioo]
    have hzero : ∀ u ∈ Ioo (τ : ℝ) (t : ℝ), (if live ζ' u then g u else 0) = 0 := by
      intro u hu
      have hnl : ¬ live ζ' u := by
        intro hlive
        have hu0 : (0 : ℝ) ≤ u := (NNReal.coe_nonneg τ).trans hu.1.le
        have h1 : ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < min (t : ℝ≥0∞) ζ' := by
          apply lt_min
          · apply ENNReal.coe_lt_coe.2
            apply NNReal.coe_lt_coe.1
            rw [Real.coe_toNNReal u hu0]
            exact hu.2
          · exact hlive
        rw [← hτcoe] at h1
        have h2 : (u.toNNReal : ℝ≥0) < τ := ENNReal.coe_lt_coe.1 h1
        have h3 : u < (τ : ℝ) := by
          have := NNReal.coe_lt_coe.2 h2
          rwa [Real.coe_toNNReal u hu0] at this
        exact absurd hu.1 (not_lt.2 h3.le)
      simp [hnl]
    rw [setIntegral_congr_fun measurableSet_Ioo (fun u hu => hzero u hu)]
    simp
  rw [hA, hB, add_zero]

/-- The force bound: `‖forceKt Kt N z i‖ ≤ B` when the kernel is bounded by `B ≥ 0`. -/
theorem forceKt_norm_le (Kt : Pos → Pos) (N : ℕ) {B : ℝ} (hB : ∀ x, ‖Kt x‖ ≤ B) (hB0 : 0 ≤ B)
    (z : Config N) (i : Fin N) : ‖forceKt Kt N z i‖ ≤ B := by
  unfold forceKt
  rw [norm_smul, norm_inv, Real.norm_natCast]
  have hsum : ‖∑ j ∈ Finset.univ.erase i, Kt ((z i).1 - (z j).1)‖ ≤
      ((Finset.univ.erase i).card : ℝ) * B := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hB _).trans ?_
    simp
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a := i)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · exact absurd i.2 (by omega)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hpos
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, Kt ((z i).1 - (z j).1)‖
      ≤ (N : ℝ)⁻¹ * (((Finset.univ.erase i).card : ℝ) * B) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hB0) (inv_nonneg.2 hNpos.le)
    _ = B := by field_simp

/-- **O4.** The regularised process, stopped at `ζ` and frozen afterwards, is a stopped system
(blueprint `stoppedSys_of_regProcess`). The bound is `C = max B 0` with `B` the bound of
`RegKernel.bdd`; the separation hypothesis `hsep` is not needed for the bounds. -/
theorem stoppedSys_of_regProcess {U : Type*} [MeasurableSpace U] {N : ℕ} (I : Interaction)
    {ρ : ℝ} {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) {ν : Measure U} [IsFiniteMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) {z0 : U → Config N}
    {Zr : ℝ≥0 → Samp U N → Config N} (hZ : IsRegProcess Kt z0 I.σ ν W Zr)
    {k : ℕ} (hk : k ≤ N) (ζ : Samp U N → ℝ≥0∞) (hstop : IsStopTime ζ)
    (hsep : ∀ p (t : ℝ≥0), (t : ℝ≥0∞) < ζ p → IsSep I ρ (Zr t p))
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ p (t : ℝ≥0), (t : ℝ≥0∞) < ζ p → ∀ i, ‖(Zr t p i).2‖ ≤ M) :
    ∃ C : ℝ, StoppedSys hk I.σ ν W ζ
      (fun t p i => Zr (stopT (ζ p) t) p (Fin.castLE hk i))
      (fun t p i => if (t : ℝ≥0∞) < ζ p then forceKt Kt N (Zr t p) (Fin.castLE hk i) else 0)
      C M := by
  obtain ⟨B, hB⟩ := hK.bdd
  have hB' : ∀ x, ‖Kt x‖ ≤ max B 0 := fun x => (hB x).trans (le_max_left _ _)
  obtain ⟨L, hL⟩ := forceKt_lipschitz hK N
  have hforceC : Continuous (forceKt Kt N) := hL.continuous
  have hcontZ : ∀ p, Continuous fun t => Zr t p := hZ.cont
  have hcoord : ∀ p (j : Fin N), Continuous fun u : ℝ => Zr u.toNNReal p j := fun p j =>
    (continuous_apply j).comp ((hcontZ p).comp continuous_real_toNNReal)
  have hforceZ : ∀ p, Continuous fun u : ℝ => forceKt Kt N (Zr u.toNNReal p) := fun p =>
    hforceC.comp ((hcontZ p).comp continuous_real_toNNReal)
  have hcoordF : ∀ p (i : Fin k),
      Continuous fun u : ℝ => forceKt Kt N (Zr u.toNNReal p) (Fin.castLE hk i) := fun p i =>
    (continuous_apply (Fin.castLE hk i)).comp (hforceZ p)
  have hJoint : Measurable fun q : ℝ≥0 × Samp U N => Zr q.1 q.2 :=
    measurable_uncurry_of_continuous_of_measurable (fun p => hcontZ p)
      (fun t => (hZ.adapted t).mono (filt_le t) le_rfl)
  have hζm : Measurable ζ := measurable_stopTime' hstop
  have hset : MeasurableSet {q : ℝ≥0 × Samp U N | (q.1 : ℝ≥0∞) < ζ q.2} :=
    measurableSet_lt (Measurable.coe_nnreal_ennreal measurable_fst) (hζm.comp measurable_snd)
  have hbM : ∀ i : Fin k, Measurable fun q : ℝ≥0 × Samp U N =>
      if (q.1 : ℝ≥0∞) < ζ q.2 then forceKt Kt N (Zr q.1 q.2) (Fin.castLE hk i) else 0 := fun i =>
    Measurable.ite hset
      ((measurable_pi_apply (Fin.castLE hk i)).comp (hforceC.measurable.comp hJoint))
      measurable_const
  have hAd : ∀ t : ℝ≥0, Measurable[filt t] (fun p : Samp U N => Zr (stopT (ζ p) t) p) := by
    intro t
    have hSA : MeasureTheory.StronglyAdapted (sampFilt U N) Zr :=
      fun s => (hZ.adapted s).stronglyMeasurable
    have hSP := hSA.isStronglyProgressive_of_continuous hcontZ
    have hτ := isStoppingTime_stopT' hstop t
    have hle : ∀ p, ((stopT (ζ p) t : ℝ≥0) : WithTop ℝ≥0) ≤ ((t : ℝ≥0) : WithTop ℝ≥0) :=
      fun p => WithTop.coe_le_coe.2 (stopT_le' _ t)
    have hSM := MeasureTheory.stronglyMeasurable_stoppedValue_of_le hSP hτ hle
    exact hSM.measurable
  have hA : ∀ t : ℝ≥0, Measurable[filt t]
      (fun p : Samp U N => fun i : Fin k => Zr (stopT (ζ p) t) p (Fin.castLE hk i)) :=
    fun t => measurable_fn_fin fun i => (measurable_pi_apply (Fin.castLE hk i)).comp (hAd t)
  have hbA : ∀ t : ℝ≥0, Measurable[filt t] (fun p : Samp U N => fun i : Fin k =>
      if (t : ℝ≥0∞) < ζ p then forceKt Kt N (Zr t p) (Fin.castLE hk i) else 0) := by
    intro t
    have hsetT : MeasurableSet[filt t] {p : Samp U N | (t : ℝ≥0∞) < ζ p} := by
      have heq : {p : Samp U N | (t : ℝ≥0∞) < ζ p} = {p | ζ p ≤ (t : ℝ≥0∞)}ᶜ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      rw [heq]
      exact (hstop t).compl
    have hF : Measurable[filt t] fun p : Samp U N => forceKt Kt N (Zr t p) :=
      hforceC.measurable.comp (hZ.adapted t)
    exact measurable_fn_fin fun i =>
      Measurable.ite hsetT ((measurable_pi_apply (Fin.castLE hk i)).comp hF) measurable_const
  -- the position integrand, rewritten on the live set
  have hint : ∀ p (i : Fin k) (t : ℝ≥0), ∫ u in (0 : ℝ)..(t : ℝ),
      (if live (ζ p) u then (Zr (stopT (ζ p) u.toNNReal) p (Fin.castLE hk i)).2 else 0) =
      ∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then (Zr u.toNNReal p (Fin.castLE hk i)).2 else 0) :=
    fun p i t => intervalIntegral.integral_congr fun u _ =>
      live_stopT_congr (ζ' := ζ p) u (fun s => (Zr s p (Fin.castLE hk i)).2)
  have hvelint : ∀ p (i : Fin k) (t : ℝ≥0), ∫ u in (0 : ℝ)..(t : ℝ),
      (if live (ζ p) u then (if (u.toNNReal : ℝ≥0∞) < ζ p then
        forceKt Kt N (Zr u.toNNReal p) (Fin.castLE hk i) else 0) else 0) =
      ∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then forceKt Kt N (Zr u.toNNReal p) (Fin.castLE hk i)
        else 0) :=
    fun p i t => intervalIntegral.integral_congr fun u _ =>
      live_ite_ite (ζ' := ζ p) u (fun u => forceKt Kt N (Zr u.toNNReal p) (Fin.castLE hk i))
  refine ⟨max B 0, ?_⟩
  refine
    { C_nonneg := le_max_right _ _
      M_nonneg := hM0
      stop := hstop
      adapted := fun t => hA t
      cont := ?_
      frozen := ?_
      b_meas := ?_
      b_adapted := fun t => hbA t
      b_cont := ?_
      b_bdd := ?_
      v_bdd := ?_
      position := ?_
      velocity := ?_ }
  · intro p
    exact continuous_pi fun i =>
      (continuous_apply (Fin.castLE hk i)).comp ((hcontZ p).comp (stopT_continuous' (ζ p)))
  · intro p t ht
    have hne : ζ p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
    show (fun i : Fin k => Zr (stopT (ζ p) t) p (Fin.castLE hk i)) =
      fun i : Fin k => Zr (stopT (ζ p) (ζ p).toNNReal) p (Fin.castLE hk i)
    rw [stopT_eq_of_le' ht, stopT_eq_of_le' (ENNReal.coe_toNNReal hne).symm.le]
  · exact Measurable.of_eval fun i => hbM i
  · intro p s hs
    have hev : ∀ᶠ u : ℝ≥0 in nhds s, (u : ℝ≥0∞) < ζ p :=
      (ENNReal.continuous_coe.tendsto s).eventually (gt_mem_nhds hs)
    have hFc : ContinuousAt
        (fun u : ℝ≥0 => fun i : Fin k => forceKt Kt N (Zr u p) (Fin.castLE hk i)) s :=
      (continuous_pi fun i =>
        (continuous_apply (Fin.castLE hk i)).comp (hforceC.comp (hcontZ p))).continuousAt
    refine hFc.congr ?_
    filter_upwards [hev] with u hu
    simp only [hu, ↓reduceIte]
  · intro p s i hs
    simp only [hs, ↓reduceIte]
    exact forceKt_norm_le Kt N hB' (le_max_right _ _) (Zr s p) (Fin.castLE hk i)
  · intro p s i hs
    show ‖(Zr (stopT (ζ p) s) p (Fin.castLE hk i)).2‖ ≤ M
    rw [stopT_of_lt' hs]
    exact hM p s hs _
  · filter_upwards [hZ.position] with p hpos
    intro t i
    rw [stopT_zero' (ζ p), hpos (stopT (ζ p) t) (Fin.castLE hk i), hint p i t,
      live_integral_stopT (ζ' := ζ p) t (hcoord p (Fin.castLE hk i)).snd]
  · filter_upwards [hZ.velocity] with p hvel
    intro t i
    rw [stopT_zero' (ζ p), hvel (stopT (ζ p) t) (Fin.castLE hk i), hvelint p i t,
      live_integral_stopT (ζ' := ζ p) t (hcoordF p i)]

end VPFPChaos.Dynkin
