module

public import VPFPChaos.Tracking.F1.ScaledBasic
public import VPFPChaos.Tracking.H2.Force
public import VPFPChaos.Infra.ODE.Uniqueness
public import VPFPChaos.Infra.ODE.Measurability
public import VPFPChaos.Infra.ODE.RegFlow

/-!
# H2 closing, step B3: the regularised solution equals the true solution before the stop

If the regularised path `R` is separated by `ρ` on `[0,s]`, then it is a particle solution there
for the scaled interaction `trkF1_scaledI`, and so is the true solution `Z`; uniqueness of
particle solutions gives `Z s = R s`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.F1
open VPFPChaos.Dynkin

/-- Restriction of the `eq:sde` solution predicate to a shorter horizon. -/
lemma trkH2c_isSolN_mono {N : ℕ} {ν T T' : ℝ} {n : ℕ} {z0 : Config n} {w : Noise n}
    {Z : ℝ → Config n} (h : trkH2_IsSolN N ν T z0 w Z) (hT : T' ≤ T) :
    trkH2_IsSolN N ν T' z0 w Z where
  continuousOn := h.continuousOn.mono (Icc_subset_Icc le_rfl hT)
  noCollision := fun t ht => h.noCollision t ⟨ht.1, ht.2.trans hT⟩
  position := fun t ht => h.position t ⟨ht.1, ht.2.trans hT⟩
  velocity := fun t ht => h.velocity t ⟨ht.1, ht.2.trans hT⟩

/-- A configuration with all pairwise distances positive lies in the collision-free set of the
whole geometry. -/
lemma trkH2c_mem_cf_whole {n : ℕ} (z : Config n)
    (h : ∀ i j : Fin n, i ≠ j → 0 < ‖(z i).1 - (z j).1‖) :
    z ∈ collisionFree Geometry.whole n := by
  intro a b hab hmem
  have hpos := h a b hab
  simp only [Geometry.periods, Set.mem_singleton_iff] at hmem
  rw [hmem, norm_zero] at hpos
  exact lt_irrefl _ hpos

/-- On the whole geometry the periodic distance is the norm. -/
lemma trkH2c_perDist_whole (I : Interaction) (hI : I.geom = Geometry.whole) (x : Pos) :
    perDist I x = ‖x‖ := by
  unfold perDist
  rw [hI]
  simp [Geometry.periods, Metric.infDist_singleton]

/-- The scaled interaction of the `n`-particle subsystem with diffusion `ν`. -/
noncomputable abbrev trkH2c_I (N n : ℕ) (hN : 0 < N) (hn : 0 < n) (ν : ℝ) (hν : 0 < ν) : Interaction :=
  trkF1_scaledI N n hN hn ν hν

/-- The regularised path of the `n`-particle subsystem from `(z0, w)`. -/
noncomputable def trkH2c_R (N n : ℕ) (hN : 0 < N) (hn : 0 < n) (ν : ℝ) (hν : 0 < ν) (ρ : ℝ)
    (z0 : Config n) (w : Noise n) : ℝ → Config n :=
  regSol (Real.sqrt (2 * ν)) (forceReg (trkH2c_I N n hN hn ν hν) n ρ) w z0

/-- Before the stop the regularised path is the true solution. -/
theorem trkH2c_eq_regSol {N n : ℕ} (hN : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν)
    {T ρ : ℝ} (hρ : 0 < ρ) (z0 : Config n) (w : Noise n) {Z : ℝ → Config n}
    (hsol : trkH2_IsSolN N ν T z0 w Z) (hw0 : ∀ i, noiseAt (w i) 0 = 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T)
    (hsep : ∀ r ∈ Icc (0 : ℝ) s, ∀ i j : Fin n, i ≠ j →
      ρ < ‖(trkH2c_R N n hN hn ν hν ρ z0 w r i).1 - (trkH2c_R N n hN hn ν hν ρ z0 w r j).1‖) :
    Z s = trkH2c_R N n hN hn ν hν ρ z0 w s := by
  obtain ⟨L, hL⟩ := forceReg_lipschitz (N := n) (trkH2c_I N n hN hn ν hν) hρ
  have hIg : (trkH2c_I N n hN hn ν hν).geom = Geometry.whole := rfl
  have hIσ : (trkH2c_I N n hN hn ν hν).σ = ν := rfl
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hSr : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs0
  have hsolS : trkH2_IsSolN N ν ((s.toNNReal : ℝ≥0) : ℝ) z0 w Z := by
    rw [hSr]; exact trkH2c_isSolN_mono hsol hs.2
  have hPZ : IsParticleSol (trkH2c_I N n hN hn ν hν) w z0 s.toNNReal Z :=
    (trkF1_isSolN_iff_isParticleSol N n hN hn ν hν s.toNNReal z0 w Z hw0).1
      (trkH2_isSolN_iff_trkF1.1 hsolS)
  have hcontR : Continuous (trkH2c_R N n hN hn ν hν ρ z0 w) :=
    regSol_continuous hL _ w z0
  have hforceR : ∀ i : Fin n, Continuous fun r => forceReg (trkH2c_I N n hN hn ν hν) n ρ
      (trkH2c_R N n hN hn ν hν ρ z0 w r) i :=
    fun i => (continuous_apply i).comp (hL.continuous.comp hcontR)
  -- the force equals the regularised force on `[0,s]`
  have heq : ∀ r ∈ Icc (0 : ℝ) s, ∀ i : Fin n,
      force (trkH2c_I N n hN hn ν hν) n (trkH2c_R N n hN hn ν hν ρ z0 w r) i
        = forceReg (trkH2c_I N n hN hn ν hν) n ρ (trkH2c_R N n hN hn ν hν ρ z0 w r) i := by
    intro r hr i
    refine (forceReg_eq_force (trkH2c_I N n hN hn ν hν) hρ ?_ i).symm
    intro a b hab
    rw [trkH2c_perDist_whole _ hIg]
    exact hsep r hr a b hab
  have hPR : IsParticleSol (trkH2c_I N n hN hn ν hν) w z0 s.toNNReal
      (trkH2c_R N n hN hn ν hν ρ z0 w) := by
    refine
      { continuousOn := hcontR.continuousOn
        start := regSol_zero hL _ w z0
        mem_collisionFree := ?_
        intervalIntegrable_force := ?_
        position := fun i t _ => regSol_position hL _ w z0 i t
        velocity := ?_ }
    · intro t ht
      rw [hIg]
      apply trkH2c_mem_cf_whole
      intro i j hij
      have hts : t ∈ Icc (0 : ℝ) s := ⟨ht.1, ht.2.trans hSr.le⟩
      exact lt_trans hρ (hsep t hts i j hij)
    · intro i
      have hcontF : ContinuousOn (fun r => force (trkH2c_I N n hN hn ν hν) n
          (trkH2c_R N n hN hn ν hν ρ z0 w r) i) (Icc (0 : ℝ) (s.toNNReal : ℝ)) := by
        rw [hSr]
        exact (hforceR i).continuousOn.congr fun r hr => heq r hr i
      exact hcontF.intervalIntegrable_of_Icc (NNReal.coe_nonneg _)
    · intro i t ht
      have hts : t ∈ Icc (0 : ℝ) s := ⟨ht.1, ht.2.trans hSr.le⟩
      have hint : (∫ u in (0 : ℝ)..t, force (trkH2c_I N n hN hn ν hν) n
            (trkH2c_R N n hN hn ν hν ρ z0 w u) i)
          = ∫ u in (0 : ℝ)..t, forceReg (trkH2c_I N n hN hn ν hν) n ρ
            (trkH2c_R N n hN hn ν hν ρ z0 w u) i := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le ht.1] at hu
        exact heq u ⟨hu.1, hu.2.trans hts.2⟩ i
      have hv := regSol_velocity hL (fun z z' h => forceReg_congr_pos _ ρ h) (Real.sqrt (2 * ν)) w z0 i t
      unfold trkH2c_R at *
      rw [hint, hv, hIσ]
      simp [noiseInc, hw0 i]
  have hu := isParticleSol_unique (trkH2c_I N n hN hn ν hν) hPZ hPR s
    ⟨hs0, hSr.ge⟩
  exact hu

end VPFPChaos.Tracking.H2.Close
