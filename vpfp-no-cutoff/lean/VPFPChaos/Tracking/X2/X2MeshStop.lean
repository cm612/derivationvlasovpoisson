module

public import VPFPChaos.Tracking.X2.X2MeshCover
public import VPFPChaos.Infra.Dynkin.Glue
public import VPFPChaos.Infra.Dynkin.Hitting

/-!
# X2: stopped regularised processes for the cutoff mesh argument

For each cutoff level we build the regularised process with kernel `regKernel I ρ`,
its exit time from the closed set where either strict separation fails or velocity
reaches `M`, and the associated `StoppedSys`.  The stopped process remains adapted,
continuous and bounded, and agrees with the true solution on a good event.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- The closed bad set for the regularised process: loss of strict separation `ρ` or
velocity reaching `M`. -/
def trkX2_badSet (I : Interaction) (N : ℕ) (ρ M : ℝ) : Set (Config N) :=
  {z | ¬ IsSep I ρ z} ∪ {z | ∃ i : Fin N, M ≤ ‖(z i).2‖}

lemma trkX2_isClosed_badSet (I : Interaction) (N : ℕ) (ρ M : ℝ) :
    IsClosed (trkX2_badSet I N ρ M) := by
  have hopen_sep : IsOpen {z : Config N | IsSep I ρ z} := by
    have heq : {z : Config N | IsSep I ρ z} =
        ⋂ i : Fin N, ⋂ j : Fin N,
          {z : Config N | i = j ∨ ρ < perDist I ((z i).1 - (z j).1)} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, isSep_iff_perDist]
      constructor
      · intro h i j
        by_cases hij : i = j
        · exact Or.inl hij
        · exact Or.inr (h i j hij)
      · intro h i j hij
        rcases h i j with h' | h'
        · exact absurd h' hij
        · exact h'
    rw [heq]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases hij : i = j
    · have hset : {z : Config N | i = j ∨ ρ < perDist I ((z i).1 - (z j).1)} = Set.univ := by
        ext z; simp [hij]
      rw [hset]; exact isOpen_univ
    · have hset : {z : Config N | i = j ∨ ρ < perDist I ((z i).1 - (z j).1)} =
          {z : Config N | ρ < perDist I ((z i).1 - (z j).1)} := by
        ext z; simp [hij]
      rw [hset]
      have hcont : Continuous fun z : Config N => perDist I ((z i).1 - (z j).1) :=
        (perDist_lipschitz I).continuous.comp
          (((trkX2_projX N i) - (trkX2_projX N j)).continuous)
      exact isOpen_lt continuous_const hcont
  have hclosed_vel : IsClosed {z : Config N | ∃ i : Fin N, M ≤ ‖(z i).2‖} := by
    have heq : {z : Config N | ∃ i : Fin N, M ≤ ‖(z i).2‖} =
        ⋃ i : Fin N, {z : Config N | M ≤ ‖(z i).2‖} := by
      ext z; simp
    rw [heq]
    refine isClosed_iUnion_of_finite fun i => ?_
    exact isClosed_le continuous_const ((trkX2_projV N i).continuous.norm)
  have hclosed_sep : IsClosed {z : Config N | ¬ IsSep I ρ z} :=
    hopen_sep.isClosed_compl
  exact hclosed_sep.union hclosed_vel

/-- The regularised solution process with kernel `regKernel I ρ`. -/
noncomputable def trkX2_regSolProc (I : Interaction) (N : ℕ) (ρ : ℝ)
    (p : Config N × Noise N) (t : ℝ≥0) : Config N :=
  fun i => regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 p.1 (t : ℝ) i

lemma trkX2_regSolProc_isRegProcess (I : Interaction) {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (μ : Measure (Config N)) [IsFiniteMeasure μ]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    {z0 : Config N → Config N} (hz0 : Measurable z0) :
    IsRegProcess (regKernel I ρ) z0 I.σ μ W
      (fun t p => trkX2_regSolProc I N ρ (z0 p.1, p.2) t) := by
  obtain ⟨L, hL⟩ := forceReg_lipschitz (N := N) I hρ
  refine
    { cont := fun p => (regSol_continuous hL _ p.2 (z0 p.1)).comp NNReal.continuous_coe
      adapted := fun t => ?_
      start := fun p => ?_
      position := Filter.Eventually.of_forall fun p t i => ?_
      velocity := Filter.Eventually.of_forall fun p t i => ?_ }
  · have hGm : Measurable fun q : Config N × Noise N =>
        regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) q.2 (z0 q.1) (t : ℝ) :=
      (regSol_continuous_init hL _ (t := (t : ℝ)) t.2).measurable.comp
        ((hz0.comp measurable_fst).prodMk measurable_snd)
    show Measurable[filt t] fun p : Config N × Noise N =>
        regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 (z0 p.1) (t : ℝ)
    have hfun : (fun p : Config N × Noise N =>
        regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 (z0 p.1) (t : ℝ))
        = (fun q : Config N × Noise N =>
            regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) q.2 (z0 q.1) (t : ℝ))
          ∘ past t := by
      funext p
      exact (regSol_past hL _ t p.2 (z0 p.1)).symm
    rw [hfun]
    exact hGm.comp (comap_measurable (past t))
  · show regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 (z0 p.1)
        ((0 : ℝ≥0) : ℝ) = z0 p.1
    rw [NNReal.coe_zero]
    exact regSol_zero hL _ p.2 (z0 p.1)
  · show (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 (z0 p.1) (t : ℝ) i).1 =
      (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 (z0 p.1)
        ((0 : ℝ≥0) : ℝ) i).1 +
        ∫ u in (0 : ℝ)..(t : ℝ),
          (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 (z0 p.1)
            ((u.toNNReal : ℝ≥0) : ℝ) i).2
    rw [NNReal.coe_zero, regSol_zero hL _ p.2 (z0 p.1),
      regSol_position hL _ p.2 (z0 p.1) i (t : ℝ)]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu' := hu
    rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hu'
    simp only [Real.coe_toNNReal u hu'.1]
  · show (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 (z0 p.1) (t : ℝ) i).2 =
      (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 (z0 p.1)
        ((0 : ℝ≥0) : ℝ) i).2 +
        (∫ u in (0 : ℝ)..(t : ℝ),
          forceReg I N ρ (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 (z0 p.1)
            ((u.toNNReal : ℝ≥0) : ℝ)) i) +
        Real.sqrt (2 * I.σ) • (p.2 i t - p.2 i 0)
    have hn : noiseInc (Real.sqrt (2 * I.σ)) p.2 (t : ℝ) i =
        Real.sqrt (2 * I.σ) • (p.2 i t - p.2 i 0) := by
      simp only [noiseInc, noiseAt, Real.toNNReal_coe, Real.toNNReal_zero]
    have hint : (∫ u in (0 : ℝ)..(t : ℝ),
          forceReg I N ρ (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 (z0 p.1)
            ((u.toNNReal : ℝ≥0) : ℝ)) i) =
        ∫ u in (0 : ℝ)..(t : ℝ), forceReg I N ρ
          (regSol (Real.sqrt (2 * I.σ)) (forceReg I N ρ) p.2 (z0 p.1) u) i := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have h := coe_toNNReal_eqOn t hu
      simp only [id] at h
      simp only [h]
    rw [NNReal.coe_zero, regSol_zero hL _ p.2 (z0 p.1),
      regSol_velocity hL (fun z z' h => forceReg_congr_pos I ρ h) _ p.2 (z0 p.1) i (t : ℝ),
      hint, hn]

/-- The first time the regularised process enters the bad set. -/
noncomputable def trkX2_exitTime (I : Interaction) (N : ℕ) (ρ M : ℝ)
    (Zr : ℝ≥0 → Config N × Noise N → Config N) (p : Config N × Noise N) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : Zr t p ∈ trkX2_badSet I N ρ M), (t : ℝ≥0∞)

lemma trkX2_exitTime_isStopTime (I : Interaction) (N : ℕ) (ρ M : ℝ)
    (Zr : ℝ≥0 → Config N × Noise N → Config N)
    (hZ : ∀ t, Measurable[filt t] (Zr t))
    (hcont : ∀ p, Continuous fun t => Zr t p) :
    IsStopTime (trkX2_exitTime I N ρ M Zr) := by
  have hclosed := trkX2_isClosed_badSet I N ρ M
  let S : Config N → Set (Config N) := fun _ => trkX2_badSet I N ρ M
  have h := Dynkin.isStopTime_hitting (U := Config N) (N := N) Zr hZ hcont S
    (fun _ => hclosed) (fun z => (measurable_const : Measurable fun _ : Config N => Metric.infEDist z (trkX2_badSet I N ρ M)))
  unfold trkX2_exitTime
  exact h

lemma trkX2_notMem_badSet_of_lt_exitTime (I : Interaction) (N : ℕ) (ρ M : ℝ)
    (Zr : ℝ≥0 → Config N × Noise N → Config N) (p : Config N × Noise N)
    {t : ℝ≥0} (ht : t < trkX2_exitTime I N ρ M Zr p) :
    Zr t p ∉ trkX2_badSet I N ρ M := by
  intro hmem
  have hle : trkX2_exitTime I N ρ M Zr p ≤ (t : ℝ≥0∞) := iInf₂_le t hmem
  exact (not_le_of_gt ht) hle

lemma trkX2_sep_and_vel_of_lt_exitTime (I : Interaction) (N : ℕ) (ρ M : ℝ)
    (Zr : ℝ≥0 → Config N × Noise N → Config N) (p : Config N × Noise N)
    {t : ℝ≥0} (ht : t < trkX2_exitTime I N ρ M Zr p) :
    IsSep I ρ (Zr t p) ∧ ∀ i : Fin N, ‖(Zr t p i).2‖ ≤ M := by
  have hnot := trkX2_notMem_badSet_of_lt_exitTime I N ρ M Zr p ht
  rw [trkX2_badSet, Set.mem_union, not_or] at hnot
  refine ⟨not_not.mp hnot.1, fun i => ?_⟩
  have hlt : ¬ M ≤ ‖(Zr t p i).2‖ := fun h => hnot.2 ⟨i, h⟩
  linarith

/-- The stopped `StoppedSys` associated to the exit time. -/
theorem trkX2_stoppedSys_exists (I : Interaction) {N : ℕ} {ρ M : ℝ}
    (hρ : 0 < ρ) (hM0 : 0 ≤ M)
    (μ : Measure (Config N)) [IsFiniteMeasure μ]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    ∃ C : ℝ, StoppedSys (le_refl N) I.σ μ W
      (trkX2_exitTime I N ρ M (fun t p => trkX2_regSolProc I N ρ p t))
      (fun t p i => trkX2_regSolProc I N ρ p
        (stopT (trkX2_exitTime I N ρ M (fun t p => trkX2_regSolProc I N ρ p t) p) t) i)
      (fun t p i => if (t : ℝ≥0∞) < trkX2_exitTime I N ρ M
          (fun t p => trkX2_regSolProc I N ρ p t) p then
        forceReg I N ρ (trkX2_regSolProc I N ρ p t) i else 0)
      C M := by
  let Zr : ℝ≥0 → Config N × Noise N → Config N :=
    fun t p => trkX2_regSolProc I N ρ p t
  have hZr : IsRegProcess (regKernel I ρ) id I.σ μ W Zr :=
    trkX2_regSolProc_isRegProcess I hρ μ W hW measurable_id
  have hstop : IsStopTime (trkX2_exitTime I N ρ M Zr) :=
    trkX2_exitTime_isStopTime I N ρ M Zr hZr.adapted hZr.cont
  have hsep : ∀ p (t : ℝ≥0), (t : ℝ≥0∞) < trkX2_exitTime I N ρ M Zr p →
      IsSep I ρ (Zr t p) := fun p t ht =>
    (trkX2_sep_and_vel_of_lt_exitTime I N ρ M Zr p ht).1
  have hM : ∀ p (t : ℝ≥0), (t : ℝ≥0∞) < trkX2_exitTime I N ρ M Zr p →
      ∀ i : Fin N, ‖(Zr t p i).2‖ ≤ M := fun p t ht =>
    (trkX2_sep_and_vel_of_lt_exitTime I N ρ M Zr p ht).2
  have hK := regKernel_isRegKernel I hρ
  obtain ⟨C, hC⟩ := Dynkin.stoppedSys_of_regProcess (I := I) (Kt := regKernel I ρ) hK
    hW hZr (le_refl N) (trkX2_exitTime I N ρ M Zr) hstop hsep M hM0 hM
  refine ⟨C, ?_⟩
  simpa [Zr, forceKt_regKernel, Fin.castLE_refl] using hC

end VPFPChaos.Tracking.X2
