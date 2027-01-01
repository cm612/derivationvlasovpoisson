module

public import VPFPChaos.Tracking.X2.X2Canonical
public import VPFPChaos.Tracking.X2.X2MeshStop
public import VPFPChaos.Tracking.X2.X2MeshPointwise
public import VPFPChaos.Tracking.X2.X2MeshCover
public import VPFPChaos.Tracking.X2.X2MeshAdaptedIntegral
public import VPFPChaos.Tracking.X2.X2SignedStopped

/-!
# X2: auxiliary facts for the cutoff mesh argument

This module collects the deterministic facts relating the canonical solution, the
regularised stopped processes and the increasing good events used in
`X2MeshCond.lean`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Tracking VPFPChaos.Tracking.S1 CoulombCutoff MeasureTheory
  ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- On the whole space the distance to the periods is the Euclidean norm. -/
lemma trkX2_perDist_wholeI (ν : ℝ) (hν : 0 < ν) (x : Pos) :
    perDist (wholeI ν hν) x = ‖x‖ := by
  unfold perDist
  have hper : (wholeI ν hν).geom.periods = {0} := rfl
  rw [hper, Metric.infDist_singleton, dist_zero_right]

/-- A good box with positive scale is strictly separated for the whole-space interaction. -/
lemma trkX2_isSep_of_goodBox {N : ℕ} {ν : ℝ} (hν : 0 < ν) {R M ρ : ℝ}
    (hρ : 0 < ρ) {z : Config N}
    (hz : trkX2_GoodBox N R M ρ z) : IsSep (wholeI ν hν) ρ z := by
  refine (isSep_iff_perDist (wholeI ν hν) ρ z).2 fun i j hij => ?_
  rw [trkX2_perDist_wholeI ν hν]
  have h := hz.2.2 i j hij
  linarith

/-- A point of the good event is separated for the cutoff scale `cutρ n`. -/
lemma trkX2_isSep_cutRho_of_goodEvent {N : ℕ} {ν : ℝ} (hν : 0 < ν) {n : ℕ}
    {z : Config N} (hz : trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n) z) :
    IsSep (wholeI ν hν) (trkX2_cutρ n) z := by
  refine (isSep_iff_perDist (wholeI ν hν) (trkX2_cutρ n) z).2 fun i j hij => ?_
  rw [trkX2_perDist_wholeI ν hν]
  have h := hz.2.2 i j hij
  have hev : 0 < trkX2_evρ n := by unfold trkX2_evρ; positivity
  have hcut : trkX2_cutρ n = trkX2_evρ n / 2 := by
    unfold trkX2_cutρ trkX2_evρ
    field_simp
  rw [hcut]
  linarith

/-- A point of the good event has velocity strictly below the cutoff velocity scale. -/
lemma trkX2_vel_lt_cutM_of_goodEvent {N : ℕ} {n : ℕ} {z : Config N}
    (hz : trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n) z) (i : Fin N) :
    ‖(z i).2‖ < trkX2_cutM n := by
  have h := hz.2.1 i
  have hlt : trkX2_evM n < trkX2_cutM n := by
    unfold trkX2_evM trkX2_cutM
    linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith

/-- A configuration in a good event box does not belong to the stopped bad set at level `n`. -/
lemma trkX2_notMem_badSet_of_goodEvent {N : ℕ} {ν : ℝ} (hν : 0 < ν) {n : ℕ}
    {z : Config N} (hz : trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n) z) :
    z ∉ trkX2_badSet (wholeI ν hν) N (trkX2_cutρ n) (trkX2_cutM n) := by
  rw [trkX2_badSet, Set.mem_union]
  intro h
  rcases h with hsep | hvel
  · exact hsep (trkX2_isSep_cutRho_of_goodEvent hν hz)
  · obtain ⟨i, hi⟩ := hvel
    exact not_lt_of_ge hi (trkX2_vel_lt_cutM_of_goodEvent hz i)

/-- Membership in the hitting set up to time `t` characterizes the exit time bound. -/
lemma trkX2_exitTime_le_iff (I : Interaction) (N : ℕ) (ρ M : ℝ)
    (Zr : ℝ≥0 → Config N × Noise N → Config N)
    (hZ : ∀ t, Measurable[filt (U := Config N) (N := N) t] (Zr t))
    (hcont : ∀ p, Continuous fun t => Zr t p)
    (p : Config N × Noise N) (t : ℝ≥0) :
    trkX2_exitTime I N ρ M Zr p ≤ (t : ℝ≥0∞) ↔
      ∃ u ≤ t, Zr u p ∈ trkX2_badSet I N ρ M := by
  unfold trkX2_exitTime
  constructor
  · intro h
    have hne : {s : ℝ≥0 | Zr s p ∈ trkX2_badSet I N ρ M}.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have htop : (⨅ (s : ℝ≥0) (_ : Zr s p ∈ trkX2_badSet I N ρ M), (s : ℝ≥0∞)) = ⊤ := by
        simp only [iInf_eq_top]
        intro s hs
        have hmem : s ∈ {s : ℝ≥0 | Zr s p ∈ trkX2_badSet I N ρ M} := hs
        rw [hne] at hmem
        exact absurd hmem (Set.notMem_empty s)
      rw [htop] at h
      exact absurd h (by simp)
    have hcl : IsClosed {s : ℝ≥0 | Zr s p ∈ trkX2_badSet I N ρ M} :=
      (trkX2_isClosed_badSet I N ρ M).preimage (hcont p)
    have hmem := hcl.csInf_mem hne ⟨0, fun x _ => by positivity⟩
    refine ⟨sInf {s : ℝ≥0 | Zr s p ∈ trkX2_badSet I N ρ M}, ?_, hmem⟩
    have heq := ENNReal.coe_sInf hne
    have : ((sInf {s : ℝ≥0 | Zr s p ∈ trkX2_badSet I N ρ M} : ℝ≥0) : ℝ≥0∞) ≤
        (t : ℝ≥0∞) := by
      rw [heq]
      exact h
    exact ENNReal.coe_le_coe.1 this
  · rintro ⟨u, hu, hmem⟩
    exact (iInf₂_le u hmem).trans (ENNReal.coe_le_coe.2 hu)

/-- On a separated configuration the regularised force equals the frozen force `forceC`. -/
lemma trkX2_forceReg_eq_forceC {N : ℕ} {ν : ℝ} (hν : 0 < ν) {ρ : ℝ}
    (hρ : 0 < ρ) {z : Config N} (hsep : IsSep (wholeI ν hν) ρ z) (i : Fin N) :
    forceReg (wholeI ν hν) N ρ z i = forceC N z i := by
  rw [forceReg_eq_force (wholeI ν hν) hρ (isSep_iff_perDist _ _ _ |>.1 hsep) i,
    forceC_eq_wholeI ν hν N z i]

/-- The canonical solution agrees with the regularised solution on `[0,T]` on a good event. -/
lemma trkX2_canZ_eq_regSol_of_goodEvent {T C0 m κ ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W E γ)
    [IsProbabilityMeasure (initialMeasure fIn)]
    {N : ℕ} (hN : 1 ≤ N) {n : ℕ} {ω : Config N × Noise N}
    (hSol : IsSol ν T ω.1 ω.2 (fun t =>
      trkX2_canZ (wholeI ν hν) T hT
        (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
        hData.wiener ω t))
    (hw0 : ∀ i : Fin N, (ω.2 i) 0 = 0)
    (hg : ω ∈ trkX2_goodEvent N
      (fun u ω' => trkX2_canZ (wholeI ν hν) T hT
        (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
        hData.wiener ω' (u : ℝ)) 0 T n) :
    ∀ u ∈ Icc (0 : ℝ) T,
      trkX2_regSolProc (wholeI ν hν) N (trkX2_cutρ n) ω (Real.toNNReal u) =
        trkX2_canZ (wholeI ν hν) T hT
          (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
          hData.wiener ω u := by
  let I : Interaction := wholeI ν hν
  let μ : Measure (Config N) := Measure.pi fun _ : Fin N => initialMeasure fIn
  let Zcan : ℝ → Config N := fun t =>
    trkX2_canZ I T hT μ (by infer_instance) W hData.wiener ω t
  have hwa : ∀ i : Fin N, noiseAt (ω.2 i) 0 = 0 := fun i => by
    simp [noiseAt, hw0 i]
  have hPart : IsParticleSol I ω.2 ω.1 ⟨T, hT.le⟩ Zcan :=
    (trkS1_isSol_iff_isParticleSol ν hν hN ⟨T, hT.le⟩ ω.1 ω.2 Zcan hwa).mp hSol
  -- separation on `[0,T]` from the good event
  have hgoodAll : ∀ u ∈ Icc (0 : ℝ) T,
      trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n) (Zcan u) := by
    intro u hu
    have hcontU : ContinuousOn (fun v : ℝ => Zcan v) (Icc (0 : ℝ) T) := by
      exact trkX2_canZ_continuous I T hT μ (by infer_instance) W hData.wiener ω
    by_cases hu0 : u = 0
    · subst hu0
      simpa [Zcan, I] using hg.1
    by_cases huT : u = T
    · rw [huT]
      have hTto : ((Real.toNNReal T : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T hT.le
      simpa [Zcan, I, hTto] using hg.2.1
    have hlt : 0 < u ∧ u < T := ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0),
      lt_of_le_of_ne hu.2 huT⟩
    let S : Set ℝ := {v : ℝ | v ∈ Icc (0 : ℝ) T ∧
      trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n) (Zcan v)}
    have hSclosed : IsClosed S :=
      hcontU.preimage_isClosed_of_isClosed isClosed_Icc
        (trkX2_isClosed_goodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n))
    have hmem : u ∈ closure S := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hlt' : max (0 : ℝ) (u - ε) < min T (u + ε) := by
        refine max_lt (lt_min hT (by linarith)) (lt_min (by linarith) (by linarith))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt'
      have hqI : (q : ℝ) ∈ Icc (0 : ℝ) T := by
        constructor
        · exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq1)
        · exact le_of_lt (lt_of_lt_of_le hq2 (min_le_left _ _))
      refine ⟨(q : ℝ), ?_, ?_⟩
      · refine ⟨hqI, ?_⟩
        have hqb := hg.2.2 q hqI.1 hqI.2
        have hqto : ((Real.toNNReal (q : ℝ) : ℝ≥0) : ℝ) = (q : ℝ) :=
          Real.coe_toNNReal (q : ℝ) hqI.1
        simpa [Zcan, I, hqto] using hqb
      · rw [Real.dist_eq]
        have h1 : u - ε < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
        have h2 : (q : ℝ) < u + ε := lt_of_lt_of_le hq2 (min_le_right _ _)
        rw [abs_lt]
        constructor <;> linarith
    have hmemS : u ∈ S := by
      rw [← hSclosed.closure_eq]
      exact hmem
    exact hmemS.2
  have hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j →
      trkX2_cutρ n < perDist I ((Zcan t i).1 - (Zcan t j).1) := by
    intro t ht i j hij
    have hsepI := trkX2_isSep_cutRho_of_goodEvent (ν := ν) hν (hgoodAll t ht)
    exact (isSep_iff_perDist I (trkX2_cutρ n) (Zcan t)).1 hsepI i j hij
  obtain ⟨L, hF⟩ := forceReg_lipschitz (N := N) I (trkX2_cutρ_pos n)
  have heq := solOf_eq_regSol I (trkX2_cutρ_pos n) hF hw0 ω.1 hPart hsep
  intro u hu
  have hu' : ((Real.toNNReal u : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu.1
  have h := heq u hu
  unfold trkX2_regSolProc
  rw [hu']
  exact h.symm
