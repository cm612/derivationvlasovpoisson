module

public import VPFPChaos.Tracking.X2.X2MeshCondState

/-!
# X2: prefix construction for the conditional MGF cutoff proof

This module proves the initial restriction, measurability and cutoff setup
facts for `trkX2_condMGF_cut` and packages them in `MeshCondFacts`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Tracking VPFPChaos.Tracking.S1 CoulombCutoff MeasureTheory
  ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- Bundled prefix facts for the conditional MGF cutoff argument. -/
lemma trkX2_meshCond_prefix (N : ℕ)
    (T : ℝ)
    (C0 : ℝ)
    (m : ℝ)
    (κ : ℝ)
    (L0 : ℝ)
    (ν : ℝ)
    (hT : 0 < T)
    (hm : 3 < m)
    (hκ : 0 < κ)
    (hν : 0 < ν)
    (hν1 : ν ≤ 1)
    (fIn : Phase → ℝ)
    (W : Measure C(ℝ≥0, Pos))
    (Eref : ℝ → Pos → Pos)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (hData : IsData T C0 m κ ν fIn W Eref γ)
    [hμ0 : IsProbabilityMeasure (initialMeasure fIn)]
    (hN : 2 ≤ N)
    (hRange : InRange L0 ν N)
    (lam : ℝ)
    (f : Config N → ℝ)
    (carre : Config N → ℝ)
    (Crate : ℝ)
    (hCrate0 : 0 ≤ Crate)
    (hcarre : ∀ z, 0 ≤ carre z ∧ carre z ≤ Crate)
    (hGen_cont : ∀ (n : ℕ) (z : Config N), trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z → ContinuousAt (fun z : Config N => VPFPChaos.Dynkin.genK ν f z (forceC N z)) z)
    (hCarre_cont : ∀ (n : ℕ) (z : Config N), trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z → ContinuousAt carre z)
    (g : ℕ → Config N → ℝ)
    (rate : ℕ → Config N → (Fin N → Pos) → ℝ)
    (hg_cont : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n))
    (hg_cs : ∀ n, HasCompactSupport (g n))
    (hg_eq : ∀ n z, trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z → g n z = f z)
    (hrate_eq : ∀ n z β, trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z → rate n z β = lam * VPFPChaos.Dynkin.genK ν f z β + ν * lam ^ 2 * carre z)
    (hgen : ∀ n z β, VPFPChaos.Dynkin.genK ν (trkX2_expCut (g n) lam) z β = rate n z β * trkX2_expCut (g n) lam z)
    (s : ℝ)
    (t : ℝ)
    (hs0 : 0 ≤ s)
    (hst : s ≤ t)
    (htT : t ≤ T)
    (hcarre_meas : Measurable carre)
    : MeshCondFacts N T C0 m κ L0 ν hT hm hκ hν hν1 fIn W Eref γ hData (hμ0 := hμ0) hN hRange lam f carre Crate hCrate0 hcarre hGen_cont hCarre_cont g rate hg_cont hg_cs hg_eq hrate_eq hgen s t hs0 hst htT hcarre_meas := by
  let sNN : ℝ≥0 := ⟨s, hs0⟩
  let tNN : ℝ≥0 := ⟨t, le_trans hs0 hst⟩
  have hstNN : sNN ≤ tNN := by
    change s ≤ t
    exact hst
  have hsNN_val : (sNN : ℝ) = s := rfl
  have htNN_val : (tNN : ℝ) = t := rfl
  let I : Interaction := wholeI ν hν
  let μ : Measure (Config N) := Measure.pi fun _ : Fin N => initialMeasure fIn
  let hμ : IsProbabilityMeasure μ := inferInstance
  let P : Measure (Config N × Noise N) := sampleLaw N fIn W
  let Zcan : ℝ → Config N × Noise N → Config N :=
    fun u ω => trkX2_canZ I T hT μ hμ W hData.wiener ω u
  let ZcanN : ℝ≥0 → Config N × Noise N → Fin N → Phase :=
    fun u ω => Zcan (u : ℝ) ω
  have hPprob : IsProbabilityMeasure P := by
    haveI : IsProbabilityMeasure W := hData.wiener.isProbabilityMeasure
    dsimp [P, sampleLaw]
    infer_instance
  have hP_eq : P = μ.prod (Measure.pi fun _ : Fin N => W) := by
    simp [P, μ, sampleLaw]
  have hZcan_solves : Solves T ν fIn W (fun ω u => Zcan u ω) := by
    dsimp [Zcan, I]
    exact trkX2_canZ_solves (N := N) hT hm hκ hν hData (le_trans (by norm_num : 1 ≤ 2) hN)
  let Ev : ℕ → Set (Config N × Noise N) := fun n => trkX2_goodEvent N ZcanN 0 T n
  have hEv_meas : ∀ n, MeasurableSet (Ev n) := fun n =>
    trkX2_goodEvent_measurable
      (fun u => trkX2_canZ_measurable_nn I T hT μ hμ W hData.wiener u) 0 T n
  have hEv_mono : ∀ n, Ev n ⊆ Ev (n + 1) := fun n => trkX2_goodEvent_mono n
  have hEv_cover : ∀ᵐ ω ∂P, ∃ n0, ∀ n ≥ n0, ω ∈ Ev n := by
    filter_upwards [hZcan_solves] with ω hSol
    have hcont0 : ContinuousOn (fun u : ℝ => ZcanN (Real.toNNReal u) ω) (Icc 0 T) := by
      have hc : ContinuousOn (fun u : ℝ => Zcan u ω) (Icc 0 T) :=
        trkX2_canZ_continuous I T hT μ hμ W hData.wiener ω
      refine ContinuousOn.congr hc fun u hu => ?_
      simp only [ZcanN, Zcan]
      rw [Real.coe_toNNReal u hu.1]
    have hsep0 : ∀ u ∈ Icc (0 : ℝ) T, ∀ i j : Fin N, i ≠ j →
        (ZcanN (Real.toNNReal u) ω i).1 ≠ (ZcanN (Real.toNNReal u) ω j).1 := by
      intro u hu i j hij
      have hsol := hSol.noCollision u hu i j hij
      have hcoe : ((Real.toNNReal u : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu.1
      have hZu : ∀ i : Fin N, ZcanN (Real.toNNReal u) ω i = Zcan u ω i := by
        intro i
        simp only [ZcanN]
        rw [hcoe]
      intro heq
      apply hsol
      rw [← hZu i, ← hZu j]
      exact heq
    exact trkX2_goodEvent_exists_of_continuous (N := N) (Z := ZcanN)
      (by omega) (le_of_lt hT) hcont0 hsep0
  have hEv_open : ∀ n ω, ω ∈ Ev n → ∀ u ∈ Icc (0 : ℝ) T,
      trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) (Zcan u ω) := by
    intro n ω hω u hu
    have hcontU : ContinuousOn (fun v : ℝ => Zcan v ω) (Icc (0 : ℝ) T) :=
      trkX2_canZ_continuous I T hT μ hμ W hData.wiener ω
    have hgood : trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n) (Zcan u ω) := by
      rcases eq_or_lt_of_le hu.1 with hu0 | hu0
      · -- u = 0
        rw [← hu0]
        have h0 := hω.1
        -- hω.1 is at ZcanN (Real.toNNReal 0)
        simpa [Ev, ZcanN] using h0
      rcases eq_or_lt_of_le hu.2 with huT | huT
      · -- u = T
        rw [huT]
        have hT0 := hω.2.1
        have hTto : ((Real.toNNReal T : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T hT.le
        simpa [Ev, ZcanN, hTto] using hT0
      · -- interior
        let S : Set ℝ := {v : ℝ | v ∈ Icc (0 : ℝ) T ∧
          trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n) (Zcan v ω)}
        have hSclosed : IsClosed S :=
          hcontU.preimage_isClosed_of_isClosed isClosed_Icc
            (trkX2_isClosed_goodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n))
        have hmem : u ∈ closure S := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          have hlt : max (0 : ℝ) (u - ε) < min T (u + ε) := by
            refine max_lt (lt_min hT (by linarith)) (lt_min (by linarith) (by linarith))
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
          have hqI : (q : ℝ) ∈ Icc (0 : ℝ) T := by
            constructor
            · exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq1)
            · exact le_of_lt (lt_of_lt_of_le hq2 (min_le_left _ _))
          refine ⟨(q : ℝ), ?_, ?_⟩
          · refine ⟨hqI, ?_⟩
            have hqbox := hω.2.2 q hqI.1 hqI.2
            have hqto : ((Real.toNNReal (q : ℝ) : ℝ≥0) : ℝ) = (q : ℝ) :=
              Real.coe_toNNReal (q : ℝ) hqI.1
            simpa [Ev, ZcanN, hqto] using hqbox
          · rw [Real.dist_eq]
            have h1 : u - ε < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
            have h2 : (q : ℝ) < u + ε := lt_of_lt_of_le hq2 (min_le_right _ _)
            rw [abs_lt]
            constructor <;> linarith
        have hmemS : u ∈ S := by
          rw [← hSclosed.closure_eq]
          exact hmem
        exact hmemS.2
    exact trkX2_eventBox_subset_openBox hgood
  let Zr : ℕ → ℝ≥0 → Config N × Noise N → Config N :=
    fun n t p => trkX2_regSolProc I N (trkX2_cutρ n) p t
  have hZr_reg : ∀ n, IsRegProcess (regKernel I (trkX2_cutρ n)) id I.σ μ W (Zr n) := by
    intro n
    exact trkX2_regSolProc_isRegProcess I (trkX2_cutρ_pos n) μ W hData.wiener measurable_id
  let ζ : ℕ → Config N × Noise N → ℝ≥0∞ :=
    fun n => trkX2_exitTime I N (trkX2_cutρ n) (trkX2_cutM n) (Zr n)
  let Cstop : ℕ → ℝ := fun n =>
    Classical.choose (trkX2_stoppedSys_exists (I := I) (N := N)
      (ρ := trkX2_cutρ n) (M := trkX2_cutM n) (trkX2_cutρ_pos n)
      (le_of_lt (trkX2_cutM_pos n)) μ W hData.wiener)
  have hCstop_spec : ∀ n, StoppedSys (le_refl N) I.σ μ W (ζ n)
      (fun t p i => Zr n (stopT (ζ n p) t) p i)
      (fun t p i => if (t : ℝ≥0∞) < ζ n p then
        forceReg I N (trkX2_cutρ n) (Zr n t p) i else 0)
      (Cstop n) (trkX2_cutM n) := by
    intro n
    exact Classical.choose_spec (trkX2_stoppedSys_exists (I := I) (N := N)
      (ρ := trkX2_cutρ n) (M := trkX2_cutM n) (trkX2_cutρ_pos n)
      (le_of_lt (trkX2_cutM_pos n)) μ W hData.wiener)
  let Zstop : ℕ → ℝ≥0 → Config N × Noise N → Fin N → Phase :=
    fun n t p i => Zr n (stopT (ζ n p) t) p i
  let bstop : ℕ → ℝ≥0 → Config N × Noise N → Fin N → Pos :=
    fun n t p i => if (t : ℝ≥0∞) < ζ n p then
      forceReg I N (trkX2_cutρ n) (Zr n t p) i else 0
  have hStopped : ∀ n, StoppedSys (le_refl N) ν μ W (ζ n) (Zstop n) (bstop n)
      (Cstop n) (trkX2_cutM n) := by
    intro n
    have h := hCstop_spec n
    change StoppedSys (le_refl N) I.σ μ W (ζ n) (Zstop n) (bstop n)
      (Cstop n) (trkX2_cutM n) at h
    have hIσ : I.σ = ν := (wholeI_spec ν hν).2.2.1
    rw [hIσ] at h
    exact h
  let ψ : ℕ → Config N → ℝ := fun n => trkX2_expCut (g n) lam
  have hg_isC3b : ∀ n, ∃ K, Dynkin.IsC3b (g n) K := fun n =>
    trkX2_isC3b_of_compactSupport (hg_cont n) (hg_cs n)
  have hψ_isC3b : ∀ n, ∃ K, Dynkin.IsC3b (ψ n) K := fun n =>
    trkX2_expCut_isC3b (hg_cont n) (hg_cs n) lam
  let Kg : ℕ → ℝ := fun n => Classical.choose (hg_isC3b n)
  have hKg : ∀ n, Dynkin.IsC3b (g n) (Kg n) := fun n =>
    Classical.choose_spec (hg_isC3b n)
  let Kψ : ℕ → ℝ := fun n => Classical.choose (hψ_isC3b n)
  have hKψ : ∀ n, Dynkin.IsC3b (ψ n) (Kψ n) := fun n =>
    Classical.choose_spec (hψ_isC3b n)
  have hKψ_nonneg : ∀ n, 0 ≤ Kψ n := fun n =>
    le_trans (abs_nonneg _) ((hKψ n).bound0 0)
  let Cc : ℕ → ℝ := fun n =>
    Real.exp (|lam| * |Kg n|) *
      ((N : ℝ) * Kψ n * (trkX2_cutM n + Cstop n + 3 * |ν|))
  have hCc_nonneg : ∀ n, 0 ≤ Cc n := by
    intro n
    have h1 := hKψ_nonneg n
    have h2 := (hStopped n).C_nonneg
    have h3 : 0 ≤ trkX2_cutM n := le_of_lt (trkX2_cutM_pos n)
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have hν0 : 0 ≤ |ν| := abs_nonneg ν
    have hExp : 0 ≤ Real.exp (|lam| * |Kg n|) := (Real.exp_pos _).le
    have hFactor : 0 ≤ (N : ℝ) * Kψ n * (trkX2_cutM n + Cstop n + 3 * |ν|) := by
      positivity
    exact mul_nonneg hExp hFactor
  have hrate_div : ∀ (n : ℕ) (z : Config N) (β : Fin N → Pos),
      rate n z β = Dynkin.genK ν (ψ n) z β / ψ n z := by
    intro n z β
    have hpos : 0 < ψ n z := Real.exp_pos _
    rw [hgen n z β]
    field_simp [ne_of_gt (show (0 : ℝ) < trkX2_expCut (g n) lam z from Real.exp_pos _)]
    ring
  have hrate_cont : ∀ n, Continuous fun q : Config N × (Fin N → Pos) =>
      rate n q.1 q.2 := by
    intro n
    exact trkX2_rate_continuous_of_genK (hgen n) (hg_cont n)
  let c : ℕ → ℝ≥0 → Config N × Noise N → ℝ := fun n u p =>
    if live (ζ n p) (u : ℝ) then
      rate n (Zstop n u p) (bstop n u p) else 0
  have hc_meas : ∀ n, Measurable fun q : ℝ≥0 × Config N × Noise N =>
      c n q.1 q.2 := by
    intro n
    have hlive := trkX2_measurableSet_live_nn (hStopped n).stop
    have hZjoint : Measurable fun q : ℝ≥0 × Config N × Noise N =>
        Zstop n q.1 q.2 := by
      have hjoint := Dynkin.measurable_jointZ (hStopped n)
      have hcomp : Measurable fun q : ℝ≥0 × Config N × Noise N =>
          ((q.1 : ℝ), q.2) :=
        (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd
      have h' : Measurable fun q : ℝ≥0 × Config N × Noise N =>
          Zstop n ((q.1 : ℝ).toNNReal) q.2 := hjoint.comp hcomp
      have hEq : (fun q : ℝ≥0 × Config N × Noise N =>
          Zstop n ((q.1 : ℝ).toNNReal) q.2) = fun q => Zstop n q.1 q.2 := by
        funext q
        rw [Real.toNNReal_coe]
      rw [hEq] at h'
      exact h'
    have hBjoint : Measurable fun q : ℝ≥0 × Config N × Noise N =>
        bstop n q.1 q.2 := (hStopped n).b_meas
    have hpair : Measurable fun q : ℝ≥0 × Config N × Noise N =>
        (Zstop n q.1 q.2, bstop n q.1 q.2) := hZjoint.prodMk hBjoint
    have hrate : Measurable fun q : ℝ≥0 × Config N × Noise N =>
        rate n (Zstop n q.1 q.2) (bstop n q.1 q.2) :=
      (hrate_cont n).measurable.comp hpair
    unfold c
    exact Measurable.ite hlive hrate measurable_const
  have hlive_adapted : ∀ (n : ℕ) (u : ℝ≥0),
      MeasurableSet[filt (U := Config N) (N := N) u]
        {p : Config N × Noise N | live (ζ n p) (u : ℝ)} := by
    intro n u
    have hstop := (hStopped n).stop u
    have heq : {p : Config N × Noise N | live (ζ n p) (u : ℝ)} =
        {p : Config N × Noise N | ζ n p ≤ (u : ℝ≥0∞)}ᶜ := by
      ext p
      simp only [live, Real.toNNReal_coe, Set.mem_compl_iff, Set.mem_ofPred_eq]
      constructor
      · intro h; exact not_le.mpr h
      · intro h; exact not_le.mp h
    rw [heq]
    exact hstop.compl
  have hc_adapted : ∀ (n : ℕ) (u : ℝ≥0),
      StronglyMeasurable[filt (U := Config N) (N := N) u]
        (fun p => c n u p) := by
    intro n u
    have hlive := hlive_adapted n u
    have hZ := (hStopped n).adapted u
    have hb := (hStopped n).b_adapted u
    have hrate : Measurable[filt (U := Config N) (N := N) u]
        (fun p => rate n (Zstop n u p) (bstop n u p)) :=
      (hrate_cont n).measurable.comp (hZ.prodMk hb)
    have hmeas : Measurable[filt (U := Config N) (N := N) u]
        (fun p => c n u p) := by
      unfold c
      exact Measurable.ite hlive hrate measurable_const
    exact hmeas.stronglyMeasurable
  have hc_bound : ∀ (n : ℕ) (u : ℝ≥0) (p : Config N × Noise N),
      |c n u p| ≤ Cc n := by
    intro n u p
    unfold c
    by_cases hl : live (ζ n p) (u : ℝ)
    · rw [if_pos hl]
      have hl' : ((u : ℝ≥0) : ℝ≥0∞) < ζ n p := by
        simpa [live, Real.toNNReal_coe] using hl
      have hz : ∀ i : Fin N, ‖(Zstop n u p i).2‖ ≤ trkX2_cutM n :=
        fun i => (hStopped n).v_bdd p u i hl'
      have hβ : ∀ i : Fin N, ‖bstop n u p i‖ ≤ Cstop n :=
        fun i => (hStopped n).b_bdd p u i hl'
      have hgen := Dynkin.abs_genK_le (hKψ n) ν (Zstop n u p) (bstop n u p) hz hβ
      have hinv := trkX2_expCut_inv_bound (hKg n) lam (Zstop n u p)
      have hψinv : |(ψ n (Zstop n u p))⁻¹| ≤ Real.exp (|lam| * |Kg n|) := by
        simpa [ψ] using hinv
      rw [hrate_div n (Zstop n u p) (bstop n u p), abs_div, div_eq_mul_inv,
        ← abs_inv]
      calc |Dynkin.genK ν (ψ n) (Zstop n u p) (bstop n u p)| *
            |(ψ n (Zstop n u p))⁻¹|
          ≤ ((N : ℝ) * Kψ n * (trkX2_cutM n + Cstop n + 3 * |ν|)) *
              Real.exp (|lam| * |Kg n|) := by
            refine mul_le_mul hgen hψinv (abs_nonneg _) ?_
            have h2 := (hStopped n).C_nonneg
            have h3 : 0 ≤ trkX2_cutM n := le_of_lt (trkX2_cutM_pos n)
            have h4 := hKψ_nonneg n
            have h5 : (0 : ℝ) ≤ N := by positivity
            have h6 : 0 ≤ |ν| := abs_nonneg ν
            positivity
          _ = Cc n := by
            dsimp [Cc]
            ring
    · rw [if_neg hl]
      simp only [abs_zero]
      exact hCc_nonneg n
  have hrate_bd : ∀ (n : ℕ) (u : ℝ≥0) (p : Config N × Noise N), live (ζ n p) u →
      |rate n (Zr n u p) (forceReg I N (trkX2_cutρ n) (Zr n u p))| ≤ Cc n := by
    intro n u p hl
    have hb := hc_bound n u p
    unfold c at hb
    rw [if_pos hl] at hb
    have hcond : ((u : ℝ≥0) : ℝ≥0∞) < ζ n p := by
      simpa [live, Real.toNNReal_coe] using hl
    have hZs : Zstop n u p = Zr n u p := by
      funext i
      unfold Zstop
      rw [stopT_of_lt' hcond]
    have hbs : bstop n u p = forceReg I N (trkX2_cutρ n) (Zr n u p) := by
      funext i
      unfold bstop
      rw [if_pos hcond]
    simpa [hZs, hbs] using hb
  -- The cumulative cutoff rate `A n` and its adaptedness.
  let A : ℕ → ℝ≥0 → Config N × Noise N → ℝ := fun n r p =>
    ∫ u in (0 : ℝ)..(r : ℝ), if live (ζ n p) u then
      rate n (Zr n (Real.toNNReal u) p)
        (forceReg I N (trkX2_cutρ n) (Zr n (Real.toNNReal u) p))
      else 0
  have hAad : ∀ (n : ℕ) (r : ℝ≥0),
      Measurable[filt (U := Config N) (N := N) r] (A n r) := by
    intro n r
    have hIσ : I.σ = ν := (wholeI_spec ν hν).2.2.1
    have hS' : StoppedSys (le_refl N) I.σ μ W (ζ n)
        (fun t p i => Zr n (stopT (ζ n p) t) p i)
        (fun t p i => if live (ζ n p) (t : ℝ) then
          forceReg I N (trkX2_cutρ n) (Zr n t p) i else 0)
        (Cstop n) (trkX2_cutM n) := by
      rw [hIσ]
      simpa [Zstop, bstop, live, Real.toNNReal_coe] using hStopped n
    have h := trkX2_A_adapted_of_stopProc (N := N) (μ := μ) (W := W) (I := I)
      (trkX2_cutρ_pos n) (hZr_reg n).adapted (fun p => (hZr_reg n).cont p)
      hS' (rate := rate n) (hrate_cont n) (hCc_nonneg n) (hrate_bd n) r
    simpa [A] using h
  have hAdef : ∀ (n : ℕ) (p : Config N × Noise N) (r : ℝ≥0),
      A n r p = ∫ u in (0 : ℝ)..(r : ℝ),
        if live (ζ n p) u then c n u.toNNReal p else 0 := by
    intro n p r
    refine intervalIntegral.integral_congr fun u hu => ?_
    by_cases hl : live (ζ n p) u
    · have hcond : ((Real.toNNReal u : ℝ≥0) : ℝ≥0∞) < ζ n p := hl
      have hl2 : live (ζ n p) ((Real.toNNReal u : ℝ≥0) : ℝ) := by
        unfold live
        rwa [Real.toNNReal_coe]
      have hZs : Zstop n (Real.toNNReal u) p = Zr n (Real.toNNReal u) p := by
        funext i
        unfold Zstop
        rw [stopT_of_lt' hcond]
      have hbs : bstop n (Real.toNNReal u) p =
          forceReg I N (trkX2_cutρ n) (Zr n (Real.toNNReal u) p) := by
        funext i
        unfold bstop
        rw [if_pos hcond]
      simp only [c, hl, hl2, hZs, hbs, ite_true]
    · simp only [c, hl, ite_false]
  -- The weighted identity for each cutoff, from the stopped signed Dynkin formula.
  exact ⟨hstNN, hsNN_val, htNN_val, hPprob, hP_eq, hZcan_solves, hEv_meas, hEv_mono, hEv_cover, hEv_open, hZr_reg, hCstop_spec, hStopped, hg_isC3b, hψ_isC3b, hKg, hKψ, hKψ_nonneg, hCc_nonneg, hrate_div, hrate_cont, hc_meas, hlive_adapted, hc_adapted, hc_bound, hrate_bd, hAad, hAdef⟩
end VPFPChaos.Tracking.X2
