module

public import VPFPChaos.Tracking.X2.X2MeshCondPrefix

/-!
# X2: first half of the conditional MGF cutoff core
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Tracking VPFPChaos.Tracking.S1 CoulombCutoff MeasureTheory
  ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

set_option maxHeartbeats 800000 in
/-- First half of the conditional MGF cutoff core. -/
noncomputable def trkX2_meshCond_core1 (N : ℕ)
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
    : MeshCondMid N T C0 m κ L0 ν hT hm hκ hν hν1 fIn W Eref γ hData (hμ0 := hμ0) hN hRange lam f carre Crate hCrate0 hcarre hGen_cont hCarre_cont g rate hg_cont hg_cs hg_eq hrate_eq hgen s t hs0 hst htT hcarre_meas := by
  have hpref : MeshCondFacts N T C0 m κ L0 ν hT hm hκ hν hν1 fIn W Eref γ hData (hμ0 := hμ0) hN hRange lam f carre Crate hCrate0 hcarre hGen_cont hCarre_cont g rate hg_cont hg_cs hg_eq hrate_eq hgen s t hs0 hst htT hcarre_meas :=
    trkX2_meshCond_prefix N T C0 m κ L0 ν hT hm hκ hν hν1 fIn W Eref γ hData (hμ0 := hμ0) hN hRange lam f carre Crate hCrate0 hcarre hGen_cont hCarre_cont g rate hg_cont hg_cs hg_eq hrate_eq hgen s t hs0 hst htT hcarre_meas
  dsimp only [MeshCondMid]
  dsimp only [MeshCondFacts] at hpref
  let sNN : ℝ≥0 := ⟨s, hs0⟩
  let tNN : ℝ≥0 := ⟨t, le_trans hs0 hst⟩
  let I : Interaction := wholeI ν hν
  let μ : Measure (Config N) := Measure.pi fun _ : Fin N => initialMeasure fIn
  let hμ : IsProbabilityMeasure μ := inferInstance
  let P : Measure (Config N × Noise N) := sampleLaw N fIn W
  let Zcan : ℝ → Config N × Noise N → Config N :=
    fun u ω => trkX2_canZ I T hT μ hμ W hData.wiener ω u
  let ZcanN : ℝ≥0 → Config N × Noise N → Fin N → Phase :=
    fun u ω => Zcan (u : ℝ) ω
  let Ev : ℕ → Set (Config N × Noise N) := fun n => trkX2_goodEvent N ZcanN 0 T n
  let Zr : ℕ → ℝ≥0 → Config N × Noise N → Config N :=
    fun n t p => trkX2_regSolProc I N (trkX2_cutρ n) p t
  let ζ : ℕ → Config N × Noise N → ℝ≥0∞ :=
    fun n => trkX2_exitTime I N (trkX2_cutρ n) (trkX2_cutM n) (Zr n)
  let Cstop : ℕ → ℝ := fun n =>
    Classical.choose (trkX2_stoppedSys_exists (I := I) (N := N)
      (ρ := trkX2_cutρ n) (M := trkX2_cutM n) (trkX2_cutρ_pos n)
      (le_of_lt (trkX2_cutM_pos n)) μ W hData.wiener)
  let Zstop : ℕ → ℝ≥0 → Config N × Noise N → Fin N → Phase :=
    fun n t p i => Zr n (stopT (ζ n p) t) p i
  let bstop : ℕ → ℝ≥0 → Config N × Noise N → Fin N → Pos :=
    fun n t p i => if (t : ℝ≥0∞) < ζ n p then
      forceReg I N (trkX2_cutρ n) (Zr n t p) i else 0
  let ψ : ℕ → Config N → ℝ := fun n => trkX2_expCut (g n) lam
  let hg_isC3b : ∀ n, ∃ K, Dynkin.IsC3b (g n) K := fun n =>
    trkX2_isC3b_of_compactSupport (hg_cont n) (hg_cs n)
  let hψ_isC3b : ∀ n, ∃ K, Dynkin.IsC3b (ψ n) K := fun n =>
    trkX2_expCut_isC3b (hg_cont n) (hg_cs n) lam
  let Kg : ℕ → ℝ := fun n => Classical.choose (hg_isC3b n)
  let Kψ : ℕ → ℝ := fun n => Classical.choose (hψ_isC3b n)
  let Cc : ℕ → ℝ := fun n =>
    Real.exp (|lam| * |Kg n|) *
      ((N : ℝ) * Kψ n * (trkX2_cutM n + Cstop n + 3 * |ν|))
  let c : ℕ → ℝ≥0 → Config N × Noise N → ℝ := fun n u p =>
    if live (ζ n p) (u : ℝ) then
      rate n (Zstop n u p) (bstop n u p) else 0
  let A : ℕ → ℝ≥0 → Config N × Noise N → ℝ := fun n r p =>
    ∫ u in (0 : ℝ)..(r : ℝ), if live (ζ n p) u then
      rate n (Zr n (Real.toNNReal u) p)
        (forceReg I N (trkX2_cutρ n) (Zr n (Real.toNNReal u) p))
      else 0

  letI : IsProbabilityMeasure (initialMeasure fIn) := hμ0
  letI : IsProbabilityMeasure μ := hμ
  obtain ⟨hstNN, hsNN_val, htNN_val, hPprob, hP_eq, hZcan_solves, hEv_meas, hEv_mono, hEv_cover, hEv_open, hZr_reg, hCstop_spec, hStopped, hg_isC3b, hψ_isC3b, hKg, hKψ, hKψ_nonneg, hCc_nonneg, hrate_div, hrate_cont, hc_meas, hlive_adapted, hc_adapted, hc_bound, hrate_bd, hAad, hAdef⟩ := hpref
  letI : IsProbabilityMeasure P := hPprob
  have hDyn : ∀ (n : ℕ) (G : Config N × Noise N → ℝ),
      Measurable[filt (U := Config N) (N := N) sNN] G →
      (∃ B, ∀ p, |G p| ≤ B) →
      ∫ p, G p * (Real.exp (-A n tNN p) *
          trkX2_expCut (g n) lam (Zstop n tNN p)) ∂P
        = ∫ p, G p * (Real.exp (-A n sNN p) *
            trkX2_expCut (g n) lam (Zstop n sNN p)) ∂P := by
    intro n G hG hB
    have hgen_live : ∀ (u : ℝ≥0) (p : Config N × Noise N), live (ζ n p) u →
        VPFPChaos.Dynkin.genK ν (ψ n) (Zstop n u p) (bstop n u p)
          = c n u p * ψ n (Zstop n u p) := by
      intro u p hl
      unfold c
      rw [if_pos hl]
      exact hgen n (Zstop n u p) (bstop n u p)
    have hPr : Dynkin.Pr μ W = P := by
      simp [Dynkin.Pr, P, μ, sampleLaw]
    obtain ⟨B, hB'⟩ := hB
    have hw := trkX2_weighted_identity_of_stopped (N := N) (ν := ν) (le_of_lt hν)
      (μ := μ) (W := W) hData.wiener (hStopped n) (hKψ n) (hCc_nonneg n)
      (hc_meas n) (hc_bound n) (hAdef n) (hAad n) hstNN (B := B) hG hB' hgen_live
    simpa [hPr, ψ] using hw
  -- Pointwise facts on the good event at almost every sample of the law.
  have hFactsAe : ∀ᵐ p ∂P, ∀ (n : ℕ), p ∈ Ev n →
      ∀ u ∈ Icc (0 : ℝ) T,
        live (ζ n p) u ∧
        Zr n (Real.toNNReal u) p = Zcan u p ∧
        Zstop n (Real.toNNReal u) p = ZcanN (Real.toNNReal u) p ∧
        bstop n (Real.toNNReal u) p = forceC N (Zcan u p) := by
    filter_upwards [hZcan_solves, trkS1_ae_coord_zero fIn W hData.wiener N]
      with p hSol hcoord
    have hSol' : IsSol ν T p.1 p.2 (fun t =>
        trkX2_canZ (wholeI ν hν) T hT
          (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
          hData.wiener p t) := by
      simpa [I, μ, hμ, Zcan] using hSol
    intro n hp u huIT
    have hgp : p ∈ trkX2_goodEvent N
        (fun u ω' => trkX2_canZ (wholeI ν hν) T hT
          (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
          hData.wiener ω' (u : ℝ)) 0 T n := by
      simpa [Ev, ZcanN, Zcan, I, μ, hμ] using hp
    have hreg := trkX2_canZ_eq_regSol_of_goodEvent (hT := hT) (hν := hν)
      (hData := hData) (N := N) (le_trans (by norm_num : 1 ≤ 2) hN)
      (n := n) (ω := p) hSol' hcoord hgp
    have hEq0 : ∀ v ∈ Icc (0 : ℝ) T,
        trkX2_regSolProc I N (trkX2_cutρ n) p (Real.toNNReal v) =
          trkX2_canZ I T hT μ hμ W hData.wiener p v := by
      intro v hv
      have h := hreg v hv
      simpa [I, μ, hμ, Zr, trkX2_regSolProc] using h
    have hlive : live (ζ n p) u :=
      trkX2_live_exitTime_of_goodEvent (N := N) (n := n) (ω := p) (Zr := Zr n)
        (hT := hT) (hν := hν) (hData := hData) (hZr_ad := (hZr_reg n).adapted)
        (hZr_cont := (hZr_reg n).cont) (hEq := hEq0) (hg := hgp) u huIT
    have hZr_eq : Zr n (Real.toNNReal u) p = Zcan u p := by
      have h := hEq0 u huIT
      simpa [Zr, trkX2_regSolProc] using h
    have hstop : stopT (ζ n p) (Real.toNNReal u) = Real.toNNReal u :=
      stopT_of_lt' hlive
    have hcoe : ((Real.toNNReal u : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u huIT.1
    have hZstop_eq : Zstop n (Real.toNNReal u) p = ZcanN (Real.toNNReal u) p := by
      change Zr n (stopT (ζ n p) (Real.toNNReal u)) p =
        Zcan ((Real.toNNReal u : ℝ≥0) : ℝ) p
      rw [hstop, hcoe]
      exact hZr_eq
    have hgood := trkX2_canZ_goodBox_of_goodEvent (hT := hT) (hν := hν)
      (hData := hData) (N := N) (n := n) (ω := p) hgp u huIT
    have hsep := trkX2_isSep_cutRho_of_goodEvent (ν := ν) hν hgood
    have hbstop_eq : bstop n (Real.toNNReal u) p = forceC N (Zcan u p) := by
      have hcond : ((Real.toNNReal u : ℝ≥0) : ℝ≥0∞) < ζ n p := hlive
      have h1 : bstop n (Real.toNNReal u) p =
          forceReg I N (trkX2_cutρ n) (Zr n (Real.toNNReal u) p) := by
        funext i
        unfold bstop
        rw [if_pos hcond]
      rw [h1, hZr_eq]
      funext i
      exact trkX2_forceReg_eq_forceC (N := N) (ν := ν) hν (trkX2_cutρ_pos n) hsep i
    exact ⟨hlive, hZr_eq, hZstop_eq, hbstop_eq⟩
  -- The good-event equalities and rate difference needed by the generic localization.
  have hZeqW : ∀ (n : ℕ), ∀ᵐ p ∂P, p ∈ Ev n → ∀ u ∈ Icc (sNN : ℝ) (tNN : ℝ),
      Zstop n (Real.toNNReal u) p = ZcanN (Real.toNNReal u) p := by
    intro n
    filter_upwards [hFactsAe] with p hfac hp u hu
    have hsR : (sNN : ℝ) = s := rfl
    have htR : (tNN : ℝ) = t := rfl
    have hu0 : 0 ≤ u := le_trans hs0 (by simpa [hsR] using hu.1)
    have huT : u ≤ T := by
      have h1 : u ≤ t := by simpa [htR] using hu.2
      exact le_trans h1 htT
    exact (hfac n hp u ⟨hu0, huT⟩).2.2.1
  have hAdiffW : ∀ (n : ℕ), ∀ᵐ p ∂P, p ∈ Ev n → A n tNN p - A n sNN p =
      lam * (∫ u in (sNN : ℝ)..(tNN : ℝ),
        VPFPChaos.Dynkin.genK ν f (Zstop n (Real.toNNReal u) p)
          (forceC N (Zstop n (Real.toNNReal u) p)))
      + ν * lam ^ 2 * (∫ u in (sNN : ℝ)..(tNN : ℝ),
          carre (Zstop n (Real.toNNReal u) p)) := by
    intro n
    filter_upwards [hFactsAe] with p hfac hp
    have hsR : (sNN : ℝ) = s := rfl
    have htR : (tNN : ℝ) = t := rfl
    have hstR : (sNN : ℝ) ≤ (tNN : ℝ) := by exact_mod_cast hstNN
    have hfacI : ∀ u ∈ Icc (sNN : ℝ) (tNN : ℝ),
        live (ζ n p) u ∧ Zr n (Real.toNNReal u) p = Zcan u p ∧
          Zstop n (Real.toNNReal u) p = ZcanN (Real.toNNReal u) p ∧
          bstop n (Real.toNNReal u) p = forceC N (Zcan u p) := by
      intro u hu
      have hu0 : 0 ≤ u := le_trans hs0 (by simpa [hsR] using hu.1)
      have huT : u ≤ T := by
        have h1 : u ≤ t := by simpa [htR] using hu.2
        exact le_trans h1 htT
      exact hfac n hp u ⟨hu0, huT⟩
    have hpoint : ∀ u ∈ Icc (sNN : ℝ) (tNN : ℝ),
        c n (Real.toNNReal u) p =
          lam * VPFPChaos.Dynkin.genK ν f (Zstop n (Real.toNNReal u) p)
              (forceC N (Zstop n (Real.toNNReal u) p))
            + ν * lam ^ 2 * carre (Zstop n (Real.toNNReal u) p) := by
      intro u hu
      obtain ⟨hlive_u, hZr_u, hZstop_u, hbstop_u⟩ := hfacI u hu
      have huIT : u ∈ Icc (0 : ℝ) T := by
        constructor
        · exact le_trans hs0 (by simpa [hsR] using hu.1)
        · have h1 : u ≤ t := by simpa [htR] using hu.2
          exact le_trans h1 htT
      have hOpen := hEv_open n p hp u huIT
      have hZsu : Zstop n (Real.toNNReal u) p = Zcan u p := by
        rw [hZstop_u]
        change Zcan ((Real.toNNReal u : ℝ≥0) : ℝ) p = Zcan u p
        rw [Real.coe_toNNReal u huIT.1]
      have hcu : c n (Real.toNNReal u) p =
          rate n (Zstop n (Real.toNNReal u) p) (bstop n (Real.toNNReal u) p) := by
        unfold c
        have hl' : live (ζ n p) ((Real.toNNReal u : ℝ≥0) : ℝ) := by
          unfold live
          rwa [Real.toNNReal_coe]
        rw [if_pos hl']
      have hbstop' : bstop n (Real.toNNReal u) p =
          forceC N (Zstop n (Real.toNNReal u) p) := by
        rw [hbstop_u, hZsu]
      have hOpenZ : trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n)
          (Zstop n (Real.toNNReal u) p) := by rwa [hZsu]
      have hrate := hrate_eq n (Zstop n (Real.toNNReal u) p)
        (forceC N (Zstop n (Real.toNNReal u) p)) hOpenZ
      calc c n (Real.toNNReal u) p
          = rate n (Zstop n (Real.toNNReal u) p) (bstop n (Real.toNNReal u) p) := hcu
        _ = rate n (Zstop n (Real.toNNReal u) p)
              (forceC N (Zstop n (Real.toNNReal u) p)) := by rw [hbstop']
        _ = lam * VPFPChaos.Dynkin.genK ν f (Zstop n (Real.toNNReal u) p)
              (forceC N (Zstop n (Real.toNNReal u) p))
            + ν * lam ^ 2 * carre (Zstop n (Real.toNNReal u) p) := hrate
    have hZstop_eq_on : ∀ u ∈ Icc (sNN : ℝ) (tNN : ℝ),
        Zstop n (Real.toNNReal u) p = Zr n (Real.toNNReal u) p := by
      intro u hu
      have hlive_u := (hfacI u hu).1
      have hstop : stopT (ζ n p) (Real.toNNReal u) = Real.toNNReal u :=
        stopT_of_lt' hlive_u
      show Zr n (stopT (ζ n p) (Real.toNNReal u)) p = Zr n (Real.toNNReal u) p
      rw [hstop]
    have hZrU_cont : Continuous fun u : ℝ => Zr n (Real.toNNReal u) p :=
      (hZr_reg n).cont p |>.comp continuous_real_toNNReal
    have hGcontOn : ContinuousOn (fun u : ℝ =>
        VPFPChaos.Dynkin.genK ν f (Zstop n (Real.toNNReal u) p)
          (forceC N (Zstop n (Real.toNNReal u) p))) (Icc (sNN : ℝ) (tNN : ℝ)) := by
      have hbase : ContinuousOn (fun u : ℝ =>
          VPFPChaos.Dynkin.genK ν f (Zr n (Real.toNNReal u) p)
            (forceC N (Zr n (Real.toNNReal u) p))) (Icc (sNN : ℝ) (tNN : ℝ)) := by
        intro u hu
        have hZr_u := (hfacI u hu).2.1
        have huIT : u ∈ Icc (0 : ℝ) T := by
          constructor
          · exact le_trans hs0 (by simpa [hsR] using hu.1)
          · have h1 : u ≤ t := by simpa [htR] using hu.2
            exact le_trans h1 htT
        have hcont_at_z := hGen_cont n (Zcan u p) (hEv_open n p hp u huIT)
        have hcont_at_z' : ContinuousAt (fun z : Config N =>
            VPFPChaos.Dynkin.genK ν f z (forceC N z))
            (Zr n (Real.toNNReal u) p) := by
          rw [hZr_u]
          exact hcont_at_z
        have hcomp := ContinuousAt.comp (f := fun v : ℝ => Zr n (Real.toNNReal v) p)
          hcont_at_z' hZrU_cont.continuousAt
        exact hcomp.continuousWithinAt
      refine hbase.congr ?_
      intro u hu
      change VPFPChaos.Dynkin.genK ν f (Zstop n (Real.toNNReal u) p)
          (forceC N (Zstop n (Real.toNNReal u) p)) =
        VPFPChaos.Dynkin.genK ν f (Zr n (Real.toNNReal u) p)
          (forceC N (Zr n (Real.toNNReal u) p))
      rw [hZstop_eq_on u hu]
    have hCcontOn : ContinuousOn (fun u : ℝ =>
        carre (Zstop n (Real.toNNReal u) p)) (Icc (sNN : ℝ) (tNN : ℝ)) := by
      have hbase : ContinuousOn (fun u : ℝ =>
          carre (Zr n (Real.toNNReal u) p)) (Icc (sNN : ℝ) (tNN : ℝ)) := by
        intro u hu
        have hZr_u := (hfacI u hu).2.1
        have huIT : u ∈ Icc (0 : ℝ) T := by
          constructor
          · exact le_trans hs0 (by simpa [hsR] using hu.1)
          · have h1 : u ≤ t := by simpa [htR] using hu.2
            exact le_trans h1 htT
        have hcont_at_z := hCarre_cont n (Zcan u p) (hEv_open n p hp u huIT)
        have hcont_at_z' : ContinuousAt carre (Zr n (Real.toNNReal u) p) := by
          rw [hZr_u]
          exact hcont_at_z
        have hcomp := ContinuousAt.comp (f := fun v : ℝ => Zr n (Real.toNNReal v) p)
          hcont_at_z' hZrU_cont.continuousAt
        exact hcomp.continuousWithinAt
      refine hbase.congr ?_
      intro u hu
      change carre (Zstop n (Real.toNNReal u) p) = carre (Zr n (Real.toNNReal u) p)
      rw [hZstop_eq_on u hu]
    have hc_zero : ∀ (u : ℝ≥0) (q : Config N × Noise N),
        ¬ live (ζ n q) (u : ℝ) → c n u q = 0 := by
      intro u q hnot
      unfold c
      rw [if_neg hnot]
    exact trkX2_adiff_of_pointwise (ζ := ζ n) (c := c n) (Cc := Cc n)
      (hc_meas n) (hc_bound n) hc_zero (hAdef n) hstNN p
      (G := fun u : ℝ => VPFPChaos.Dynkin.genK ν f (Zstop n (Real.toNNReal u) p)
          (forceC N (Zstop n (Real.toNNReal u) p)))
      (C := fun u : ℝ => carre (Zstop n (Real.toNNReal u) p)) lam ν hpoint
      hGcontOn hCcontOn
  exact ⟨hDyn, hFactsAe, hZeqW, hAdiffW⟩

end VPFPChaos.Tracking.X2
