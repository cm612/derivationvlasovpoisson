module

public import VPFPChaos.Tracking.X2.X2MeshCondPrefix
public import VPFPChaos.Tracking.X2.X2MeshCondCore1

/-!
# X2: second half of the conditional MGF cutoff core
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Tracking VPFPChaos.Tracking.S1 CoulombCutoff MeasureTheory
  ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

set_option maxHeartbeats 800000 in
/-- Second half of the conditional MGF cutoff core. -/
noncomputable def trkX2_meshCond_core2 (N : ℕ)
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
    : MeshCondResult N T C0 m κ L0 ν hT hm hκ hν hν1 fIn W Eref γ hData (hμ0 := hμ0) hN hRange lam f carre Crate hCrate0 hcarre hGen_cont hCarre_cont g rate hg_cont hg_cs hg_eq hrate_eq hgen s t hs0 hst htT hcarre_meas := by
  have hpref : MeshCondFacts N T C0 m κ L0 ν hT hm hκ hν hν1 fIn W Eref γ hData (hμ0 := hμ0) hN hRange lam f carre Crate hCrate0 hcarre hGen_cont hCarre_cont g rate hg_cont hg_cs hg_eq hrate_eq hgen s t hs0 hst htT hcarre_meas :=
    trkX2_meshCond_prefix N T C0 m κ L0 ν hT hm hκ hν hν1 fIn W Eref γ hData (hμ0 := hμ0) hN hRange lam f carre Crate hCrate0 hcarre hGen_cont hCarre_cont g rate hg_cont hg_cs hg_eq hrate_eq hgen s t hs0 hst htT hcarre_meas
  have hmid : MeshCondMid N T C0 m κ L0 ν hT hm hκ hν hν1 fIn W Eref γ hData (hμ0 := hμ0) hN hRange lam f carre Crate hCrate0 hcarre hGen_cont hCarre_cont g rate hg_cont hg_cs hg_eq hrate_eq hgen s t hs0 hst htT hcarre_meas :=
    trkX2_meshCond_core1 N T C0 m κ L0 ν hT hm hκ hν hν1 fIn W Eref γ hData (hμ0 := hμ0) hN hRange lam f carre Crate hCrate0 hcarre hGen_cont hCarre_cont g rate hg_cont hg_cs hg_eq hrate_eq hgen s t hs0 hst htT hcarre_meas
  dsimp only [MeshCondResult]
  dsimp only [MeshCondFacts] at hpref
  dsimp only [MeshCondMid] at hmid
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
  obtain ⟨hDyn, hFactsAe, hZeqW, hAdiffW⟩ := hmid
  have hDyn0 : ∀ (n : ℕ) (G : Config N × Noise N → ℝ),
      Measurable[filt (U := Config N) (N := N) sNN] G →
      (∃ B, ∀ p, |G p| ≤ B) →
      ∫ p, G p * (Real.exp (-A n tNN p) *
          trkX2_expCut (g n) lam (Zstop n tNN p)) ∂P
        = ∫ p, G p * (Real.exp (-A n sNN p) *
            trkX2_expCut (g n) lam (Zstop n sNN p)) ∂P := hDyn
  have hZeqW0 : ∀ (n : ℕ), ∀ᵐ p ∂P, p ∈ Ev n →
      ∀ u ∈ Icc (sNN : ℝ) (tNN : ℝ),
      Zstop n (Real.toNNReal u) p = ZcanN (Real.toNNReal u) p := hZeqW
  have hAdiffW0 : ∀ (n : ℕ), ∀ᵐ p ∂P, p ∈ Ev n → A n tNN p - A n sNN p =
      lam * (∫ u in (sNN : ℝ)..(tNN : ℝ),
        VPFPChaos.Dynkin.genK ν f (Zstop n (Real.toNNReal u) p)
          (forceC N (Zstop n (Real.toNNReal u) p)))
      + ν * lam ^ 2 * (∫ u in (sNN : ℝ)..(tNN : ℝ),
          carre (Zstop n (Real.toNNReal u) p)) := hAdiffW
  -- Bounds, adaptedness and the generic localization theorem.
  have hAbdd : ∀ (n : ℕ) (r : ℝ≥0), ∃ C, ∀ p, |A n r p| ≤ C := by
    intro n r
    refine ⟨Cc n * (r : ℝ), fun p => ?_⟩
    have hb : ∀ u ∈ Set.uIoc (0 : ℝ) (r : ℝ),
        ‖(if live (ζ n p) u then rate n (Zr n (Real.toNNReal u) p)
            (forceReg I N (trkX2_cutρ n) (Zr n (Real.toNNReal u) p)) else 0)‖ ≤ Cc n := by
      intro u _
      by_cases hl : live (ζ n p) u
      · rw [if_pos hl, Real.norm_eq_abs]
        have hl' : live (ζ n p) ((Real.toNNReal u : ℝ≥0)) := by
          unfold live at hl ⊢
          rwa [Real.toNNReal_coe]
        exact hrate_bd n (Real.toNNReal u) p hl'
      · rw [if_neg hl]
        simpa using hCc_nonneg n
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (r : ℝ)) (C := Cc n)
      (f := fun u : ℝ => if live (ζ n p) u then rate n (Zr n (Real.toNNReal u) p)
        (forceReg I N (trkX2_cutρ n) (Zr n (Real.toNNReal u) p)) else 0) hb
    rw [Real.norm_eq_abs] at hnorm
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := r.coe_nonneg
    simpa [A, zero_sub, abs_neg, abs_of_nonneg hr0, mul_comm] using hnorm
  have hEv_openW : ∀ n p, p ∈ Ev n → ∀ u ∈ Icc (sNN : ℝ) (tNN : ℝ),
      trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n)
        (ZcanN (Real.toNNReal u) p) := by
    intro n p hp u hu
    have hsR : (sNN : ℝ) = s := rfl
    have htR : (tNN : ℝ) = t := rfl
    have hu0 : 0 ≤ u := le_trans hs0 (by simpa [hsR] using hu.1)
    have huT : u ≤ T := by
      have h1 : u ≤ t := by simpa [htR] using hu.2
      exact le_trans h1 htT
    have hcoe : ((Real.toNNReal u : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu0
    have h := hEv_open n p hp u ⟨hu0, huT⟩
    simpa [ZcanN, hcoe] using h
  have hZcanN_eq : ZcanN =
      (fun (u : ℝ≥0) ω' => trkX2_canZ (wholeI ν hν) T hT
        (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
        hData.wiener ω' (u : ℝ)) := by
    funext u ω'
    rfl
  let Icarre : Config N × Noise N → ℝ := fun p =>
    ∫ u in (sNN : ℝ)..(tNN : ℝ), carre (ZcanN (Real.toNNReal u) p)
  have hIcarreSM : StronglyMeasurable Icarre := by
    have hIntSM0 : StronglyMeasurable fun p : Config N × Noise N =>
        ∫ u in s..t, carre (trkX2_canZ (wholeI ν hν) T hT
          (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
          hData.wiener p (Real.toNNReal u)) :=
      trkX2_carre_interval_aestronglyMeasurable (T := T) (C0 := C0) (m := m) (κ := κ)
        (ν := ν) (N := N) (carre := carre) hT hν hData hcarre_meas hs0 hst htT
    have hconv : Icarre = fun p : Config N × Noise N =>
        ∫ u in s..t, carre (trkX2_canZ (wholeI ν hν) T hT
          (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
          hData.wiener p (Real.toNNReal u)) := by
      funext p
      simp only [Icarre]
      rw [hsNN_val, htNN_val]
    rw [hconv]
    exact hIntSM0
  let Yn : ℕ → Config N × Noise N → ℝ := fun n p =>
    Real.exp (-A n sNN p) * trkX2_expCut (g n) lam (Zstop n sNN p)
  let Zpn : ℕ → Config N × Noise N → ℝ := fun n p =>
    Real.exp (-A n tNN p) * trkX2_expCut (g n) lam (Zstop n tNN p)
  have hYn_meas : ∀ n, Measurable (Yn n) := by
    intro n
    have hAmeas : Measurable (A n sNN) :=
      (hAad n sNN).mono (VPFPChaos.Dynkin.filt_le (U := Config N) (N := N) sNN) le_rfl
    have hZm : Measurable (Zstop n sNN) :=
      ((hStopped n).adapted sNN).mono
        (VPFPChaos.Dynkin.filt_le (U := Config N) (N := N) sNN) le_rfl
    have hψm : Measurable fun p => trkX2_expCut (g n) lam (Zstop n sNN p) :=
      (trkX2_expCut_contDiff (hg_cont n) lam).continuous.measurable.comp hZm
    exact (Real.continuous_exp.measurable.comp hAmeas.neg).mul hψm
  have hZpn_meas : ∀ n, Measurable (Zpn n) := by
    intro n
    have hAmeas : Measurable (A n tNN) :=
      (hAad n tNN).mono (VPFPChaos.Dynkin.filt_le (U := Config N) (N := N) tNN) le_rfl
    have hZm : Measurable (Zstop n tNN) :=
      ((hStopped n).adapted tNN).mono
        (VPFPChaos.Dynkin.filt_le (U := Config N) (N := N) tNN) le_rfl
    have hψm : Measurable fun p => trkX2_expCut (g n) lam (Zstop n tNN p) :=
      (trkX2_expCut_contDiff (hg_cont n) lam).continuous.measurable.comp hZm
    exact (Real.continuous_exp.measurable.comp hAmeas.neg).mul hψm
  let F : ℕ → Config N × Noise N → ℝ := fun n p =>
    (Zpn n p / Yn n p) * Real.exp (ν * lam ^ 2 * Icarre p)
  have hFmeas : ∀ n, AEStronglyMeasurable (F n) P := by
    intro n
    have hratio : Measurable fun p => Zpn n p / Yn n p :=
      (hZpn_meas n).div (hYn_meas n)
    have hImeas2 : Measurable Icarre := hIcarreSM.measurable
    have hexpI : Measurable fun p : Config N × Noise N =>
        Real.exp (ν * lam ^ 2 * Icarre p) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hImeas2)
    exact (hratio.mul hexpI).aestronglyMeasurable
  have hEqF : ∀ n, ∀ᵐ p ∂P, p ∈ Ev n →
      Real.exp (lam * trkX2_martWin ν f ZcanN (sNN : ℝ) (tNN : ℝ) p) = F n p := by
    intro n
    filter_upwards [hFactsAe, hZeqW0 n, hAdiffW0 n] with p hfac hzeq hadf hp
    have hstR : (sNN : ℝ) ≤ (tNN : ℝ) := by exact_mod_cast hstNN
    have hsI : (sNN : ℝ) ∈ Icc (sNN : ℝ) (tNN : ℝ) := ⟨le_rfl, hstR⟩
    have htI : (tNN : ℝ) ∈ Icc (sNN : ℝ) (tNN : ℝ) := ⟨hstR, le_rfl⟩
    have htoS : Real.toNNReal (sNN : ℝ) = sNN := Real.toNNReal_coe
    have htoT : Real.toNNReal (tNN : ℝ) = tNN := Real.toNNReal_coe
    have hZs : Zstop n sNN p = ZcanN sNN p := by
      have h := hzeq hp (sNN : ℝ) hsI
      simpa [htoS] using h
    have hZt : Zstop n tNN p = ZcanN tNN p := by
      have h := hzeq hp (tNN : ℝ) htI
      simpa [htoT] using h
    have hOpenS : trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n)
        (ZcanN sNN p) := by
      have h := hEv_openW n p hp (sNN : ℝ) hsI
      simpa [htoS] using h
    have hOpenT : trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n)
        (ZcanN tNN p) := by
      have h := hEv_openW n p hp (tNN : ℝ) htI
      simpa [htoT] using h
    have hgs : g n (Zstop n sNN p) = f (ZcanN sNN p) := by
      rw [hZs]
      exact hg_eq n (ZcanN sNN p) hOpenS
    have hgt : g n (Zstop n tNN p) = f (ZcanN tNN p) := by
      rw [hZt]
      exact hg_eq n (ZcanN tNN p) hOpenT
    have hAdZ : A n tNN p - A n sNN p =
        lam * (∫ u in (sNN : ℝ)..(tNN : ℝ),
          VPFPChaos.Dynkin.genK ν f (ZcanN (Real.toNNReal u) p)
            (forceC N (ZcanN (Real.toNNReal u) p)))
        + ν * lam ^ 2 * (∫ u in (sNN : ℝ)..(tNN : ℝ),
            carre (ZcanN (Real.toNNReal u) p)) := by
      rw [hadf hp]
      have hI1 : (∫ u in (sNN : ℝ)..(tNN : ℝ),
          VPFPChaos.Dynkin.genK ν f (Zstop n (Real.toNNReal u) p)
            (forceC N (Zstop n (Real.toNNReal u) p)))
          = ∫ u in (sNN : ℝ)..(tNN : ℝ),
            VPFPChaos.Dynkin.genK ν f (ZcanN (Real.toNNReal u) p)
              (forceC N (ZcanN (Real.toNNReal u) p)) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hstR] at hu
        rw [hzeq hp u hu]
      have hI2 : (∫ u in (sNN : ℝ)..(tNN : ℝ),
          carre (Zstop n (Real.toNNReal u) p))
          = ∫ u in (sNN : ℝ)..(tNN : ℝ), carre (ZcanN (Real.toNNReal u) p) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hstR] at hu
        rw [hzeq hp u hu]
      rw [hI1, hI2]
    have hid := trkX2_gen_martWin_identity (f := f) (g := g n) (ν := ν) (lam := lam)
      (Z := ZcanN) (ZW := Zstop n) (A := A n) (carre := carre) hstNN (p := p) hgs hgt hAdZ
    simpa [F, Zpn, Yn, Icarre] using hid
  have hXmeasNN : AEStronglyMeasurable (fun p : Config N × Noise N =>
      Real.exp (lam * trkX2_martWin ν f ZcanN (sNN : ℝ) (tNN : ℝ) p)) P :=
    trkX2_aestronglyMeasurable_of_good_cover hFmeas hEv_meas hEv_cover hEqF
  have hZWad : ∀ (n : ℕ) (u : ℝ≥0),
      Measurable[filt (U := Config N) (N := N) u] (Zstop n u) := by
    intro n u
    exact (hStopped n).adapted u
  have hGeneric := trkX2_condExp_le_of_cutoffFamily
    (T := T) (C0 := C0) (m := m) (κ := κ) (ν := ν)
    (hT := hT) (hν0 := le_of_lt hν) (hν1 := hν1)
    (N := N) (P := P) (Z := ZcanN) (ZW := Zstop) (A := A)
    (lam := lam) (f := f) (carre := carre) (Crate := Crate)
    hCrate0 hcarre (g := g) hg_cont hg_cs hg_eq
    (s := sNN) (t := tNN) hstNN (htT := htT)
    hZWad hAad hAbdd hXmeasNN
    (Ev := Ev) hEv_meas hEv_mono hEv_cover
    hEv_openW hZeqW0 hDyn0 hAdiffW0
  have htoNN_s : Real.toNNReal s = sNN := by
    ext
    rw [Real.coe_toNNReal]
    · rfl
    · exact hs0
  have hsNN_val0 : (sNN : ℝ) = s := rfl
  have htNN_val0 : (tNN : ℝ) = t := rfl
  simpa [P, htoNN_s, hZcanN_eq, hsNN_val0, htNN_val0] using hGeneric

end VPFPChaos.Tracking.X2
