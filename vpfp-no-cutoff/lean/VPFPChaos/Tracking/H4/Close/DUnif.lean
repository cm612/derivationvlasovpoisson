module

public import VPFPChaos.Tracking.H3.Close.FiniteDensity
public import VPFPChaos.Tracking.H4.Close.DJoint

/-!
# Uniform-in-time density bound for the weighted marginals

Copy of `trkH3Fin_density_bound` with the two `s`-independent ingredients taken as parameters: the
bounds `Mu`, `Mg` of the backward test, and the regular-process constant `Dreg` of `Pr_regSol_le`
(valid for all times `≤ T`). The resulting constant `ofReal(exp(Cwt)) * Dreg * vol(box)^(n-l)`
is the same for every `s ∈ [0,t]`, which gives `trkH4d_uniform_D`.

Main declarations: `trkH4d_perS`, `trkH4d_uniform_D`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open VPFPChaos.Tracking.H3Close
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H3
open VPFPChaos VPFPChaos.Tracking VPFPChaos.Tracking.Interface VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.Support VPFPChaos.Tracking.F1 VPFPChaos.Tracking.F3 VPFPChaos.Dynkin

/-- The regular-process initial law `μH` of the H3 density argument. -/
noncomputable def trkH4d_muH (n : ℕ) (fIn : Phase → ℝ) :
    Measure (VPFPChaos.Hierarchy.UH n) :=
  (Measure.pi fun _ : Fin n => initialMeasure fIn).prod (Measure.dirac (0 : Pos))

/-- Per-time density bound of `trkH3_hk` with explicit `s`-independent constants. -/
lemma trkH4d_perS
    {T C0 m κ : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ)
    {M0 : ℝ} {b : ℝ} {L0 : ℝ} (hL0pos : 0 < L0)
    {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hrange : InRange L0 ν N)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase} {C₀' : ℝ}
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {n : ℕ} (hnlo : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH3_Backward ν t E u Gfun) (mfun : ℝ → ℝ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t)
    {l : ℕ} (hl : l ≤ n) {α : ℝ}
    (hα : α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2))
    {Mu Mg : ℝ} (hMu_nn : 0 ≤ Mu) (hMg_nn : 0 ≤ Mg)
    (hu_bd : ∀ r ∈ Icc (0 : ℝ) t, ∀ z : Phase, |u r z| ≤ Mu)
    (hG_bd : ∀ r ∈ Icc (0 : ℝ) t, ∀ z : Phase, ‖Gfun r z‖ ≤ Mg)
    {Dreg : ℝ≥0∞} (hDreg_ne : Dreg ≠ ⊤)
    (hNpos : 0 < N) (hnpos : 0 < n) (hνpos : 0 < ν)
    (hPr : ∀ t' : ℝ≥0, (t' : ℝ) ≤ T → ∀ A : Set (Config n), MeasurableSet A →
      (VPFPChaos.Dynkin.Pr (trkH4d_muH n fIn) W : Measure (Samp (VPFPChaos.Hierarchy.UH n) n))
        ((fun p => trkH3Fin_Zr N n hNpos hnpos ν hνpos t' p) ⁻¹' A)
          ≤ Dreg * (volume : Measure (Config n)) A) :
    trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s
        ≤ (ENNReal.ofReal (Real.exp (trkH3Fin_Cwt N n T b Mu Mg (mfun t))) * Dreg
            * (volume (trkH3Fin_box N m) : ℝ≥0∞) ^ (n - l)) • (volume : Measure (Fin l → Phase)) ∧
      trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s (trkH3Fin_support N m l)ᶜ = 0 := by
  classical
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  haveI : IsProbabilityMeasure (initialMeasure fIn) :=
    trkF1_initialMeasure_isProb hD.mass
  haveI hWprob : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI hPprob : IsProbabilityMeasure P := by
    dsimp [P, sampleLaw]
    infer_instance
  let wt : Config n × Noise n → ℝ := fun ω =>
    trkH3_weight φ m N b M0 T E l hl α u Gfun mfun Z t s ω
  let μw : Measure (Config n × Noise n) :=
    P.withDensity (fun ω => ENNReal.ofReal (wt ω))
  let fl : (Config n × Noise n) → (Fin l → Phase) :=
    fun ω i => Z ω s (Fin.castLE hl i)
  let Mwt : ℝ := Real.exp (trkH3Fin_Cwt N n T b Mu Mg (mfun t))
  have hMwt_pos : 0 < Mwt := Real.exp_pos _
  have hwt_le : ∀ ω, wt ω ≤ Mwt := fun ω => by
    dsimp only [wt, Mwt]
    exact trkH3Fin_weight_le_exp (φ := φ) (m := m) (N := N) (n := n)
      (k := l) (hk := hl) (ν := ν) (b := b) (M0 := M0) (T := T) (t := t)
      (s := s) (α := α) (E := E) (u := u) (Gfun := Gfun) (mfun := mfun) (Z := Z)
      hN ht hs hα hMu_nn hMg_nn hu_bd hG_bd ω
  let χ : (Config n × Noise n) → ℝ := fun ω =>
    trkH3_chi φ m N b M0 T E (Z ω) s
  have hχ_ae : AEMeasurable χ P := by
    dsimp [χ, P]
    exact trkH3Fin_chi_aemeasurable (φ := φ) hφ hT hm hκ hN hL0pos hrange hnlo
      hD hZ s hsT
  let χm : (Config n × Noise n) → ℝ := hχ_ae.mk χ
  have hχm_meas : Measurable χm := hχ_ae.measurable_mk
  have hχ_ae_eq : χ =ᵐ[P] χm := hχ_ae.ae_eq_mk
  have hχ01 : ∀ ω, χ ω = 0 ∨ χ ω = 1 := by
    intro ω
    dsimp [χ]
    unfold trkH3_chi
    split_ifs <;> simp
  let Eχ : Set (Config n × Noise n) := {ω | χm ω = 1}
  have hEχ_meas : MeasurableSet Eχ := by
    have h : Eχ = χm ⁻¹' ({1} : Set ℝ) := rfl
    rw [h]
    exact hχm_meas (measurableSet_singleton 1)
  have hgoodχ : ∀ᵐ ω ∂P, (χ ω = 1 ↔ ω ∈ Eχ) := by
    filter_upwards [hχ_ae_eq] with ω hω
    constructor
    · intro h1
      show χm ω = 1
      rw [← hω]
      exact h1
    · intro hm
      rw [hω]
      exact hm
  have hwt_ind : ∀ᵐ ω ∂P, ENNReal.ofReal (wt ω) ≤
      Eχ.indicator (fun _ => ENNReal.ofReal Mwt) ω := by
    filter_upwards [hgoodχ] with ω hiff
    rcases hχ01 ω with h0 | h1
    · have hnot : ω ∉ Eχ := fun hm => by
        have := hiff.mpr hm
        rw [h0] at this
        norm_num at this
      have hwt0 : wt ω = 0 := by
        dsimp [wt]
        unfold trkH3_weight
        have hχ0 : trkH3_chi φ m N b M0 T E (Z ω) s = 0 := h0
        simp [hχ0]
      simp [hwt0, Set.indicator_of_notMem hnot]
    · have hmem : ω ∈ Eχ := hiff.mp h1
      have hle : ENNReal.ofReal (wt ω) ≤ ENNReal.ofReal Mwt :=
        ENNReal.ofReal_le_ofReal (hwt_le ω)
      simpa [Set.indicator_of_mem hmem] using hle
  have hμw_le : μw ≤ ENNReal.ofReal Mwt • P := by
    refine Measure.le_iff.2 fun A hA => ?_
    dsimp [μw]
    rw [withDensity_apply _ hA, Measure.smul_apply, smul_eq_mul]
    calc (∫⁻ ω in A, ENNReal.ofReal (wt ω) ∂P)
        ≤ ∫⁻ ω in A, ENNReal.ofReal Mwt ∂P := by
          refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hwt_le ω)
      _ = ENNReal.ofReal Mwt * P A := by rw [setLIntegral_const]
  have hμw_Ec_zero : μw Eχᶜ = 0 := by
    dsimp [μw]
    rw [withDensity_apply _ hEχ_meas.compl]
    have hzero : ∫⁻ ω in Eχᶜ, ENNReal.ofReal (wt ω) ∂P = 0 := by
      have hle0 : ∫⁻ ω in Eχᶜ, ENNReal.ofReal (wt ω) ∂P ≤
          ∫⁻ _ω in Eχᶜ, (0 : ℝ≥0∞) ∂P := by
        refine setLIntegral_mono_ae aemeasurable_const ?_
        filter_upwards [hgoodχ] with ω hiff hmem
        rcases hχ01 ω with h0 | h1
        · have hwt0 : wt ω = 0 := by
            dsimp [wt]
            unfold trkH3_weight
            have hχ0 : trkH3_chi φ m N b M0 T E (Z ω) s = 0 := h0
            simp [hχ0]
          simp [hwt0]
        · have hmemE : ω ∈ Eχ := hiff.mp h1
          exact absurd hmemE hmem
      simpa using hle0
    exact hzero
  have hχ1_ae_mu : ∀ᵐ ω ∂μw, χ ω = 1 := by
    have hac : μw ≪ P := withDensity_absolutelyContinuous P _
    have hE : ∀ᵐ ω ∂μw, ω ∈ Eχ := by
      rw [MeasureTheory.ae_iff]
      have hset : {ω : Config n × Noise n | ¬ ω ∈ Eχ} = Eχᶜ := rfl
      rw [hset]
      exact hμw_Ec_zero
    filter_upwards [hE, hac.ae_le hgoodχ] with ω hmem hiff
    exact hiff.mpr hmem
  let GoodSol : Set (Config n × Noise n) :=
    {ω | trkH3_IsSolN N ν T ω.1 ω.2 (Z ω) ∧ ∀ i : Fin n, (ω.2 i) 0 = 0}
  have hGoodSol_P : ∀ᵐ ω ∂P, ω ∈ GoodSol := by
    have hnoise : ∀ᵐ ω ∂P, ∀ i : Fin n, (ω.2 i) 0 = 0 := by
      dsimp [P]
      exact VPFPChaos.Tracking.S1.trkS1_ae_coord_zero fIn W hD.wiener n
    filter_upwards [hZ, hnoise] with ω hsol hw0
    exact ⟨hsol, hw0⟩
  have hGoodSol_mu : ∀ᵐ ω ∂μw, ω ∈ GoodSol :=
    (withDensity_absolutelyContinuous P _).ae_le hGoodSol_P
  let I : Interaction := trkF1_scaledI N n hNpos hnpos ν hνpos
  let ρ : ℝ := trkH3Fin_rho N
  have hρ : 0 < ρ := trkH3Fin_rho_pos hNpos
  let snn : ℝ≥0 := ⟨s, hs.1⟩
  have hsnn : (snn : ℝ) = s := rfl
  let Gmeas : (Config n × Noise n) → (Fin l → Phase) :=
    fun ω i => trkH3Fin_Zr N n hNpos hnpos ν hνpos snn
      ((ω.1, (0 : Pos)), ω.2) (Fin.castLE hl i)
  have hZr_meas : Measurable (fun ω : Config n × Noise n =>
      trkH3Fin_Zr N n hNpos hnpos ν hνpos snn ((ω.1, (0 : Pos)), ω.2)) :=
    trkH3Fin_Zr_measurable N n hNpos hnpos ν hνpos hs.1
  have hGmeas_meas : Measurable Gmeas := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (measurable_pi_apply (Fin.castLE hl i)).comp hZr_meas
  have hfl_ae : fl =ᵐ[μw] Gmeas := by
    filter_upwards [hχ1_ae_mu, hGoodSol_mu] with ω hχ1ω hgood
    have hlt : s < trkH3_tau φ m N b M0 T E (Z ω) := by
      dsimp [χ] at hχ1ω
      unfold trkH3_chi at hχ1ω
      split_ifs at hχ1ω with h
      · exact h
      · norm_num at hχ1ω
    have hZs := trkH3Fin_eq_Zr_on_chi (φ := φ) (m := m) (N := N) (n := n)
      (ν := ν) (b := b) (M0 := M0) (T := T) (s := s) (E := E) (Z := Z)
      hNpos hnpos hνpos hs.1 ω hgood.1 hgood.2 hsT hlt
    funext i
    exact congrFun hZs (Fin.castLE hl i)
  have hhk_map : trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s =
      μw.map Gmeas := by
    unfold trkH3_hk
    exact Measure.map_congr hfl_ae
  let box : Set Phase := trkH3Fin_box N m
  have hbox_meas : MeasurableSet box := trkH3Fin_box_measurable N m
  have hbox_vol_lt : (volume : Measure Phase) box < ⊤ := by
    dsimp [box, trkH3Fin_box]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top
  haveI : NeZero n := ⟨by omega⟩
  let μ0 : Measure (Config n) := Measure.pi fun _ : Fin n => initialMeasure fIn
  let μH : Measure (VPFPChaos.Hierarchy.UH n) := μ0.prod (Measure.dirac (0 : Pos))
  have hRegProc : IsRegProcess (regKernel I ρ)
      (fun u : VPFPChaos.Hierarchy.UH n => u.1) I.σ μH W
      (trkH3Fin_Zr N n hNpos hnpos ν hνpos) := by
    haveI : IsProbabilityMeasure μ0 := by dsimp [μ0]; infer_instance
    haveI : IsProbabilityMeasure μH := by dsimp [μH]; infer_instance
    exact trkH3Fin_Zr_isRegProcess N n hNpos hnpos ν hνpos μH W hD.wiener
  have hμ0_le : μ0 ≤ ENNReal.ofReal ((max C0 1) ^ n) • (volume : Measure (Config n)) :=
    trkH3Fin_pi_initial_le (N := N) (n := n) hD hm hκ
  have hfst_eq : μH.map Prod.fst = μ0 := by
    dsimp [μH]
    rw [Measure.map_fst_prod]
    simp
  have hfst : μH.map Prod.fst ≤ ENNReal.ofReal ((max C0 1) ^ n) •
      (volume : Measure (Config n)) := by
    rwa [hfst_eq]
  have hK : RegKernel I ρ (regKernel I ρ) := regKernel_isRegKernel I hρ
  haveI : IsFiniteMeasure μ0 := by dsimp [μ0]; infer_instance
  haveI : IsFiniteMeasure μH := by dsimp [μH]; infer_instance
  let Zrs : Samp (VPFPChaos.Hierarchy.UH n) n → Config n :=
    fun p => trkH3Fin_Zr N n hNpos hnpos ν hνpos snn p
  have hZrs_meas : Measurable Zrs := by
    have hZeq : Zrs = fun p : Samp (VPFPChaos.Hierarchy.UH n) n =>
        regSol (Real.sqrt (2 * I.σ)) (forceKt (regKernel I ρ) n) p.2 p.1.1 s := by
      funext p
      dsimp [Zrs, trkH3Fin_Zr, I, ρ, snn]
      rw [hsnn]
    obtain ⟨L, hL⟩ := forceKt_lipschitz (I := I) (ρ := ρ)
      (regKernel_isRegKernel I hρ) n
    have hcont : Continuous (fun q : Config n × Noise n =>
        regSol (Real.sqrt (2 * I.σ)) (forceKt (regKernel I ρ) n) q.2 q.1 s) :=
      regSol_continuous_init hL _ hs.1
    have hcomp : Measurable (fun p : Samp (VPFPChaos.Hierarchy.UH n) n =>
        (p.1.1, p.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    rw [hZeq]
    exact hcont.measurable.comp hcomp
  let lift : Config n × Noise n → Samp (VPFPChaos.Hierarchy.UH n) n :=
    fun ω => ((ω.1, (0 : Pos)), ω.2)
  have hlift_meas : Measurable lift :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hPr_eq : P.map lift = VPFPChaos.Dynkin.Pr μH W := by
    have hf : Measurable (fun z : Config n => (z, (0 : Pos))) :=
      measurable_id.prodMk measurable_const
    have hmap := Measure.map_prod_map
      (μa := Measure.pi fun _ : Fin n => initialMeasure fIn)
      (μc := Measure.pi fun _ : Fin n => W)
      (f := fun z : Config n => (z, (0 : Pos))) (g := id) hf measurable_id
    rw [Measure.map_id] at hmap
    rw [← Measure.prod_dirac (μ := Measure.pi fun _ : Fin n => initialMeasure fIn)
      (y := (0 : Pos))] at hmap
    have hlift_eq : lift = Prod.map (fun z : Config n => (z, (0 : Pos))) id := rfl
    dsimp only [P, sampleLaw, VPFPChaos.Dynkin.Pr, μH, μ0]
    rw [hlift_eq]
    exact hmap.symm
  have hpoint_incl : ∀ (A : Set (Fin l → Phase)) (ω : Config n × Noise n),
      ω ∈ (Gmeas ⁻¹' A) ∩ Eχ → ω ∈ GoodSol → χ ω = χm ω →
      Zrs (lift ω) ∈ trkH3Fin_cyl n l hl A box := by
    intro A ω hmem hgood hχeq
    have hχ1 : trkH3_chi φ m N b M0 T E (Z ω) s = 1 := by
      have hm : χm ω = 1 := hmem.2
      dsimp [χ] at hχeq ⊢
      rw [hχeq]
      exact hm
    have hlt : s < trkH3_tau φ m N b M0 T E (Z ω) := by
      unfold trkH3_chi at hχ1
      split_ifs at hχ1 with h
      · exact h
      · norm_num at hχ1
    have hZs := trkH3Fin_eq_Zr_on_chi (φ := φ) (m := m) (N := N) (n := n)
      (ν := ν) (b := b) (M0 := M0) (T := T) (s := s) (E := E) (Z := Z)
      hNpos hnpos hνpos hs.1 ω hgood.1 hgood.2 hsT hlt
    have hbounds := trkH3Fin_bounds_of_chi (φ := φ) (m := m) (N := N) (b := b)
      (M0 := M0) (T := T) (E := E) (n := n) (Z := Z ω) hsT hχ1
    refine ⟨?_, ?_⟩
    · have hGA := hmem.1
      have : Gmeas ω ∈ A := hGA
      -- first l coordinates of `Zr` are those of `Z`
      simpa [Gmeas, Zrs, lift, hZs] using this
    · intro i hi
      have hZi : Z ω s i ∈ box := by
        refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩
        · exact hbounds.2.2.1 i
        · exact hbounds.2.1 i
      have hEq : Z ω s i = Zrs (lift ω) i := by
        dsimp [Zrs, lift]
        exact congrFun hZs i
      rw [← hEq]
      exact hZi
  have hFullGood : ∀ᵐ ω ∂P, ω ∈ GoodSol ∧ χ ω = χm ω := by
    filter_upwards [hGoodSol_P, hχ_ae_eq] with ω h1 h2
    exact ⟨h1, h2⟩
  let Dk : ℝ≥0∞ := ENNReal.ofReal Mwt * Dreg * (volume box) ^ (n - l)
  have hDk_ne : Dk ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDreg_ne) ?_
    exact ENNReal.pow_ne_top hbox_vol_lt.ne
  have h_lA_le : ∀ A : Set (Fin l → Phase), MeasurableSet A →
      trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s A ≤ Dk * volume A := by
    intro A hA
    let Cyl : Set (Config n) := trkH3Fin_cyl n l hl A box
    have hCyl_meas : MeasurableSet Cyl :=
      trkH3Fin_cyl_measurable (n := n) (l := l) (hl := hl) hA hbox_meas
    have hCyl_vol : (volume : Measure (Config n)) Cyl =
        volume A * (volume box) ^ (n - l) :=
      VPFPChaos.Hierarchy.volume_marg_box n hl A box
    have hPrC := hPr snn (by rw [hsnn]; exact le_trans hs.2 ht.2) Cyl hCyl_meas
    have hA0_meas : MeasurableSet ((Gmeas ⁻¹' A) ∩ Eχ) :=
      (hGmeas_meas hA).inter hEχ_meas
    have hA0_le : P ((Gmeas ⁻¹' A) ∩ Eχ) ≤
        P ((fun ω : Config n × Noise n => Zrs (lift ω)) ⁻¹' Cyl) := by
      refine measure_mono_ae ?_
      filter_upwards [hFullGood] with ω hFG
      intro hmem
      exact hpoint_incl A ω hmem hFG.1 hFG.2
    have hP_pre_eq : P ((fun ω : Config n × Noise n => Zrs (lift ω)) ⁻¹' Cyl) =
        (VPFPChaos.Dynkin.Pr μH W) (Zrs ⁻¹' Cyl) := by
      calc P ((fun ω : Config n × Noise n => Zrs (lift ω)) ⁻¹' Cyl)
          = P (lift ⁻¹' (Zrs ⁻¹' Cyl)) := rfl
        _ = (P.map lift) (Zrs ⁻¹' Cyl) :=
              (Measure.map_apply hlift_meas (hZrs_meas hCyl_meas)).symm
        _ = (VPFPChaos.Dynkin.Pr μH W) (Zrs ⁻¹' Cyl) := by rw [hPr_eq]
    have hP_le : P ((Gmeas ⁻¹' A) ∩ Eχ) ≤ Dreg * volume Cyl :=
      hA0_le.trans (hP_pre_eq.le.trans hPrC)
    have hμwA : μw (Gmeas ⁻¹' A) ≤ ENNReal.ofReal Mwt * (Dreg * volume Cyl) := by
      have h1 : μw (Gmeas ⁻¹' A) ≤
          ∫⁻ ω in Gmeas ⁻¹' A, Eχ.indicator (fun _ => ENNReal.ofReal Mwt) ω ∂P := by
        dsimp [μw]
        rw [withDensity_apply _ (hGmeas_meas hA)]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hwt_ind] with ω hω
        exact hω
      have h2 : ∫⁻ ω in Gmeas ⁻¹' A, Eχ.indicator (fun _ => ENNReal.ofReal Mwt) ω ∂P =
          ENNReal.ofReal Mwt * P ((Gmeas ⁻¹' A) ∩ Eχ) := by
        rw [setLIntegral_indicator hEχ_meas (fun _ => ENNReal.ofReal Mwt),
          setLIntegral_const, Set.inter_comm]
      calc μw (Gmeas ⁻¹' A)
          ≤ ENNReal.ofReal Mwt * P ((Gmeas ⁻¹' A) ∩ Eχ) := h1.trans_eq h2
        _ ≤ ENNReal.ofReal Mwt * (Dreg * volume Cyl) := by
            exact mul_le_mul_of_nonneg_left hP_le bot_le
    calc trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s A
        = (μw.map Gmeas) A := by rw [hhk_map]
      _ = μw (Gmeas ⁻¹' A) := Measure.map_apply hGmeas_meas hA
      _ ≤ ENNReal.ofReal Mwt * (Dreg * volume Cyl) := hμwA
      _ = ENNReal.ofReal Mwt * (Dreg * (volume A * (volume box) ^ (n - l))) := by
          rw [hCyl_vol]
      _ = Dk * volume A := by
          dsimp [Dk]
          ac_rfl
  have hμle : trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s ≤
      Dk • (volume : Measure (Fin l → Phase)) := by
    refine Measure.le_iff.2 fun A hA => ?_
    simpa [smul_apply, smul_eq_mul] using h_lA_le A hA
  have hμw_fin : IsFiniteMeasure μw := by
    constructor
    have hPuniv : P Set.univ = 1 := by simp
    have h1 : μw Set.univ ≤ ENNReal.ofReal Mwt := by
      simpa [smul_apply, smul_eq_mul, hPuniv] using
        (Measure.le_iff.1 hμw_le) Set.univ MeasurableSet.univ
    exact lt_of_le_of_lt h1 (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)
  haveI : IsFiniteMeasure μw := hμw_fin
  haveI : IsFiniteMeasure
      (trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s) := by
    rw [hhk_map]
    infer_instance
  haveI : SigmaFinite (volume : Measure (Fin l → Phase)) := by
    haveI : SigmaFinite (volume : Measure Phase) := by
      change SigmaFinite ((volume : Measure Pos).prod (volume : Measure Pos))
      infer_instance
    infer_instance
  have hac : trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s ≪
      (volume : Measure (Fin l → Phase)) :=
    Measure.absolutelyContinuous_of_le_smul hμle
  have hdens_le_D : ∀ᵐ z ∂(volume : Measure (Fin l → Phase)),
      (trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s).rnDeriv
        (volume : Measure (Fin l → Phase)) z ≤ Dk := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (Measure.measurable_rnDeriv _ _) fun C hC _ => ?_
    rw [Measure.setLIntegral_rnDeriv' hac hC, setLIntegral_const]
    have hC_le := (Measure.le_iff.1 hμle) C hC
    simpa [smul_apply, smul_eq_mul] using hC_le
  have hsupport_zero :
      trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s
        (trkH3Fin_support N m l)ᶜ = 0 := by
    have hG_ae_S : ∀ᵐ ω ∂μw, Gmeas ω ∈ trkH3Fin_support N m l := by
      filter_upwards [hχ1_ae_mu, hGoodSol_mu] with ω hχ1ω hgood
      have hχ1 : trkH3_chi φ m N b M0 T E (Z ω) s = 1 := hχ1ω
      have hlt : s < trkH3_tau φ m N b M0 T E (Z ω) := by
        unfold trkH3_chi at hχ1
        split_ifs at hχ1 with h
        · exact h
        · norm_num at hχ1
      have hZs := trkH3Fin_eq_Zr_on_chi (φ := φ) (m := m) (N := N) (n := n)
        (ν := ν) (b := b) (M0 := M0) (T := T) (s := s) (E := E) (Z := Z)
        hNpos hnpos hνpos hs.1 ω hgood.1 hgood.2 hsT hlt
      have hbounds := trkH3Fin_bounds_of_chi (φ := φ) (m := m) (N := N)
        (b := b) (M0 := M0) (T := T) (E := E) (n := n) (Z := Z ω) hsT hχ1
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩
        · have h := hbounds.2.2.1 (Fin.castLE hl i)
          simpa [Gmeas, hZs] using h
        · have h := hbounds.2.1 (Fin.castLE hl i)
          simpa [Gmeas, hZs] using h
      · have hcast : Fin.castLE hl i ≠ Fin.castLE hl j :=
          fun h => hij (Fin.castLE_injective hl h)
        have h := hbounds.2.2.2 (Fin.castLE hl i) (Fin.castLE hl j) hcast
        simpa [Gmeas, hZs] using h
    have hpre_zero : μw ((Gmeas ⁻¹' trkH3Fin_support N m l)ᶜ) = 0 := by
      rw [MeasureTheory.ae_iff] at hG_ae_S
      exact hG_ae_S
    rw [hhk_map, Measure.map_apply hGmeas_meas
      (trkH3Fin_support_measurable N m l).compl]
    simpa [Set.preimage_compl] using hpre_zero
  have hdens_zero : ∀ᵐ z ∂(volume : Measure (Fin l → Phase)),
      z ∉ trkH3Fin_support N m l →
        (trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s).rnDeriv
          (volume : Measure (Fin l → Phase)) z = 0 := by
    have h0 : ∫⁻ z in (trkH3Fin_support N m l)ᶜ,
        (trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s).rnDeriv
          (volume : Measure (Fin l → Phase)) z ∂(volume : Measure (Fin l → Phase)) = 0 := by
      rw [Measure.setLIntegral_rnDeriv' hac (trkH3Fin_support_measurable N m l).compl,
        hsupport_zero]
    exact (setLIntegral_eq_zero_iff (trkH3Fin_support_measurable N m l).compl
      (Measure.measurable_rnDeriv _ _)).1 h0
  exact ⟨hμle, hsupport_zero⟩

/-- **Gap 1.** A density bound for `trkH3_hk` (that is, `trkH2_hk`) uniform in `s ∈ [0,t]`. -/
theorem trkH4d_uniform_D {T C0 m κ : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ)
    {M0 : ℝ} {b : ℝ} {L0 : ℝ} (hL0pos : 0 < L0)
    {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hrange : InRange L0 ν N)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase} {C₀' : ℝ}
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {n : ℕ} (hnlo : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH3_Backward ν t E u Gfun) (mfun : ℝ → ℝ)
    {l : ℕ} (hl : l ≤ n) {α : ℝ}
    (hα : α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ s ∈ Icc (0 : ℝ) t,
      trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s ≤ D • (volume : Measure (Fin l → Phase)) ∧
      trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s (trkH3Fin_support N m l)ᶜ = 0 := by
  have hNpos : 0 < N := by omega
  have hnpos : 0 < n := trkF3_n_pos_of_lower hN hnlo
  have hνpos : 0 < ν := trkF3_nu_pos_of_inRange hL0pos hN hrange
  haveI : IsProbabilityMeasure (initialMeasure fIn) :=
    trkF1_initialMeasure_isProb hD.mass
  rcases hB.u_bounded with ⟨Mu0, hMu0⟩
  rcases hB.grad_bounded with ⟨Mg0, hMg0⟩
  have hu_bd : ∀ r ∈ Icc (0 : ℝ) t, ∀ z : Phase, |u r z| ≤ max Mu0 0 := by
    intro r hr z
    exact (hMu0 r hr z).trans (le_max_left _ _)
  have hG_bd : ∀ r ∈ Icc (0 : ℝ) t, ∀ z : Phase, ‖Gfun r z‖ ≤ max Mg0 0 := by
    intro r hr z
    exact (hMg0 r hr z).trans (le_max_left _ _)
  have hMu_nn : 0 ≤ max Mu0 0 := le_max_right _ _
  have hMg_nn : 0 ≤ max Mg0 0 := le_max_right _ _
  haveI : NeZero n := ⟨by omega⟩
  have hρ : 0 < trkH3Fin_rho N := trkH3Fin_rho_pos hNpos
  haveI : IsProbabilityMeasure (trkH4d_muH n fIn) := by
    unfold trkH4d_muH
    infer_instance
  haveI : IsFiniteMeasure (trkH4d_muH n fIn) := by
    infer_instance
  haveI hWprob : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  have hRegProc := trkH3Fin_Zr_isRegProcess N n hNpos hnpos ν hνpos (trkH4d_muH n fIn) W hD.wiener
  have hμ0_le : (Measure.pi fun _ : Fin n => initialMeasure fIn)
      ≤ ENNReal.ofReal ((max C0 1) ^ n) • (volume : Measure (Config n)) :=
    trkH3Fin_pi_initial_le (N := N) (n := n) hD hm hκ
  have hfst_eq : (trkH4d_muH n fIn).map Prod.fst = Measure.pi fun _ : Fin n => initialMeasure fIn := by
    unfold trkH4d_muH
    rw [Measure.map_fst_prod]
    simp
  have hfst : (trkH4d_muH n fIn).map Prod.fst
      ≤ ENNReal.ofReal ((max C0 1) ^ n) • (volume : Measure (Config n)) := by
    rwa [hfst_eq]
  have hK : RegKernel (trkF1_scaledI N n hNpos hnpos ν hνpos) (trkH3Fin_rho N)
      (regKernel (trkF1_scaledI N n hNpos hnpos ν hνpos) (trkH3Fin_rho N)) :=
    regKernel_isRegKernel _ hρ
  obtain ⟨Dreg, hDreg_ne, hPr⟩ := VPFPChaos.Hierarchy.Pr_regSol_le (N := n)
    (ρ := trkH3Fin_rho N) (I := trkF1_scaledI N n hNpos hnpos ν hνpos)
    (Kt := regKernel (trkF1_scaledI N n hNpos hnpos ν hνpos) (trkH3Fin_rho N)) hK
    (ν := trkH4d_muH n fIn) (W := W)
    (Zr := trkH3Fin_Zr N n hNpos hnpos ν hνpos) hRegProc
    (C := ENNReal.ofReal ((max C0 1) ^ n)) ENNReal.ofReal_ne_top hfst T hT.le
  have hbox : (volume : Measure Phase) (trkH3Fin_box N m) < ⊤ := by
    dsimp [trkH3Fin_box]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top
  refine ⟨ENNReal.ofReal (Real.exp (trkH3Fin_Cwt N n T b (max Mu0 0) (max Mg0 0) (mfun t)))
      * Dreg * (volume (trkH3Fin_box N m) : ℝ≥0∞) ^ (n - l), ?_, fun s hs => ?_⟩
  · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDreg_ne) ?_
    exact ENNReal.pow_ne_top hbox.ne
  · exact trkH4d_perS hT hm hκ hφ hL0pos hN hrange hD hnlo hZ ht hB mfun hs hl hα hMu_nn hMg_nn
      hu_bd hG_bd hDreg_ne hNpos hnpos hνpos hPr

end VPFPChaos.Tracking.H4.Close
