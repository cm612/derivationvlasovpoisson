module
public import RieszChaos.ProofsB.SoftUniform.T5bMainCore
public import Mathlib.Analysis.ODE.Gronwall
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section
open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace ENNReal NNReal
namespace RieszChaos.ProofsB.SoftUniform
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
lemma sun_value_point_bound {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (N : ℕ) (hN : 1 ≤ N) {Φ : ℝ → ℝ → Phase → Phase} (hΦ : sun_KernelSoftVlasovFrameOn (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) Φ) {Cfield : ℝ} (hCfield0 : 0 ≤ Cfield) (hField : ∀ {t : ℝ}, t ∈ softTimeInterval T0 → ∀ {M0 M1 : ℝ}, 0 ≤ M0 → 0 ≤ M1 → (∀ w : Phase, japaneseBracket w ^ 12 * |fd N t w - f t w| ≤ M0) → (∀ w : Phase, japaneseBracket w ^ 12 * ‖fderiv ℝ (fd N t) w - fderiv ℝ (f t) w‖ ≤ M1) → (∀ x : Pos, ‖sun_fieldDiff σ χ fd N f t x‖ ≤ Cfield * (softCutoffScale σ N + M0)) ∧ (∀ x : Pos, ‖rkFieldDeriv 2 χ (softCutoffScale σ N) (fd N) t x - rieszFieldDeriv 2 f t x‖ ≤ Cfield * (softCutoffScale σ N + M1))) {s : ℝ} (hs : s ∈ softTimeInterval T0) (z : Phase) (A : ℝ → ℝ) (hA_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) T0, 0 ≤ A u) (hA_split : ∀ u ∈ Set.Icc (0 : ℝ) T0, ∀ w : Phase, japaneseBracket w ^ 12 * |fd N u w - f u w| ≤ A u ∧ japaneseBracket w ^ 12 * ‖fderiv ℝ (fd N u) w - fderiv ℝ (f u) w‖ ≤ A u) (hA_int : ∀ u ∈ softTimeInterval T0, IntervalIntegrable A volume (0 : ℝ) u) {Cbr : ℝ} (hbr : ∀ a ∈ softTimeInterval T0, ∀ b ∈ softTimeInterval T0, ∀ w : Phase, japaneseBracket (Φ b a w) ≤ Cbr * japaneseBracket w) : japaneseBracket z ^ 12 * |fd N s z - f s z| ≤ Cbr ^ 12 * Cfield * B.decay 1 12 * (softCutoffScale σ N * s + ∫ u in (0 : ℝ)..s, A u) := by
  let d : ℝ := softCutoffScale σ N; let γ : ℝ → Phase := fun u => Φ u s z
  let H : ℝ → ℝ := fun u => sun_forcingVal f u (sun_fieldDiff σ χ fd N f u) (γ u); have hbr0 : 0 ≤ Cbr := by
    have h1 := hbr 0 ⟨le_rfl, h.hT0.le⟩ 0 ⟨le_rfl, h.hT0.le⟩ 0
    by_contra hneg; have : japaneseBracket (Φ 0 0 0) ≤ Cbr * japaneseBracket 0 := h1
    have hp := japaneseBracket_pos (Φ 0 0 0); have hq := japaneseBracket_pos (0 : Phase)
    nlinarith
  have hCK0 : 0 ≤ Cbr ^ 12 := by positivity
  have htrans := sun_transport_difference h N hΦ hs z; have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) s) := fun u hu => (hΦ.deriv u ⟨hu.1, hu.2.trans hs.2⟩ s hs z).continuousWithinAt.mono (fun x hx => ⟨hx.1, hx.2.trans hs.2⟩)
  have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) s) := by
    have hG := sun_forcing_uncurry_continuous h N; have hcl : Continuous (fun u : ℝ => softTimeClamp T0 u) := continuous_softTimeClamp T0
    have hclpath : ContinuousOn (fun u : ℝ => (softTimeClamp T0 u, γ u)) (Set.Icc (0 : ℝ) s) := ((hcl.comp continuous_id).continuousOn).prodMk hγ_cont; have hcomp := hG.comp_continuousOn hclpath
    refine hcomp.congr ?_; intro u hu
    have huI : u ∈ softTimeInterval T0 := ⟨hu.1, hu.2.trans hs.2⟩; simp [H, γ, softTimeClamp_eq_of_mem huI]
  have hWzH_int : IntervalIntegrable (fun u : ℝ => japaneseBracket z ^ 12 * |H u|) volume (0 : ℝ) s := by
    have hcon0 : ContinuousOn (fun u : ℝ => japaneseBracket z ^ 12 * |H u|) (Set.Icc (0 : ℝ) s) := hH_cont.abs.const_mul (japaneseBracket z ^ 12); have hcon : ContinuousOn (fun u : ℝ => japaneseBracket z ^ 12 * |H u|) (Set.uIcc (0 : ℝ) s) := by { rwa [Set.uIcc_of_le hs.1] }
    exact hcon.intervalIntegrable
  have hRight_int : IntervalIntegrable (fun u : ℝ => Cbr ^ 12 * Cfield * B.decay 1 12 * (d + A u)) volume (0 : ℝ) s := by
    have hd : IntervalIntegrable (fun _ : ℝ => d) volume (0 : ℝ) s := intervalIntegrable_const; exact ((hd.add (hA_int s hs)).const_mul (Cbr ^ 12 * Cfield * B.decay 1 12))
  have hpoint_int : ∀ u ∈ Set.Icc (0 : ℝ) s, japaneseBracket z ^ 12 * |H u| ≤ Cbr ^ 12 * Cfield * B.decay 1 12 * (d + A u) := by
    intro u hu; have huI : u ∈ softTimeInterval T0 := ⟨hu.1, hu.2.trans hs.2⟩
    have hAu0 : 0 ≤ A u := hA_nonneg u huI; have hsp := hA_split u huI (γ u)
    have hforce := sun_forcing_bounds h N hN hCfield0 hField huI hAu0 hAu0 (fun w => (hA_split u huI w).1) (fun w => (hA_split u huI w).2); have hinv : Φ s u (γ u) = z := by
      have hc := hΦ.composition s hs u huI s hs z; simpa [hΦ.identity s hs z] using hc
    have hb := hbr u huI s hs (γ u); rw [hinv] at hb
    have hWin : japaneseBracket z ^ 12 ≤ Cbr ^ 12 * japaneseBracket (γ u) ^ 12 := by
      have hp := pow_le_pow_left₀ (japaneseBracket_pos z).le hb 12; simpa [mul_pow] using hp
    have hHv := hforce.1 (γ u)
    calc japaneseBracket z ^ 12 * |H u| ≤ (Cbr ^ 12 * japaneseBracket (γ u) ^ 12) * |H u| := mul_le_mul_of_nonneg_right hWin (abs_nonneg _)
      _ = Cbr ^ 12 * (japaneseBracket (γ u) ^ 12 * |H u|) := by ring
      _ ≤ Cbr ^ 12 * (Cfield * B.decay 1 12 * (d + A u)) := mul_le_mul_of_nonneg_left hHv hCK0
      _ = Cbr ^ 12 * Cfield * B.decay 1 12 * (d + A u) := by ring
  have hint_le := intervalIntegral.integral_mono_on hs.1 hWzH_int hRight_int hpoint_int; have htrans_abs : |fd N s z - f s z| = |∫ u in (0 : ℝ)..s, H u| := by
    have habs := congrArg abs htrans; simpa [H, γ, sun_forcingVal, sun_fieldDiff, abs_neg] using habs
  have hnorm_le : |∫ u in (0 : ℝ)..s, H u| ≤ ∫ u in (0 : ℝ)..s, |H u| := by { simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := H) hs.1 }
  have hmul_le : japaneseBracket z ^ 12 * |fd N s z - f s z| ≤ ∫ u in (0 : ℝ)..s, japaneseBracket z ^ 12 * |H u| := by
    rw [htrans_abs]; have h := mul_le_mul_of_nonneg_left hnorm_le (by positivity : 0 ≤ japaneseBracket z ^ 12)
    calc japaneseBracket z ^ 12 * |∫ u in (0 : ℝ)..s, H u| ≤ japaneseBracket z ^ 12 * ∫ u in (0 : ℝ)..s, |H u| := h
      _ = ∫ u in (0 : ℝ)..s, japaneseBracket z ^ 12 * |H u| := by { rw [intervalIntegral.integral_const_mul] }
  have hcalc : (∫ u in (0 : ℝ)..s, Cbr ^ 12 * Cfield * B.decay 1 12 * (d + A u)) = Cbr ^ 12 * Cfield * B.decay 1 12 * (d * s + ∫ u in (0 : ℝ)..s, A u) := by
    rw [intervalIntegral.integral_const_mul]; congr 1
    have hcd : IntervalIntegrable (fun _ : ℝ => d) volume (0 : ℝ) s := intervalIntegrable_const; rw [intervalIntegral.integral_add hcd (hA_int s hs), intervalIntegral.integral_const]
    simp [smul_eq_mul]; ring
  exact hmul_le.trans (hint_le.trans_eq hcalc)
set_option maxHeartbeats 790000 in
lemma sun_deriv_point_bound {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (N : ℕ) (hN : 1 ≤ N) {Φ : ℝ → ℝ → Phase → Phase} (hΦ : sun_KernelSoftVlasovFrameOn (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) Φ) {Cfield : ℝ} (hCfield0 : 0 ≤ Cfield) (hField : ∀ {t : ℝ}, t ∈ softTimeInterval T0 → ∀ {M0 M1 : ℝ}, 0 ≤ M0 → 0 ≤ M1 → (∀ w : Phase, japaneseBracket w ^ 12 * |fd N t w - f t w| ≤ M0) → (∀ w : Phase, japaneseBracket w ^ 12 * ‖fderiv ℝ (fd N t) w - fderiv ℝ (f t) w‖ ≤ M1) → (∀ x : Pos, ‖sun_fieldDiff σ χ fd N f t x‖ ≤ Cfield * (softCutoffScale σ N + M0)) ∧ (∀ x : Pos, ‖rkFieldDeriv 2 χ (softCutoffScale σ N) (fd N) t x - rieszFieldDeriv 2 f t x‖ ≤ Cfield * (softCutoffScale σ N + M1))) {s : ℝ} (hs : s ∈ softTimeInterval T0) (hs0 : 0 < s) (z : Phase) (A : ℝ → ℝ) (hA_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) T0, 0 ≤ A u) (hA_split : ∀ u ∈ Set.Icc (0 : ℝ) T0, ∀ w : Phase, japaneseBracket w ^ 12 * |fd N u w - f u w| ≤ A u ∧ japaneseBracket w ^ 12 * ‖fderiv ℝ (fd N u) w - fderiv ℝ (f u) w‖ ≤ A u) (hA_int : ∀ u ∈ softTimeInterval T0, IntervalIntegrable A volume (0 : ℝ) u) {Cbr : ℝ} (hCbr0 : 0 ≤ Cbr) (hbr : ∀ a ∈ softTimeInterval T0, ∀ b ∈ softTimeInterval T0, ∀ w : Phase, japaneseBracket (Φ b a w) ≤ Cbr * japaneseBracket w) {M0c M1c : ℝ} (hM0c0 : 0 ≤ M0c) (hM1c0 : 0 ≤ M1c) (hcrude0 : ∀ t ∈ softTimeInterval T0, ∀ w : Phase, japaneseBracket w ^ 12 * |fd N t w - f t w| ≤ M0c) (hcrude1 : ∀ t ∈ softTimeInterval T0, ∀ w : Phase, japaneseBracket w ^ 12 * ‖fderiv ℝ (fd N t) w - fderiv ℝ (f t) w‖ ≤ M1c) : japaneseBracket z ^ 12 * ‖fderiv ℝ (fd N s) z - fderiv ℝ (f s) z‖ ≤ Cbr ^ 12 * (Real.exp (max 1 (2 * B.field_lipschitz) * T0)) ^ 2 * (Cfield * (B.decay 1 12 + B.decay 2 12)) * (softCutoffScale σ N * s + 2 * ∫ u in (0 : ℝ)..s, A u) := by
  let d : ℝ := softCutoffScale σ N; let Mflow : ℝ := Real.exp (max 1 (2 * B.field_lipschitz) * T0)
  have hMflow0 : 0 ≤ Mflow := Real.exp_nonneg _; let Cder : ℝ := Cfield * (B.decay 1 12 + B.decay 2 12)
  have hCder0 : 0 ≤ Cder := by
    dsimp [Cder]; exact mul_nonneg hCfield0 (add_nonneg (B.decay_nonneg 1 12) (B.decay_nonneg 2 12))
  have hT0 : 0 < T0 := h.hT0; have hZero : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hγ_cont : ∀ w : Phase, ContinuousOn (fun u : ℝ => Φ u s w) (Set.Icc (0 : ℝ) s) := by
    intro w u hu; exact (hΦ.deriv u ⟨hu.1, hu.2.trans hs.2⟩ s hs w).continuousWithinAt.mono (fun x hx => ⟨hx.1, hx.2.trans hs.2⟩)
  let F : Phase → ℝ → ℝ := fun w u => sun_forcingVal f u (sun_fieldDiff σ χ fd N f u) (Φ u s w); let F' : Phase → ℝ → Phase →L[ℝ] ℝ := fun w u => (fderiv ℝ (sun_forcingVal f u (sun_fieldDiff σ χ fd N f u)) (Φ u s w)).comp (fderiv ℝ (fun y : Phase => Φ u s y) w)
  have hF_cont_w : ∀ w : Phase, ContinuousOn (fun u : ℝ => F w u) (Set.Icc (0 : ℝ) s) := by
    intro w; have hG := sun_forcing_uncurry_continuous h N
    have hcl : Continuous (fun u : ℝ => softTimeClamp T0 u) := continuous_softTimeClamp T0; have hclpath : ContinuousOn (fun u : ℝ => (softTimeClamp T0 u, Φ u s w)) (Set.Icc (0 : ℝ) s) := ((hcl.comp continuous_id).continuousOn).prodMk (hγ_cont w)
    have hcomp := hG.comp_continuousOn hclpath; refine hcomp.congr ?_
    intro u hu; have huI : u ∈ softTimeInterval T0 := ⟨hu.1, hu.2.trans hs.2⟩
    simp [F, softTimeClamp_eq_of_mem huI]
  have hF_int : IntervalIntegrable (F z) volume (0 : ℝ) s := by
    have hcon : ContinuousOn (fun u : ℝ => F z u) (Set.uIcc (0 : ℝ) s) := by { simpa [Set.uIcc_of_le hs.1] using hF_cont_w z }
    exact hcon.intervalIntegrable
  let cl : ℝ → ℝ := fun u => softTimeClamp T0 u; have hcl : Continuous cl := continuous_softTimeClamp T0
  let γc : ℝ → Phase := fun u => Φ (cl u) 0 (Φ 0 s z); have hγc : Continuous γc := by
    have hlin : Continuous fun u : ℝ => (cl u, Φ 0 s z) := (hcl.comp continuous_id).prodMk continuous_const; have hc : ContinuousOn ((fun p : ℝ × Phase => Φ p.1 0 p.2) ∘ fun u : ℝ => (cl u, Φ 0 s z)) Set.univ := by
      have hfwd : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2) (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := hΦ.contDiffOn.continuousOn; refine ContinuousOn.comp hfwd hlin.continuousOn ?_
      intro u _; exact ⟨softTimeClamp_mem hT0 u, Set.mem_univ _⟩
    simpa [Function.comp_def, γc] using continuousOn_univ.mp hc
  have hForcMeas := sun_forcing_fderiv_measurable h N; have hAmeas : AEStronglyMeasurable (fun u : ℝ => fderiv ℝ (sun_forcingVal f u (sun_fieldDiff σ χ fd N f u)) (Φ u s z)) (volume.restrict (Set.uIoc (0 : ℝ) s)) := by
    have hbase : AEStronglyMeasurable (fun u : ℝ => fderiv ℝ (sun_forcingVal f (cl u) (sun_fieldDiff σ χ fd N f (cl u))) (γc u)) (volume.restrict (Set.uIoc (0 : ℝ) s)) := ((hForcMeas.comp (continuous_id.prodMk hγc).measurable).aestronglyMeasurable).restrict; refine hbase.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu; have huI : u ∈ softTimeInterval T0 := by
      rw [Set.uIoc_of_le hs.1] at hu; exact ⟨le_of_lt hu.1, hu.2.trans hs.2⟩
    have hclu : cl u = u := softTimeClamp_eq_of_mem huI; have hflow : γc u = Φ u s z := by
      dsimp [γc]; rw [hclu]
      exact hΦ.composition u huI 0 hZero s hs z
    simp [cl, hclu, hflow]
  have hFlowMeas := sun_flow_fderiv_measurable hΦ hT0 hs; have hBmeas : AEStronglyMeasurable (fun u : ℝ => fderiv ℝ (fun y : Phase => Φ u s y) z) (volume.restrict (Set.uIoc (0 : ℝ) s)) := by
    have hbase : AEStronglyMeasurable (fun u : ℝ => fderiv ℝ (fun y : Phase => Φ (cl u) 0 (Φ 0 s y)) z) (volume.restrict (Set.uIoc (0 : ℝ) s)) := ((hFlowMeas.comp (continuous_id.prodMk continuous_const).measurable).aestronglyMeasurable).restrict; refine hbase.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu; have huI : u ∈ softTimeInterval T0 := by
      rw [Set.uIoc_of_le hs.1] at hu; exact ⟨le_of_lt hu.1, hu.2.trans hs.2⟩
    have hclu : cl u = u := softTimeClamp_eq_of_mem huI; have hfun : (fun y : Phase => Φ (cl u) 0 (Φ 0 s y)) = fun y : Phase => Φ u s y := by
      funext y; rw [hclu]
      exact hΦ.composition u huI 0 hZero s hs y
    rw [hfun]
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Set.uIoc (0 : ℝ) s)) := by
    have hpair := hAmeas.aemeasurable.prodMk hBmeas.aemeasurable; have hcomp_cont : Continuous fun p : (Phase →L[ℝ] ℝ) × (Phase →L[ℝ] Phase) => p.1.comp p.2 := by
      have h1 : Continuous fun p : (Phase →L[ℝ] ℝ) × (Phase →L[ℝ] Phase) => (ContinuousLinearMap.compL ℝ Phase Phase ℝ) p.1 := (ContinuousLinearMap.compL ℝ Phase Phase ℝ).continuous.comp continuous_fst; exact h1.clm_apply continuous_snd
    have hcomp := hcomp_cont.comp_aestronglyMeasurable hpair.aestronglyMeasurable; simpa [F'] using hcomp
  have hcrudeForce : ∀ u ∈ softTimeInterval T0, ∀ y : Phase, japaneseBracket y ^ 12 * ‖fderiv ℝ (sun_forcingVal f u (sun_fieldDiff σ χ fd N f u)) y‖ ≤ Cder * (d + M0c + M1c) := by
    intro u hu y; have hforce := sun_forcing_bounds h N hN hCfield0 hField hu hM0c0 hM1c0 (hcrude0 u hu) (hcrude1 u hu)
    exact hforce.2.2 y
  let Bconst : ℝ := Cder * (d + M0c + M1c) * Mflow ^ 2; have hBconst0 : 0 ≤ Bconst := by
    dsimp [Bconst]; exact mul_nonneg (mul_nonneg hCder0 (add_nonneg (add_nonneg (softCutoffScale_nonneg σ N) hM0c0) hM1c0)) (sq_nonneg Mflow)
  have hF'_bound : ∀ u ∈ softTimeInterval T0, ∀ w : Phase, ‖F' w u‖ ≤ Bconst := by
    intro u hu w; have hgradW := hcrudeForce u hu (Φ u s w)
    have hW1 : 1 ≤ japaneseBracket (Φ u s w) ^ 12 := one_le_pow₀ (one_le_japaneseBracket (Φ u s w)); have hgrad : ‖fderiv ℝ (sun_forcingVal f u (sun_fieldDiff σ χ fd N f u)) (Φ u s w)‖ ≤ Cder * (d + M0c + M1c) := by
      have hle : ‖fderiv ℝ (sun_forcingVal f u (sun_fieldDiff σ χ fd N f u)) (Φ u s w)‖ ≤ japaneseBracket (Φ u s w) ^ 12 * ‖fderiv ℝ (sun_forcingVal f u (sun_fieldDiff σ χ fd N f u)) (Φ u s w)‖ := by
        calc _ = 1 * _ := (one_mul _).symm
          _ ≤ japaneseBracket (Φ u s w) ^ 12 * _ := mul_le_mul_of_nonneg_right hW1 (norm_nonneg _)
      exact hle.trans hgradW
    have hflow := (sun_frame_mixed_fderiv h N hΦ hu hs w).2; have hflow' : ‖fderiv ℝ (fun y : Phase => Φ u s y) w‖ ≤ Mflow ^ 2 := by { simpa [Mflow] using hflow }
    calc ‖F' w u‖ = ‖(fderiv ℝ (sun_forcingVal f u (sun_fieldDiff σ χ fd N f u)) (Φ u s w)).comp (fderiv ℝ (fun y : Phase => Φ u s y) w)‖ := rfl
      _ ≤ ‖fderiv ℝ (sun_forcingVal f u (sun_fieldDiff σ χ fd N f u)) (Φ u s w)‖ * ‖fderiv ℝ (fun y : Phase => Φ u s y) w‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (Cder * (d + M0c + M1c)) * Mflow ^ 2 := mul_le_mul hgrad hflow' (norm_nonneg _) (mul_nonneg hCder0 (add_nonneg (add_nonneg (softCutoffScale_nonneg σ N) hM0c0) hM1c0))
      _ = Bconst := rfl
  have hdiff_u : ∀ u ∈ softTimeInterval T0, ∀ w : Phase, HasFDerivAt (fun w' : Phase => F w' u) (F' w u) w := by
    intro u hu w; have hforce := sun_forcing_bounds h N hN hCfield0 hField hu hM0c0 hM1c0 (hcrude0 u hu) (hcrude1 u hu)
    have h1 : HasFDerivAt (sun_forcingVal f u (sun_fieldDiff σ χ fd N f u)) (fderiv ℝ (sun_forcingVal f u (sun_fieldDiff σ χ fd N f u)) (Φ u s w)) (Φ u s w) := (hforce.2.1 (Φ u s w)).hasFDerivAt; have h2 : HasFDerivAt (fun y : Phase => Φ u s y) (fderiv ℝ (fun y : Phase => Φ u s y) w) w := (sun_frame_mixed_fderiv h N hΦ hu hs w).1
    have hc := h1.comp w h2; simpa [F, F', Function.comp_def] using hc
  have hbound_ae : ∀ᵐ u : ℝ ∂(volume : Measure ℝ), u ∈ Set.uIoc (0 : ℝ) s → ∀ w ∈ (Set.univ : Set Phase), ‖F' w u‖ ≤ Bconst := by
    refine Filter.Eventually.of_forall fun u hu w _ => ?_; rw [Set.uIoc_of_le hs.1] at hu
    have huI : u ∈ softTimeInterval T0 := ⟨le_of_lt hu.1, hu.2.trans hs.2⟩; exact hF'_bound u huI w
  have hdiff_ae : ∀ᵐ u : ℝ ∂(volume : Measure ℝ), u ∈ Set.uIoc (0 : ℝ) s → ∀ w ∈ (Set.univ : Set Phase), HasFDerivAt (fun w' : Phase => F w' u) (F' w u) w := by
    refine Filter.Eventually.of_forall fun u hu w _ => ?_; rw [Set.uIoc_of_le hs.1] at hu
    have huI : u ∈ softTimeInterval T0 := ⟨le_of_lt hu.1, hu.2.trans hs.2⟩; exact hdiff_u u huI w
  have hF_meas_near : ∀ᶠ w : Phase in 𝓝 z, AEStronglyMeasurable (F w) (volume.restrict (Set.uIoc (0 : ℝ) s)) := by
    refine Filter.Eventually.of_forall fun w => ?_; have hcon : ContinuousOn (F w) (Set.uIcc (0 : ℝ) s) := by { simpa [Set.uIcc_of_le hs.1] using hF_cont_w w }
    exact (hcon.aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc
  have hIntDeriv := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (volume : Measure ℝ)) (E := ℝ) (H := Phase) (F := F) (F' := F') (bound := fun _ : ℝ => Bconst) (x₀ := z) (s := (Set.univ : Set Phase)) Filter.univ_mem hF_meas_near hF_int hF'_meas hbound_ae intervalIntegrable_const hdiff_ae; have hNeg : HasFDerivAt (fun w : Phase => fd N s w - f s w) (-(∫ u in (0 : ℝ)..s, F' z u)) z := by
    have hnd := hIntDeriv.neg; have hfun : (fun w : Phase => -(∫ u in (0 : ℝ)..s, F w u)) = fun w : Phase => fd N s w - f s w := by
      funext w; have htr := sun_transport_difference h N hΦ hs w
      trans -(∫ u in (0 : ℝ)..s, fderiv ℝ (f u) (Φ u s w) (0, kernelRieszField (regularisedKernel 2 χ (softCutoffScale σ N)) (fd N) u (position (Φ u s w)) - kernelRieszField (rieszKernel 2) f u (position (Φ u s w))))
      · rfl
      · exact htr.symm
    exact hnd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => (congrFun hfun w).symm)
  have hreg_fd : SoftRegularity T0 (fd N) := sun_softRegularity_fd h N; have hreg_f : SoftRegularity T0 f := h.limiting.regularity
  have hsub_deriv : fderiv ℝ (fun w : Phase => fd N s w - f s w) z = fderiv ℝ (fd N s) z - fderiv ℝ (f s) z := by
    have hfd : DifferentiableAt ℝ (fun w : Phase => fd N s w) z := (hreg_fd.slice_contDiff s hs).differentiable (by simp) z
    have hf : DifferentiableAt ℝ (fun w : Phase => f s w) z := (hreg_f.slice_contDiff s hs).differentiable (by simp) z
    have h := hfd.hasFDerivAt.sub hf.hasFDerivAt; have hfun : ((fun w : Phase => fd N s w) - fun w : Phase => f s w) = fun w : Phase => fd N s w - f s w := by funext w; rfl
    rw [hfun] at h; exact h.fderiv
  have hfder_eq : fderiv ℝ (fd N s) z - fderiv ℝ (f s) z = -(∫ u in (0 : ℝ)..s, F' z u) := by
    rw [← hsub_deriv]; exact hNeg.fderiv
  have hF'_point : ∀ u ∈ Set.Icc (0 : ℝ) s, japaneseBracket z ^ 12 * ‖F' z u‖ ≤ Cbr ^ 12 * Mflow ^ 2 * Cder * (d + 2 * A u) := by
    intro u hu; have huI : u ∈ softTimeInterval T0 := ⟨hu.1, hu.2.trans hs.2⟩
    have hAu0 : 0 ≤ A u := hA_nonneg u huI; have hinv : Φ s u (Φ u s z) = z := by
      have hc := hΦ.composition s hs u huI s hs z; simpa [hΦ.identity s hs z] using hc
    have hb := hbr u huI s hs (Φ u s z); rw [hinv] at hb
    have hWin : japaneseBracket z ^ 12 ≤ Cbr ^ 12 * japaneseBracket (Φ u s z) ^ 12 := by
      have hp := pow_le_pow_left₀ (japaneseBracket_pos z).le hb 12; simpa [mul_pow] using hp
    have hforce := sun_forcing_bounds h N hN hCfield0 hField huI hAu0 hAu0 (fun y => (hA_split u huI y).1) (fun y => (hA_split u huI y).2); have hgradW := hforce.2.2 (Φ u s z)
    have hgradW' : japaneseBracket (Φ u s z) ^ 12 * ‖fderiv ℝ (sun_forcingVal f u (sun_fieldDiff σ χ fd N f u)) (Φ u s z)‖ ≤ Cder * (d + 2 * A u) := by
      have hEq : Cfield * (B.decay 1 12 + B.decay 2 12) * (softCutoffScale σ N + A u + A u) = Cder * (d + 2 * A u) := by { dsimp [Cder, d]; ring }
      simpa [hEq] using hgradW
    have hflow := (sun_frame_mixed_fderiv h N hΦ huI hs z).2; have hflow' : ‖fderiv ℝ (fun y : Phase => Φ u s y) z‖ ≤ Mflow ^ 2 := by { simpa [Mflow] using hflow }
    have hcomp_le : ‖F' z u‖ ≤ ‖fderiv ℝ (sun_forcingVal f u (sun_fieldDiff σ χ fd N f u)) (Φ u s z)‖ * ‖fderiv ℝ (fun y : Phase => Φ u s y) z‖ := by
      dsimp [F']; exact ContinuousLinearMap.opNorm_comp_le _ _
    have hWz0 : 0 ≤ japaneseBracket z ^ 12 := by positivity
    have hstep1 : japaneseBracket z ^ 12 * ‖fderiv ℝ (sun_forcingVal f u (sun_fieldDiff σ χ fd N f u)) (Φ u s z)‖ ≤ Cbr ^ 12 * (Cder * (d + 2 * A u)) := by
      calc _ ≤ (Cbr ^ 12 * japaneseBracket (Φ u s z) ^ 12) * ‖fderiv ℝ (sun_forcingVal f u (sun_fieldDiff σ χ fd N f u)) (Φ u s z)‖ := mul_le_mul_of_nonneg_right hWin (norm_nonneg _)
        _ = Cbr ^ 12 * (japaneseBracket (Φ u s z) ^ 12 * ‖fderiv ℝ (sun_forcingVal f u (sun_fieldDiff σ χ fd N f u)) (Φ u s z)‖) := by ring
        _ ≤ Cbr ^ 12 * (Cder * (d + 2 * A u)) := mul_le_mul_of_nonneg_left hgradW' (by positivity)
    calc japaneseBracket z ^ 12 * ‖F' z u‖ ≤ japaneseBracket z ^ 12 * (‖fderiv ℝ (sun_forcingVal f u (sun_fieldDiff σ χ fd N f u)) (Φ u s z)‖ * ‖fderiv ℝ (fun y : Phase => Φ u s y) z‖) := mul_le_mul_of_nonneg_left hcomp_le hWz0
      _ = (japaneseBracket z ^ 12 * ‖fderiv ℝ (sun_forcingVal f u (sun_fieldDiff σ χ fd N f u)) (Φ u s z)‖) * ‖fderiv ℝ (fun y : Phase => Φ u s y) z‖ := by ring
      _ ≤ (Cbr ^ 12 * (Cder * (d + 2 * A u))) * Mflow ^ 2 := by
          refine mul_le_mul hstep1 hflow' (norm_nonneg _) ?_; have hd0' : 0 ≤ d := by dsimp [d]; exact softCutoffScale_nonneg σ N
          exact mul_nonneg (pow_nonneg hCbr0 12) (mul_nonneg hCder0 (add_nonneg hd0' (mul_nonneg zero_le_two hAu0)))
      _ = Cbr ^ 12 * Mflow ^ 2 * Cder * (d + 2 * A u) := by ring
  have hVolFin : (volume : Measure ℝ) (Set.uIoc (0 : ℝ) s) < ⊤ := by
    calc (volume : Measure ℝ) (Set.uIoc (0 : ℝ) s) ≤ (volume : Measure ℝ) (Set.Icc (0 : ℝ) s) := measure_mono (Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le hs.1]))
      _ = ENNReal.ofReal (s - 0) := Real.volume_Icc
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hIntOn : IntegrableOn (fun u : ℝ => japaneseBracket z ^ 12 * ‖F' z u‖) (Set.uIoc (0 : ℝ) s) volume := by
    refine IntegrableOn.of_bound hVolFin ?_ (japaneseBracket z ^ 12 * Bconst) ?_
    · exact (hF'_meas.norm.const_mul _)
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [Set.uIoc_of_le hs.1] at hu; have huI : u ∈ softTimeInterval T0 := ⟨le_of_lt hu.1, hu.2.trans hs.2⟩
      have hle := hF'_bound u huI z; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hInt : IntervalIntegrable (fun u : ℝ => japaneseBracket z ^ 12 * ‖F' z u‖) volume (0 : ℝ) s := intervalIntegrable_iff.mpr hIntOn; have hmono_int : ∀ u ∈ Set.Icc (0 : ℝ) s, japaneseBracket z ^ 12 * ‖F' z u‖ ≤ Cbr ^ 12 * Mflow ^ 2 * Cder * (d + 2 * A u) := hF'_point
  have hRightInt : IntervalIntegrable (fun u : ℝ => Cbr ^ 12 * Mflow ^ 2 * Cder * (d + 2 * A u)) volume (0 : ℝ) s := by
    have hd : IntervalIntegrable (fun _ : ℝ => d) volume (0 : ℝ) s := intervalIntegrable_const; have h2A : IntervalIntegrable (fun u : ℝ => 2 * A u) volume (0 : ℝ) s := (hA_int s hs).const_mul 2
    exact ((hd.add h2A).const_mul (Cbr ^ 12 * Mflow ^ 2 * Cder))
  have hint_le := intervalIntegral.integral_mono_on hs.1 hInt hRightInt hmono_int; have hfder_weight : japaneseBracket z ^ 12 * ‖fderiv ℝ (fd N s) z - fderiv ℝ (f s) z‖ = japaneseBracket z ^ 12 * ‖∫ u in (0 : ℝ)..s, F' z u‖ := by { rw [hfder_eq, norm_neg] }
  have hnorm_le : ‖∫ u in (0 : ℝ)..s, F' z u‖ ≤ ∫ u in (0 : ℝ)..s, ‖F' z u‖ := intervalIntegral.norm_integral_le_integral_norm hs.1; have hmul_le : japaneseBracket z ^ 12 * ‖∫ u in (0 : ℝ)..s, F' z u‖ ≤ ∫ u in (0 : ℝ)..s, japaneseBracket z ^ 12 * ‖F' z u‖ := by
    have h := mul_le_mul_of_nonneg_left hnorm_le (by positivity : 0 ≤ japaneseBracket z ^ 12)
    calc japaneseBracket z ^ 12 * ‖∫ u in (0 : ℝ)..s, F' z u‖ ≤ japaneseBracket z ^ 12 * ∫ u in (0 : ℝ)..s, ‖F' z u‖ := h
      _ = ∫ u in (0 : ℝ)..s, japaneseBracket z ^ 12 * ‖F' z u‖ := by { rw [intervalIntegral.integral_const_mul] }
  have hcalc : (∫ u in (0 : ℝ)..s, Cbr ^ 12 * Mflow ^ 2 * Cder * (d + 2 * A u)) = Cbr ^ 12 * Mflow ^ 2 * Cder * (d * s + 2 * ∫ u in (0 : ℝ)..s, A u) := by
    rw [intervalIntegral.integral_const_mul]; congr 1
    have hd : IntervalIntegrable (fun _ : ℝ => d) volume (0 : ℝ) s := intervalIntegrable_const; have h2A : IntervalIntegrable (fun u : ℝ => 2 * A u) volume (0 : ℝ) s := (hA_int s hs).const_mul 2
    rw [intervalIntegral.integral_add hd h2A, intervalIntegral.integral_const, intervalIntegral.integral_const_mul]; simp [smul_eq_mul]
    ring
  rw [hfder_weight]; exact hmul_le.trans (hint_le.trans_eq hcalc)
lemma sun_lincomb_eq (a b x y : ℝ) : a * (x + y) + b * (x + 2 * y) = (a + b) * x + (a + 2 * b) * y := by ring
set_option maxHeartbeats 799000 in
lemma sun_T5b_final_estimate {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (N : ℕ) (hN : 1 ≤ N) {Φ : ℝ → ℝ → Phase → Phase} (hΦ : sun_KernelSoftVlasovFrameOn (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) Φ) {Cfield : ℝ} (hCfield0 : 0 ≤ Cfield) (hfieldPred : ∀ {t : ℝ}, t ∈ softTimeInterval T0 → ∀ {M0 M1 : ℝ}, 0 ≤ M0 → 0 ≤ M1 → (∀ z : Phase, japaneseBracket z ^ 12 * |fd N t z - f t z| ≤ M0) → (∀ z : Phase, japaneseBracket z ^ 12 * ‖fderiv ℝ (fd N t) z - fderiv ℝ (f t) z‖ ≤ M1) → (∀ x : Pos, ‖sun_fieldDiff σ χ fd N f t x‖ ≤ Cfield * (softCutoffScale σ N + M0)) ∧ (∀ x : Pos, ‖rkFieldDeriv 2 χ (softCutoffScale σ N) (fd N) t x - rieszFieldDeriv 2 f t x‖ ≤ Cfield * (softCutoffScale σ N + M1))) (CvalInt CderInt Cd CA Ccoef Ggron Cbr : ℝ) (hCd0 : 0 ≤ Cd) (hCA0 : 0 ≤ CA) (hCcoef0 : 0 ≤ Ccoef) (hCbr0 : 0 ≤ Cbr) (hCd_le : Cd ≤ Ccoef) (hCA_le : CA ≤ Ccoef) (hCvalInt_eq : CvalInt = Cbr ^ 12 * Cfield * B.decay 1 12) (hCderInt_eq : CderInt = Cbr ^ 12 * (Real.exp (max 1 (2 * B.field_lipschitz) * T0)) ^ 2 * (Cfield * (B.decay 1 12 + B.decay 2 12))) (hCd_def : Cd = CvalInt + CderInt) (hCA_def : CA = CvalInt + 2 * CderInt) (A : ℝ → ℝ) (hA_def : A = sun_cumWeight fd N f) (hA_zero : A 0 = 0) (hA_mono : MonotoneOn A (Set.Icc (0 : ℝ) T0)) (hA_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) T0, 0 ≤ A t) (hA_le : ∀ t ∈ Set.Icc (0 : ℝ) T0, ∀ w : Phase, sun_profileWeight fd N f t w ≤ A t) (hA_split : ∀ t ∈ Set.Icc (0 : ℝ) T0, ∀ w : Phase, japaneseBracket w ^ 12 * |fd N t w - f t w| ≤ A t ∧ japaneseBracket w ^ 12 * ‖fderiv ℝ (fd N t) w - fderiv ℝ (f t) w‖ ≤ A t) (hA_int : ∀ s ∈ softTimeInterval T0, IntervalIntegrable A volume (0 : ℝ) s) (hbr : ∀ a ∈ softTimeInterval T0, ∀ b ∈ softTimeInterval T0, ∀ w : Phase, japaneseBracket (Φ b a w) ≤ Cbr * japaneseBracket w) {M0c M1c : ℝ} (hM0c0 : 0 ≤ M0c) (hM1c0 : 0 ≤ M1c) (hcrude0 : ∀ t ∈ softTimeInterval T0, ∀ w : Phase, japaneseBracket w ^ 12 * |fd N t w - f t w| ≤ M0c) (hcrude1 : ∀ t ∈ softTimeInterval T0, ∀ w : Phase, japaneseBracket w ^ 12 * ‖fderiv ℝ (fd N t) w - fderiv ℝ (f t) w‖ ≤ M1c) (hd0 : 0 ≤ softCutoffScale σ N) (hGgron : ∀ {A' : ℝ → ℝ}, MonotoneOn A' (Set.Icc (0 : ℝ) T0) → (∀ t ∈ Set.Icc (0 : ℝ) T0, 0 ≤ A' t) → A' 0 = 0 → ∀ {d' : ℝ}, 0 ≤ d' → (∀ t ∈ Set.Icc (0 : ℝ) T0, A' t ≤ Ccoef * d' * t + Ccoef * ∫ s in (0 : ℝ)..t, A' s) → A' T0 ≤ Ggron * d') (t : ℝ) (ht : t ∈ softTimeInterval T0) (z : Phase) : sun_profileWeight fd N f t z ≤ Ggron * softCutoffScale σ N := by
  let d : ℝ := softCutoffScale σ N; have hT0 : 0 < T0 := h.hT0
  have hpoint_value : ∀ s ∈ softTimeInterval T0, ∀ z : Phase, japaneseBracket z ^ 12 * |fd N s z - f s z| ≤ CvalInt * (d * s + ∫ u in (0 : ℝ)..s, A u) := by
    intro s hs z; have hval := sun_value_point_bound h N hN hΦ hCfield0 hfieldPred hs z A hA_nonneg hA_split hA_int hbr
    simpa [hCvalInt_eq, d] using hval
  have hpoint_deriv : ∀ s ∈ softTimeInterval T0, 0 < s → ∀ z : Phase, japaneseBracket z ^ 12 * ‖fderiv ℝ (fd N s) z - fderiv ℝ (f s) z‖ ≤ CderInt * (d * s + 2 * ∫ u in (0 : ℝ)..s, A u) := by
    intro s hs hs0 z; have hder := sun_deriv_point_bound h N hN hΦ hCfield0 hfieldPred hs hs0 z A hA_nonneg hA_split hA_int hCbr0 hbr hM0c0 hM1c0 hcrude0 hcrude1
    simpa [hCderInt_eq, d] using hder
  have hprofile_time : ∀ s ∈ softTimeInterval T0, ∀ z : Phase, sun_profileWeight fd N f s z ≤ Cd * (d * s) + CA * ∫ u in (0 : ℝ)..s, A u := by
    intro s hs z; have hwdef : sun_profileWeight fd N f s z = japaneseBracket z ^ 12 * |fd N s z - f s z| + japaneseBracket z ^ 12 * ‖fderiv ℝ (fd N s) z - fderiv ℝ (f s) z‖ := by { dsimp [sun_profileWeight]; rw [mul_add] }
    have hdv : japaneseBracket z ^ 12 * ‖fderiv ℝ (fd N s) z - fderiv ℝ (f s) z‖ ≤ CderInt * (d * s + 2 * ∫ u in (0 : ℝ)..s, A u) := by
      rcases eq_or_lt_of_le hs.1 with h0 | hpos
      · subst s
        have hder0 : fderiv ℝ (fd N 0) z = fderiv ℝ (f 0) z := by { rw [h.same_initial N] }
        simp [hder0]
      · exact hpoint_deriv s hs hpos z
    have hsum := add_le_add (hpoint_value s hs z) hdv; have hEq : CvalInt * (d * s + ∫ u in (0 : ℝ)..s, A u) + CderInt * (d * s + 2 * ∫ u in (0 : ℝ)..s, A u) = Cd * (d * s) + CA * ∫ u in (0 : ℝ)..s, A u := by
      rw [hCd_def, hCA_def]; exact sun_lincomb_eq CvalInt CderInt (d * s) (∫ u in (0 : ℝ)..s, A u)
    rw [hwdef]; exact hsum.trans_eq hEq
  have hA_sub_int : ∀ a ∈ Set.Icc (0 : ℝ) T0, ∀ b ∈ Set.Icc (0 : ℝ) T0, a ≤ b → IntervalIntegrable A volume a b := by
    intro a ha b hb hab; refine (hA_mono.mono ?_).intervalIntegrable
    intro x hx; rw [Set.uIcc_of_le hab] at hx
    exact ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
  have hA_bound : ∀ t ∈ Set.Icc (0 : ℝ) T0, A t ≤ Ccoef * d * t + Ccoef * ∫ u in (0 : ℝ)..t, A u := by
    intro t ht; have hsup : A t ≤ Cd * (d * t) + CA * ∫ u in (0 : ℝ)..t, A u := by
      have hAtdef : A t = sun_cumWeight fd N f t := by rw [hA_def]
      rw [hAtdef]; dsimp [sun_cumWeight]
      refine csSup_le ?_ ?_
      · exact ⟨sun_profileWeight fd N f 0 0, 0, ⟨le_rfl, ht.1⟩, 0, rfl⟩
      · rintro r ⟨s, hsI, w, rfl⟩
        have hsI0 : s ∈ softTimeInterval T0 := ⟨hsI.1, hsI.2.trans ht.2⟩; have hsIcc : s ∈ Set.Icc (0 : ℝ) T0 := hsI0
        have hpt := hprofile_time s hsI0 w; have hIntMono : (∫ u in (0 : ℝ)..s, A u) ≤ ∫ u in (0 : ℝ)..t, A u := by
          have h1 := hA_sub_int 0 ⟨le_rfl, hT0.le⟩ s hsIcc hsI.1; have h2 := hA_sub_int s hsIcc t ht hsI.2
          have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2; have hnonneg : 0 ≤ ∫ u in s..t, A u := intervalIntegral.integral_nonneg hsI.2 (fun u hu => hA_nonneg u ⟨le_trans hsI.1 hu.1, hu.2.trans ht.2⟩)
          rw [← hsplit]; linarith
        have hds : d * s ≤ d * t := mul_le_mul_of_nonneg_left hsI.2 hd0; have h1 : Cd * (d * s) ≤ Cd * (d * t) := mul_le_mul_of_nonneg_left hds hCd0
        have h2 : CA * (∫ u in (0 : ℝ)..s, A u) ≤ CA * ∫ u in (0 : ℝ)..t, A u := mul_le_mul_of_nonneg_left hIntMono hCA0; exact hpt.trans (add_le_add h1 h2)
    have hInt_nonneg : 0 ≤ ∫ u in (0 : ℝ)..t, A u := intervalIntegral.integral_nonneg ht.1 (fun u hu => hA_nonneg u ⟨hu.1, hu.2.trans ht.2⟩); have hdt_nonneg : 0 ≤ d * t := mul_nonneg hd0 ht.1
    have hcd : Cd ≤ Ccoef := hCd_le; have hca : CA ≤ Ccoef := hCA_le
    have h1 : Cd * (d * t) ≤ Ccoef * (d * t) := mul_le_mul_of_nonneg_right hcd hdt_nonneg; have h2 : CA * (∫ u in (0 : ℝ)..t, A u) ≤ Ccoef * ∫ u in (0 : ℝ)..t, A u := mul_le_mul_of_nonneg_right hca hInt_nonneg
    have hAssoc : Ccoef * (d * t) = Ccoef * d * t := (mul_assoc Ccoef d t).symm; exact hsup.trans ((add_le_add h1 h2).trans_eq (by rw [hAssoc]))
  have hG := hGgron hA_mono hA_nonneg hA_zero hd0 hA_bound; have hAt_le_AT : A t ≤ A T0 := hA_mono ⟨ht.1, ht.2⟩ ⟨hT0.le, le_rfl⟩ ht.2
  calc japaneseBracket z ^ 12 * (|fd N t z - f t z| + ‖fderiv ℝ (fd N t) z - fderiv ℝ (f t) z‖) = sun_profileWeight fd N f t z := rfl
    _ ≤ A t := hA_le t ⟨ht.1, ht.2⟩ z
    _ ≤ A T0 := hAt_le_AT
    _ ≤ Ggron * d := hG
set_option maxHeartbeats 799000 in
theorem sun_T5b_weightedC1_profile (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds) (hσ0 : 0 < σ) (hT0 : 0 < T0) (hχ : SmoothCutoff χ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}, SoftSetup σ T0 χ B f fd → ∀ N : ℕ, 1 ≤ N → ∀ t ∈ softTimeInterval T0, ∀ z : Phase, japaneseBracket z ^ 12 * (|fd N t z - f t z| + ‖fderiv ℝ (fd N t) z - fderiv ℝ (f t) z‖) ≤ C * softCutoffScale σ N := by
  obtain ⟨Cfield, hCfield0, hFieldAll⟩ := sun_field_diff_bounds σ T0 χ B; let I : ℝ := sun_velMass
  have hI0 : 0 ≤ I := sun_velMass_nonneg; let Mρf : ℝ := B.decay 0 8 * I
  have hMρf0 : 0 ≤ Mρf := mul_nonneg (B.decay_nonneg 0 8) hI0; let Mfield : ℝ := Mρf * sun_Knear + sun_Bfar
  have hMfield0 : 0 ≤ Mfield := by { dsimp [Mfield]; exact add_nonneg (mul_nonneg hMρf0 sun_Knear_nonneg) sun_Bfar_nonneg }
  let Cbr : ℝ := 2 * ((1 + T0 + Mfield * T0 ^ 2) + (1 + Mfield * T0)); have hCbr0 : 0 ≤ Cbr := by dsimp [Cbr]; positivity
  let CK : ℝ := Cbr ^ 12; have hCK0 : 0 ≤ CK := by dsimp [CK]; positivity
  let Cforce : ℝ := Cfield * (B.decay 1 12 + B.decay 2 12); have hCforce0 : 0 ≤ Cforce := by
    dsimp [Cforce]; exact mul_nonneg hCfield0 (add_nonneg (B.decay_nonneg 1 12) (B.decay_nonneg 2 12))
  let Mflow : ℝ := Real.exp (max 1 (2 * B.field_lipschitz) * T0); have hMflow0 : 0 ≤ Mflow := Real.exp_nonneg _
  let CvalInt : ℝ := CK * Cfield * B.decay 1 12; let CderInt : ℝ := CK * (Mflow ^ 2) * Cforce
  have hCvalInt0 : 0 ≤ CvalInt := by { dsimp [CvalInt]; exact mul_nonneg (mul_nonneg hCK0 hCfield0) (B.decay_nonneg 1 12) }
  have hCderInt0 : 0 ≤ CderInt := by { dsimp [CderInt]; exact mul_nonneg (mul_nonneg hCK0 (sq_nonneg Mflow)) hCforce0 }
  let Cd : ℝ := CvalInt + CderInt; let CA : ℝ := CvalInt + 2 * CderInt
  have hCd0 : 0 ≤ Cd := by dsimp [Cd]; positivity
  have hCA0 : 0 ≤ CA := by dsimp [CA]; positivity
  let Ccoef : ℝ := max Cd CA; have hCcoef0 : 0 ≤ Ccoef := le_trans hCd0 (le_max_left _ _)
  obtain ⟨Ggron, hGgron0, hGgron⟩ := sun_monotone_gronwall (T := T0) (C := Ccoef) hT0 hCcoef0; refine ⟨Ggron, hGgron0, ?_⟩
  intro f fd h N hN t ht z; let d : ℝ := softCutoffScale σ N
  have hd0 : 0 ≤ d := softCutoffScale_nonneg σ N; have hdpos : 0 < d := softCutoffScale_pos (by omega)
  let Kd : Pos → Pos := regularisedKernel 2 χ d; have hKmeas : Measurable Kd := pr_regKernel_measurable h.cutoff hdpos
  have hKle : ∀ x : Pos, ‖Kd x‖ ≤ ‖rieszKernel 2 x‖ := fun x => sun_regularisedKernel_norm_le h.cutoff hd0 x; obtain ⟨Φ, hΦ⟩ := sun_exists_regularisedFrame h N
  have hfieldPred : ∀ {s : ℝ} (hs : s ∈ softTimeInterval T0), ∀ {M0 M1 : ℝ}, 0 ≤ M0 → 0 ≤ M1 → (∀ w : Phase, japaneseBracket w ^ 12 * |fd N s w - f s w| ≤ M0) → (∀ w : Phase, japaneseBracket w ^ 12 * ‖fderiv ℝ (fd N s) w - fderiv ℝ (f s) w‖ ≤ M1) → (∀ x : Pos, ‖sun_fieldDiff σ χ fd N f s x‖ ≤ Cfield * (d + M0)) ∧ (∀ x : Pos, ‖rkFieldDeriv 2 χ d (fd N) s x - rieszFieldDeriv 2 f s x‖ ≤ Cfield * (d + M1)) := by
    intro s hs M0 M1 hM0 hM1 h0 h1; exact hFieldAll h N hN hs hM0 hM1 h0 h1
  let M0c : ℝ := 2 * B.decay 0 12; let M1c : ℝ := 2 * B.decay 1 12
  have hM0c0 : 0 ≤ M0c := mul_nonneg (by norm_num) (B.decay_nonneg 0 12)
  have hM1c0 : 0 ≤ M1c := mul_nonneg (by norm_num) (B.decay_nonneg 1 12)
  have hcrude0 : ∀ s ∈ softTimeInterval T0, ∀ w : Phase, japaneseBracket w ^ 12 * |fd N s w - f s w| ≤ M0c := by
    intro s hs w; have h1 := h.regularised.decay_bound 0 (by norm_num) 12 N s hs w
    rw [norm_iteratedFDeriv_zero] at h1; have h2 := h.limiting.decay_bound 0 (by norm_num) 12 s hs w
    rw [norm_iteratedFDeriv_zero] at h2; have htri : |fd N s w - f s w| ≤ ‖fd N s w‖ + ‖f s w‖ := by { simpa [Real.norm_eq_abs] using norm_sub_le (fd N s w) (f s w) }
    have hW0 : 0 ≤ japaneseBracket w ^ 12 := by positivity
    have hmul := mul_le_mul_of_nonneg_left htri hW0
    calc japaneseBracket w ^ 12 * |fd N s w - f s w| ≤ japaneseBracket w ^ 12 * (‖fd N s w‖ + ‖f s w‖) := hmul
      _ = japaneseBracket w ^ 12 * ‖fd N s w‖ + japaneseBracket w ^ 12 * ‖f s w‖ := by ring
      _ ≤ B.decay 0 12 + B.decay 0 12 := add_le_add h1 h2
      _ = M0c := by dsimp [M0c]; ring
  have hcrude1 : ∀ s ∈ softTimeInterval T0, ∀ w : Phase, japaneseBracket w ^ 12 * ‖fderiv ℝ (fd N s) w - fderiv ℝ (f s) w‖ ≤ M1c := by
    intro s hs w; have h1 := h.regularised.decay_bound 1 (by norm_num) 12 N s hs w
    have h2 := h.limiting.decay_bound 1 (by norm_num) 12 s hs w
    rw [norm_iteratedFDeriv_one] at h1 h2; have htri : ‖fderiv ℝ (fd N s) w - fderiv ℝ (f s) w‖ ≤ ‖fderiv ℝ (fd N s) w‖ + ‖fderiv ℝ (f s) w‖ := norm_sub_le _ _
    have hW0 : 0 ≤ japaneseBracket w ^ 12 := by positivity
    have hmul := mul_le_mul_of_nonneg_left htri hW0
    calc japaneseBracket w ^ 12 * ‖fderiv ℝ (fd N s) w - fderiv ℝ (f s) w‖ ≤ japaneseBracket w ^ 12 * (‖fderiv ℝ (fd N s) w‖ + ‖fderiv ℝ (f s) w‖) := hmul
      _ = japaneseBracket w ^ 12 * ‖fderiv ℝ (fd N s) w‖ + japaneseBracket w ^ 12 * ‖fderiv ℝ (f s) w‖ := by ring
      _ ≤ B.decay 1 12 + B.decay 1 12 := add_le_add h1 h2
      _ = M1c := by dsimp [M1c]; ring
  have hMfield_on : ∀ s ∈ softTimeInterval T0, ∀ x : Pos, ‖kernelRieszField Kd (fd N) s x‖ ≤ Mfield := by
    intro s hs x; have hρd_int : Integrable (spatialDensity (fd N) s) (volume : Measure Pos) := ((h.regularised.classical N).integrable s hs).integral_prod_left
    have hρd_sup : ∀ y : Pos, ‖spatialDensity (fd N) s y‖ ≤ Mρf := by
      intro y; have hb := sun_spatialDensity_bound_of_weight8 (B.decay_nonneg 0 8) (fun w => by
          have h0 := h.regularised.decay_bound 0 (by norm_num) 8 N s hs w
          simpa [norm_iteratedFDeriv_zero] using h0) y
      have hle : (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
        have h1 : (1 : ℝ) ≤ 1 + ‖y‖ ^ 2 := by linarith [sq_nonneg ‖y‖]
        simpa using Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : (-2 : ℝ) ≤ 0)
      calc ‖spatialDensity (fd N) s y‖ ≤ B.decay 0 8 * I * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := hb
        _ ≤ B.decay 0 8 * I * 1 := mul_le_mul_of_nonneg_left hle (mul_nonneg (B.decay_nonneg 0 8) hI0)
        _ = Mρf := by simp [Mρf, mul_one]
    have hρd_nn : ∀ y : Pos, 0 ≤ spatialDensity (fd N) s y := fun y => integral_nonneg fun v => le_of_lt (SoftRegularisedFamily.positive_at h.cutoff h.regularised.toSoftRegularisedFamily N hs (y, v)); have hmassd : ∫ y : Pos, spatialDensity (fd N) s y = 1 := by
      rw [sun_integral_spatialDensity_eq ((h.regularised.classical N).integrable s hs)]; exact SoftSetup.regularised_integral_eq_one h N hs
    have hfd_field := sun_field_norm_le hKle hKmeas hMρf0 hρd_int hρd_sup hρd_nn hmassd x
    calc ‖kernelRieszField Kd (fd N) s x‖ ≤ sun_Knear * Mρf + sun_Bfar := hfd_field
      _ = Mfield := by dsimp [Mfield]; ring
  have hMf_on : ∀ s ∈ softTimeInterval T0, ∀ x : Pos, ‖kernelRieszField (rieszKernel 2) f s x‖ ≤ Mfield := by
    intro s hs x; have hρ_int : Integrable (spatialDensity f s) (volume : Measure Pos) := (h.limiting.classical.integrable s hs).integral_prod_left
    have hρ_sup : ∀ y : Pos, ‖spatialDensity f s y‖ ≤ Mρf := by
      intro y; have hb := sun_spatialDensity_bound_of_weight8 (B.decay_nonneg 0 8) (fun w => by
          have h0 := h.limiting.decay_bound 0 (by norm_num) 8 s hs w
          simpa [norm_iteratedFDeriv_zero] using h0) y
      have hle : (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
        have h1 : (1 : ℝ) ≤ 1 + ‖y‖ ^ 2 := by linarith [sq_nonneg ‖y‖]
        simpa using Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : (-2 : ℝ) ≤ 0)
      calc ‖spatialDensity f s y‖ ≤ B.decay 0 8 * I * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := hb
        _ ≤ B.decay 0 8 * I * 1 := mul_le_mul_of_nonneg_left hle (mul_nonneg (B.decay_nonneg 0 8) hI0)
        _ = Mρf := by simp [Mρf, mul_one]
    have hρ_nn : ∀ y : Pos, 0 ≤ spatialDensity f s y := fun y => integral_nonneg fun v => le_of_lt (SoftProfileCoulomb.positive_at h.limiting.toSoftProfileCoulomb hs (y, v)); have hmass : ∫ y : Pos, spatialDensity f s y = 1 := by
      rw [sun_integral_spatialDensity_eq (h.limiting.classical.integrable s hs)]; exact SoftProfileCoulomb.integral_eq_one h.limiting.toSoftProfileCoulomb h.hT0 hs
    have hf_field := sun_field_norm_le (K := rieszKernel 2) (fun z => le_rfl) (pr_rieszKernel_measurable 2) hMρf0 hρ_int hρ_sup hρ_nn hmass x
    calc ‖kernelRieszField (rieszKernel 2) f s x‖ ≤ sun_Knear * Mρf + sun_Bfar := hf_field
      _ = Mfield := by dsimp [Mfield]; ring
  have hbr := sun_flow_bracket_le h.hT0 hΦ hMfield0 hMfield_on; let A : ℝ → ℝ := sun_cumWeight fd N f
  let Kprof : ℝ := M0c + M1c; have hKprof0 : 0 ≤ Kprof := add_nonneg hM0c0 hM1c0
  have hprofBound : ∀ s ∈ softTimeInterval T0, ∀ w : Phase, sun_profileWeight fd N f s w ≤ Kprof := by
    intro s hs w; have hsum := add_le_add (hcrude0 s hs w) (hcrude1 s hs w)
    have heq : sun_profileWeight fd N f s w = japaneseBracket w ^ 12 * |fd N s w - f s w| + japaneseBracket w ^ 12 * ‖fderiv ℝ (fd N s) w - fderiv ℝ (f s) w‖ := by { dsimp [sun_profileWeight]; ring }
    exact heq.trans_le (by simpa [Kprof] using hsum)
  have hA_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T0, BddAbove {r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) t, ∃ w : Phase, r = sun_profileWeight fd N f s w} := by
    intro t ht; refine ⟨Kprof, ?_⟩
    rintro r ⟨s, hs, w, rfl⟩; exact hprofBound s ⟨hs.1, hs.2.trans ht.2⟩ w
  have hw0_zero : ∀ w : Phase, sun_profileWeight fd N f 0 w = 0 := by
    intro w; have hsame := congrFun (h.same_initial N) w
    have hder0 : fderiv ℝ (fd N 0) w = fderiv ℝ (f 0) w := by rw [h.same_initial N]
    simp [sun_profileWeight, hsame, hder0]
  have hA_zero : A 0 = 0 := by
    have hset : {r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 0, ∃ w : Phase, r = sun_profileWeight fd N f s w} = {0} := by
      ext r; constructor
      · rintro ⟨s, hs, w, rfl⟩
        have hs0 : s = 0 := by linarith [hs.1, hs.2]
        subst hs0; simp [hw0_zero w]
      · intro hr; rw [Set.mem_singleton_iff] at hr; subst hr; exact ⟨0, ⟨le_rfl, le_rfl⟩, 0, (hw0_zero 0).symm⟩
    dsimp [A, sun_cumWeight]; rw [hset]
    simp
  have hA_mono : MonotoneOn A (Set.Icc (0 : ℝ) T0) := by
    intro a ha b hb hab; have hsub : Set.Icc (0 : ℝ) a ⊆ Set.Icc (0 : ℝ) b := fun s hs => ⟨hs.1, hs.2.trans hab⟩
    dsimp [A, sun_cumWeight]; refine csSup_le ?_ ?_
    · exact ⟨sun_profileWeight fd N f 0 0, 0, ⟨le_rfl, ha.1⟩, 0, rfl⟩
    · rintro r ⟨s, hs, w, rfl⟩; exact le_csSup (hA_bdd b hb) ⟨s, hsub hs, w, rfl⟩
  have hA_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) T0, 0 ≤ A t := by
    intro t ht; have hmem : (0 : ℝ) ∈ {r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) t, ∃ w : Phase, r = sun_profileWeight fd N f s w} := ⟨0, ⟨le_rfl, ht.1⟩, 0, (hw0_zero 0).symm⟩
    exact le_csSup (hA_bdd t ht) hmem
  have hA_le : ∀ t ∈ Set.Icc (0 : ℝ) T0, ∀ w : Phase, sun_profileWeight fd N f t w ≤ A t := by
    intro t ht w; exact le_csSup (hA_bdd t ht) ⟨t, ⟨ht.1, le_rfl⟩, w, rfl⟩
  have hA_int : ∀ s ∈ softTimeInterval T0, IntervalIntegrable A volume (0 : ℝ) s := by
    intro s hs; refine (hA_mono.mono ?_).intervalIntegrable
    intro x hx; rw [Set.uIcc_of_le hs.1] at hx
    exact ⟨hx.1, hx.2.trans hs.2⟩
  have hsplit_le : ∀ t ∈ Set.Icc (0 : ℝ) T0, ∀ w : Phase, japaneseBracket w ^ 12 * |fd N t w - f t w| ≤ A t ∧ japaneseBracket w ^ 12 * ‖fderiv ℝ (fd N t) w - fderiv ℝ (f t) w‖ ≤ A t := by
    intro t ht w; have hw := hA_le t ht w
    have heq : sun_profileWeight fd N f t w = japaneseBracket w ^ 12 * |fd N t w - f t w| + japaneseBracket w ^ 12 * ‖fderiv ℝ (fd N t) w - fderiv ℝ (f t) w‖ := by { dsimp [sun_profileWeight]; ring }
    have hnn1 : 0 ≤ japaneseBracket w ^ 12 * |fd N t w - f t w| := by positivity
    have hnn2 : 0 ≤ japaneseBracket w ^ 12 * ‖fderiv ℝ (fd N t) w - fderiv ℝ (f t) w‖ := by positivity
    rw [heq] at hw; exact ⟨(le_add_of_nonneg_right hnn2).trans hw, (le_add_of_nonneg_left hnn1).trans hw⟩
  have hweight_inverse : ∀ s ∈ softTimeInterval T0, ∀ z : Phase, ∀ u ∈ softTimeInterval T0, japaneseBracket z ^ 12 ≤ CK * japaneseBracket (Φ u s z) ^ 12 := by
    intro s hs z u hu; have hinv : Φ s u (Φ u s z) = z := by
      have hc := hΦ.composition s hs u hu s hs z; simpa [hΦ.identity s hs z] using hc
    have hb := hbr u hu s hs (Φ u s z); rw [hinv] at hb
    have hp := pow_le_pow_left₀ (japaneseBracket_pos z).le hb 12; simpa [CK, Cbr, mul_pow] using hp
  exact sun_T5b_final_estimate h N hN hΦ hCfield0 hfieldPred CvalInt CderInt Cd CA Ccoef Ggron Cbr hCd0 hCA0 hCcoef0 hCbr0 (le_max_left _ _) (le_max_right _ _) rfl rfl rfl rfl A rfl hA_zero hA_mono hA_nonneg hA_le hsplit_le hA_int hbr hM0c0 hM1c0 hcrude0 hcrude1 hd0 hGgron t ht z
end RieszChaos.ProofsB.SoftUniform
