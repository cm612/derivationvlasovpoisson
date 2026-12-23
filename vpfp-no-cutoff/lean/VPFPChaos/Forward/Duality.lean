module

public import VPFPChaos.Forward.Unfold
public import VPFPChaos.Forward.WienerRev
public import VPFPChaos.Forward.SmallOff
public import Mathlib.MeasureTheory.Integral.Prod

/-! Killed semigroup duality by path reversal and cell invariance. -/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Set Metric Topology
open scoped NNReal ENNReal

variable (I : Interaction) {N : ℕ} {ρ : ℝ}

abbrev ForwardPaths (N : ℕ) := Fin N → C(ℝ≥0, Pos)

local instance (N : ℕ) : (volume : Measure (Config N)).IsAddHaarMeasure :=
  config_volume_isAddHaarMeasure N

local instance (N : ℕ) : SigmaFinite (volume : Measure (Config N)) := by
  unfold Config
  exact Measure.pi.sigmaFinite _

/-- Joint continuity in the noise and initial condition for a fixed time. -/
theorem Phi_continuous_initial_noise (hρ : 0 < ρ) (r : ℝ≥0) :
    Continuous (fun p : ForwardPaths N × Config N => Phi I N ρ p.1 r p.2) := by
  obtain ⟨L,hF⟩ := forceReg_lipschitz (N := N) I hρ
  have hc := (continuous_eval_const (⟨(r:ℝ),r.2,le_rfl⟩ : Icc (0:ℝ) r)).comp
    (regPath_continuous hF (Real.sqrt (2*I.σ)) r.2)
  exact hc.comp continuous_swap

/-- Borel measurability jointly in time, noise and initial condition. -/
theorem Phi_measurable_joint (hρ : 0 < ρ) :
    Measurable (fun p : ℝ × (ForwardPaths N × Config N) => Phi I N ρ p.2.1 p.1.toNNReal p.2.2) := by
  obtain ⟨L,hF⟩ := forceReg_lipschitz (N := N) I hρ
  exact measurable_uncurry_of_continuous_of_measurable
    (u := fun a : ℝ => fun q : ForwardPaths N × Config N => Phi I N ρ q.1 a.toNNReal q.2)
    (fun q => (regSol_continuous hF _ q.1 q.2).comp (NNReal.continuous_coe.comp continuous_real_toNNReal))
    (fun a => (Phi_continuous_initial_noise I hρ a.toNNReal).measurable)

/-- Measurability of the time integral of a bounded Borel killing rate (no continuity assumption). -/
theorem Phi_cost_measurable (hρ : 0 < ρ) {η : Config N → ℝ} (hη : Measurable η) (r : ℝ≥0) :
    Measurable (fun q : ForwardPaths N × Config N => ∫ a in (0:ℝ)..(r:ℝ),
      η (Phi I N ρ q.1 a.toNNReal q.2)) := by
  have he : (fun q : ForwardPaths N × Config N => ∫ a in (0:ℝ)..(r:ℝ),
      η (Phi I N ρ q.1 a.toNNReal q.2)) =
      (fun q => ∫ a in Ioc (0:ℝ) (r:ℝ), η (Phi I N ρ q.1 a.toNNReal q.2)) :=
    funext fun q => intervalIntegral.integral_of_le r.2
  rw [he]
  have hm : Measurable (fun p : (ForwardPaths N × Config N) × ℝ =>
      η (Phi I N ρ p.1.1 p.2.toNNReal p.1.2)) :=
    (hη.comp (Phi_measurable_joint I hρ)).comp measurable_swap
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) (r:ℝ)))).measurable

theorem Pk_weight_measurable (hρ : 0 < ρ) (j : ℝ) {η ψ : Config N → ℝ}
    (hη : Measurable η) (hψ : Measurable ψ) (r : ℝ≥0) :
    Measurable (fun q : ForwardPaths N × Config N =>
      ψ (Phi I N ρ q.1 r q.2) * Real.exp (-(j * ∫ a in (0:ℝ)..(r:ℝ),
        η (Phi I N ρ q.1 a.toNNReal q.2)))) :=
  (hψ.comp (Phi_continuous_initial_noise I hρ r).measurable).mul
    (Real.measurable_exp.comp (measurable_const.mul (Phi_cost_measurable I hρ hη r)).neg)

private theorem dualCost_bound {η : Config N → ℝ} {B : ℝ}
    (hη : ∀ z, |η z| ≤ B) (r : ℝ≥0) (w : ForwardPaths N) (z : Config N) :
    |∫ a in (0:ℝ)..(r:ℝ), η (Phi I N ρ w a.toNNReal z)| ≤ B*r := by
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg (show (0:ℝ) ≤ (r:ℝ) from r.2)] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := (r:ℝ)) (C := B) (f := fun a => η (Phi I N ρ w a.toNNReal z))
      (fun a _ => by rw [Real.norm_eq_abs]; exact hη _)

private theorem dualExp_bound (j : ℝ) {η : Config N → ℝ} {B : ℝ}
    (hη : ∀ z, |η z| ≤ B) (r : ℝ≥0) (w : ForwardPaths N) (z : Config N) :
    Real.exp (-(j * ∫ a in (0:ℝ)..(r:ℝ), η (Phi I N ρ w a.toNNReal z))) ≤
      Real.exp (|j| * B * r) := by
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ |j * ∫ a in (0:ℝ)..(r:ℝ), η (Phi I N ρ w a.toNNReal z)| := neg_le_abs _
    _ = |j| * |∫ a in (0:ℝ)..(r:ℝ), η (Phi I N ρ w a.toNNReal z)| := abs_mul _ _
    _ ≤ |j| * (B*r) := mul_le_mul_of_nonneg_left (dualCost_bound I hη r w z) (abs_nonneg _)
    _ = _ := by ring

private theorem dual_cell_bound (x : Pos) (hx : x ∈ Geometry.cell .torus) : ‖x‖ ≤ 2 := by
  change ∀ i, 0 ≤ x i ∧ x i < 1 at hx
  have h3 : ∀ i, x i ^ 2 ≤ 1 := fun i => by nlinarith [(hx i).1, (hx i).2]
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.2
  refine ⟨by norm_num, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  have hsum : ∑ i : Fin 3, x i ^ 2 ≤ ∑ _i : Fin 3, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => h3 i
  simp at hsum
  linarith

/-- Bounded tests supported in a velocity ball remain integrable on the torus cell
after composition with the flow. In whole space use volume preservation. -/
theorem Phi_cell_integrable (hρ : 0 < ρ) (w : ForwardPaths N) (r : ℝ≥0) {ψ : Config N → ℝ}
    (hψm : Measurable ψ) (hψb : ∃ B, ∀ z, |ψ z| ≤ B)
    (hψR : ∃ R : ℝ, ∀ z, (∃ i, R < ‖(z i).2‖) → ψ z = 0)
    (hψint : Integrable ψ (volume.restrict (domainConfig I.geom N))) :
    Integrable (fun z => ψ (Phi I N ρ w r z)) (volume.restrict (domainConfig I.geom N)) := by
  cases hgeom : I.geom with
  | whole =>
    have he : domainConfig Geometry.whole N = univ := by simp [domainConfig,Geometry.domain,Geometry.cell]
    rw [hgeom,he,Measure.restrict_univ] at hψint
    rw [he,Measure.restrict_univ]
    exact (Phi_measurePreserving I hρ w r).integrable_comp_of_integrable hψint
  | torus =>
    obtain ⟨B,hB⟩ := hψb
    obtain ⟨R,hR⟩ := hψR
    obtain ⟨L,hF⟩ := forceReg_lipschitz (N := N) I hρ
    obtain ⟨C,hC⟩ := (regKernel_isRegKernel I hρ).bdd
    have hC0 := le_max_right C 0
    have hFB (y : Config N) (i : Fin N) : ‖forceReg I N ρ y i‖ ≤ max C 0 := by
      rw [← Dynkin.forceKt_regKernel]
      exact Dynkin.forceKt_norm_le _ _ (fun x => (hC x).trans (le_max_left _ _)) hC0 y i
    let c := Real.sqrt (2*I.σ)
    let D := domainConfig Geometry.torus N
    let M := max 2 (R + (r:ℝ)*max C 0 + ‖noiseInc c w r‖)
    have hM0 : 0 ≤ M := (by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _)
    have hD : MeasurableSet D := by
      have h : D = ⋂ i : Fin N, ⋂ a : Fin 3, (fun z : Config N => (z i).1 a) ⁻¹' Ico (0:ℝ) 1 := by
        ext z
        simp [D,domainConfig,Geometry.domain,Geometry.cell,mem_Ico]
      rw [h]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun a =>
        (by fun_prop : Measurable (fun z : Config N => (z i).1 a)) measurableSet_Ico
    have hzB (z : Config N) (hz : z ∈ D) (hne : ψ (Phi I N ρ w r z) ≠ 0) : z ∈ closedBall 0 M := by
      rw [mem_closedBall_zero_iff]
      apply (pi_norm_le_iff_of_nonneg hM0).2
      intro i
      rw [Prod.norm_def]
      apply max_le
      · exact (dual_cell_bound _ (hz i (mem_univ i)).1).trans (le_max_left _ _)
      · have hv : ‖(Phi I N ρ w r z i).2‖ ≤ R := le_of_not_gt fun h => hne (hR _ ⟨i,h⟩)
        have hvel := regSol_velocity hF (fun _ _ h => forceReg_congr_pos I ρ h) c w z i r
        have hi : ‖(∫ s in (0:ℝ)..(r:ℝ), forceReg I N ρ
          (regSol c (forceReg I N ρ) w z s) i)‖ ≤ max C 0 * r := by
          simpa only [sub_zero,abs_of_nonneg (show (0:ℝ) ≤ (r:ℝ) from r.2)] using
            intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := (r:ℝ))
              (f := fun s => forceReg I N ρ (regSol c (forceReg I N ρ) w z s) i)
              (C := max C 0) (fun s _ => hFB _ i)
        have he : (z i).2 = (Phi I N ρ w r z i).2 -
            (∫ s in (0:ℝ)..(r:ℝ), forceReg I N ρ (regSol c (forceReg I N ρ) w z s) i) -
            noiseInc c w r i := by
          change _ = (regSol c (forceReg I N ρ) w z r i).2 - _ - _
          rw [hvel]; abel
        have hn := norm_le_pi_norm (noiseInc c w r) i
        rw [he]
        refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
        change _ ≤ max 2 (R + (r:ℝ)*max C 0 + ‖noiseInc c w r‖)
        apply le_max_of_le_right
        linarith
    have hmaj : Integrable ((closedBall (0 : Config N) M).indicator (fun _ => B))
        (volume.restrict D) :=
      ((integrableOn_const (μ := volume) (measure_closedBall_lt_top (μ := volume)
        (x := (0:Config N)) (r := M)).ne).integrable_indicator measurableSet_closedBall).restrict
    apply hmaj.mono'
      ((hψm.comp ((Phi_measurePreserving I hρ w r).measurable)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hD] with z hz
    by_cases he : z ∈ closedBall (0 : Config N) M
    · rw [indicator_of_mem he, Real.norm_eq_abs]
      exact hB _
    · rw [indicator_of_notMem he]
      change ‖ψ (Phi I N ρ w r z)‖ ≤ 0
      rw [not_not.mp (fun hn => he (hzB z hz hn)), norm_zero]

/-- Flip is a continuous involution. -/
theorem flipV_continuous : Continuous (@flipV N) := by
  apply continuous_pi
  intro i
  exact (continuous_fst.comp (continuous_apply i)).prodMk
    ((continuous_snd.comp (continuous_apply i)).neg)

@[simp] theorem flipV_flipV (z : Config N) : flipV (flipV z) = z := by
  funext i
  simp [flipV]

theorem periodic_comp_flipV {G : Geometry} {f : Config N → ℝ}
    (hf : IsPeriodicConfig G N f) : IsPeriodicConfig G N (fun z => f (flipV z)) := by
  intro z i p hp
  have he : flipV (Function.update z i ((z i).1+p,(z i).2)) =
      Function.update (flipV z) i (((flipV z) i).1+p,((flipV z) i).2) := by
    funext k
    by_cases hk : k = i <;> simp [flipV,hk]
  change f (flipV (Function.update z i ((z i).1+p,(z i).2))) = _
  rw [he,hf _ i p hp]

private noncomputable def dualWeight (j : ℝ) (η ψ : Config N → ℝ)
    (r : ℝ≥0) (w : ForwardPaths N) (z : Config N) : ℝ :=
  ψ (Phi I N ρ w r z) * Real.exp (-(j * ∫ a in (0:ℝ)..(r:ℝ), η (Phi I N ρ w a.toNNReal z)))

private theorem dualWeight_periodic (hρ : 0 < ρ) (j : ℝ) {η ψ : Config N → ℝ}
    (hη : IsPeriodicConfig I.geom N η) (hψ : IsPeriodicConfig I.geom N ψ)
    (r : ℝ≥0) (w : ForwardPaths N) :
    IsPeriodicConfig I.geom N (dualWeight I (ρ := ρ) j η ψ r w) := by
  intro z i p hp
  unfold dualWeight
  have hψ' : ψ (Phi I N ρ w r (Function.update z i ((z i).1+p,(z i).2))) =
      ψ (Phi I N ρ w r z) := by
    rw [Phi_periodic_update I hρ w r z i p hp,hψ _ i p hp]
  have hη' (a : ℝ) : η (Phi I N ρ w a.toNNReal (Function.update z i ((z i).1+p,(z i).2))) =
      η (Phi I N ρ w a.toNNReal z) := by
    rw [Phi_periodic_update I hρ w a.toNNReal z i p hp,hη _ i p hp]
  simp_rw [hψ',hη']

private theorem dualWeight_abs_bound (j : ℝ) {η ψ : Config N → ℝ} {Bη Bψ : ℝ}
    (hη : ∀ z, |η z| ≤ Bη) (hψ : ∀ z, |ψ z| ≤ Bψ)
    (r : ℝ≥0) (w : ForwardPaths N) (z : Config N) :
    |dualWeight I (ρ := ρ) j η ψ r w z| ≤ Bψ * Real.exp (|j| * Bη * r) := by
  unfold dualWeight
  rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul (hψ _) (dualExp_bound I j hη r w z)
    (Real.exp_nonneg _) ((abs_nonneg (ψ z)).trans (hψ z))

/-- The reversal relation transfers the time-integrated killing weight. -/
private theorem dualCost_reverse (hρ : 0 < ρ) (η : Config N → ℝ) (r : ℝ≥0)
    (w : ForwardPaths N) (z : Config N) :
    (∫ a in (0:ℝ)..(r:ℝ), η (Phi I N ρ w a.toNNReal z)) =
      ∫ a in (0:ℝ)..(r:ℝ),
        η (flipV (Phi I N ρ (revNoise N r w) a.toNNReal (flipV (Phi I N ρ w r z)))) := by
  let f (a : ℝ) := η (flipV (Phi I N ρ (revNoise N r w) a.toNNReal (flipV (Phi I N ρ w r z))))
  calc
    _ = ∫ a in (0:ℝ)..(r:ℝ), f ((r:ℝ)-a) := by
      apply intervalIntegral.integral_congr
      intro a ha
      have ha₁ : a ∈ Icc (0:ℝ) (r:ℝ) := by
        simpa only [uIcc_of_le (show (0:ℝ) ≤ (r:ℝ) from r.2)] using ha
      have ha' : a.toNNReal ≤ r := by
        have h : (a.toNNReal:ℝ) ≤ (r:ℝ) := by simpa [Real.coe_toNNReal _ ha₁.1] using ha₁.2
        exact_mod_cast h
      have hs : r - a.toNNReal = ((r:ℝ)-a).toNNReal := by
        apply NNReal.eq
        rw [NNReal.coe_sub ha',Real.coe_toNNReal _ ha₁.1,Real.coe_toNNReal _ (sub_nonneg.mpr ha₁.2)]
      change η (Phi I N ρ w a.toNNReal z) = η (flipV (Phi I N ρ (revNoise N r w) ((r:ℝ)-a).toNNReal (flipV (Phi I N ρ w r z))))
      rw [← hs, ← Phi_reverse I hρ w r z a.toNNReal ha']
    _ = _ := by rw [intervalIntegral.integral_comp_sub_left]; simp [f]

private theorem Phi_reverse_start (hρ : 0 < ρ) (r : ℝ≥0)
    (w : ForwardPaths N) (z : Config N) :
    flipV (Phi I N ρ (revNoise N r w) r (flipV (Phi I N ρ w r z))) = z := by
  obtain ⟨L,hF⟩ := forceReg_lipschitz (N := N) I hρ
  have h := Phi_reverse I hρ w r z 0 r.2
  rw [tsub_zero] at h
  have hz : Phi I N ρ w 0 z = z := regSol_zero hF _ _ _
  rwa [hz,eq_comm] at h

/-- Reversal of all noise paths is measurable. -/
theorem revNoise_measurable (r : ℝ≥0) : Measurable (revNoise N r) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.2
  intro s
  exact ((ContinuousMap.measurable_eval (max r s)).comp (measurable_pi_apply i)).sub
    ((ContinuousMap.measurable_eval (r-s)).comp (measurable_pi_apply i))

/-- Killed semigroup duality, with the periodicity of the killing rate as
required for the lifted torus formulation. -/
theorem duality (hρ : 0 < ρ) (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (j : ℝ) (η ψ χ : Config N → ℝ)
    (hηm : Measurable η) (hηb : ∃ B, ∀ z, |η z| ≤ B) (hηp : IsPeriodicConfig I.geom N η)
    (hψm : Measurable ψ) (hψb : ∃ B, ∀ z, |ψ z| ≤ B)
    (hψR : ∃ R : ℝ, ∀ z, (∃ i, R < ‖(z i).2‖) → ψ z = 0) (hψp : IsPeriodicConfig I.geom N ψ)
    (hψint : Integrable ψ (volume.restrict (domainConfig I.geom N)))
    (hχm : Measurable χ) (hχb : ∃ B, ∀ z, |χ z| ≤ B) (hχp : IsPeriodicConfig I.geom N χ) (r : ℝ≥0) :
    ∫ z in domainConfig I.geom N, Pk I N ρ W j η ψ r z * χ z
      = ∫ y in domainConfig I.geom N, ψ y * Pk I N ρ W j (fun z => η (flipV z)) (fun z => χ (flipV z)) r (flipV y) := by
  obtain ⟨Bη,hBη⟩ := hηb
  obtain ⟨Bψ,hBψ⟩ := hψb
  obtain ⟨Bχ,hBχ⟩ := hχb
  obtain ⟨R,hR⟩ := hψR
  let μ := Measure.pi fun _ : Fin N => W
  let ν := volume.restrict (domainConfig I.geom N)
  let : IsProbabilityMeasure μ := wienerPi_isProbabilityMeasure hW N
  let ηR (z : Config N) := η (flipV z)
  let χR (z : Config N) := χ (flipV z)
  have hηRm : Measurable ηR := hηm.comp flipV_continuous.measurable
  have hχRm : Measurable χR := hχm.comp flipV_continuous.measurable
  let C := Bχ * Real.exp (|j| * Bη * r)
  have hC0 : 0 ≤ C := mul_nonneg ((abs_nonneg _).trans (hBχ (0:Config N))) (Real.exp_nonneg _)
  have hBψ0 : 0 ≤ Bψ := (abs_nonneg _).trans (hBψ (0:Config N))
  let f (w : ForwardPaths N) (z : Config N) := dualWeight I (ρ := ρ) j η ψ r w z * χ z
  let g (w : ForwardPaths N) (y : Config N) := ψ y * dualWeight I (ρ := ρ) j ηR χR r w (flipV y)
  have hfm : Measurable (Function.uncurry f) :=
    (Pk_weight_measurable I hρ j hηm hψm r).mul (hχm.comp measurable_snd)
  have hgm : Measurable (Function.uncurry g) :=
    (hψm.comp measurable_snd).mul ((Pk_weight_measurable I hρ j hηRm hχRm r).comp
      (measurable_fst.prodMk (flipV_continuous.measurable.comp measurable_snd)))
  have hfbound (w : ForwardPaths N) (z : Config N) :
      ‖f w z‖ ≤ C * ‖ψ (Phi I N ρ w r z)‖ := by
    unfold f dualWeight C
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have hExp := dualExp_bound I (ρ := ρ) j hBη r w z
    have h := mul_le_mul hExp (hBχ z) (abs_nonneg _) (Real.exp_nonneg (|j| * Bη * r))
    have hh := mul_le_mul_of_nonneg_left h (abs_nonneg (ψ (Phi I N ρ w r z)))
    calc
      _ = |ψ (Phi I N ρ w r z)| * (Real.exp (-(j * ∫ a in (0:ℝ)..(r:ℝ),
          η (Phi I N ρ w a.toNNReal z))) * |χ z|) := by ring
      _ ≤ _ := by convert hh using 1; ring
  have hgbound (w : ForwardPaths N) (y : Config N) : ‖g w y‖ ≤ C*‖ψ y‖ := by
    unfold g
    rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs,mul_comm C]
    exact mul_le_mul_of_nonneg_left (dualWeight_abs_bound I (ρ := ρ) j
      (η := ηR) (ψ := χR) (fun z => hBη _) (fun z => hBχ _) r w (flipV y)) (abs_nonneg _)
  have hfrow (w : ForwardPaths N) : Integrable (f w) ν := by
    have hψi := Phi_cell_integrable I hρ w r hψm ⟨Bψ,hBψ⟩ ⟨R,hR⟩ hψint
    exact (hψi.norm.const_mul C).mono' (hfm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (hfbound w))
  have hgnorm (w : ForwardPaths N) :
      Integrable (g w) ν :=
    (hψint.norm.const_mul C).mono' (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (hgbound w))
  have hgint : Integrable (Function.uncurry g) (μ.prod ν) :=
    ((hψint.norm.const_mul C).comp_snd μ).mono' hgm.aestronglyMeasurable
      (Eventually.of_forall fun q => hgbound q.1 q.2)
  have hfint : Integrable (Function.uncurry f) (μ.prod ν) := by
    apply (integrable_prod_iff hfm.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall hfrow,?_⟩
    apply (integrable_const (C * ∫ z, ‖ψ z‖ ∂ν)).mono'
      hfm.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable
    filter_upwards [] with w
    have hnon : 0 ≤ ∫ z, ‖f w z‖ ∂ν := integral_nonneg fun z => norm_nonneg _
    change ‖∫ z, ‖f w z‖ ∂ν‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg hnon]
    have hψi := Phi_cell_integrable I hρ w r hψm ⟨Bψ,hBψ⟩ ⟨R,hR⟩ hψint
    calc
      _ ≤ ∫ z, C * ‖ψ (Phi I N ρ w r z)‖ ∂ν :=
        integral_mono (hfrow w).norm (hψi.norm.const_mul C) (hfbound w)
      _ = _ := by
        rw [integral_const_mul]
        exact congrArg (fun a : ℝ => C*a)
          (Phi_cell_invariant I hρ w r (fun z => ‖ψ z‖) hψm.norm
            (fun z i p hp => by change ‖ψ (Function.update z i ((z i).1+p,(z i).2))‖ = _; rw [hψp z i p hp])
            ⟨Bψ,fun z => by simpa [Real.norm_eq_abs,abs_abs] using hBψ z⟩
            ⟨R,fun z h => by rw [hR z h,norm_zero]⟩
            hψint.norm)
  have hpoint (w : ForwardPaths N) (z : Config N) :
      f w z = g (revNoise N r w) (Phi I N ρ w r z) := by
    unfold f g dualWeight
    unfold ηR χR
    rw [Phi_reverse_start I hρ r w z, dualCost_reverse I hρ η r w z]
    ring
  have hgperiod (w : ForwardPaths N) : IsPeriodicConfig I.geom N (g w) := by
    have h := periodic_comp_flipV (dualWeight_periodic I hρ j
      (periodic_comp_flipV hηp) (periodic_comp_flipV hχp) r w)
    intro z i p hp
    change ψ (Function.update z i ((z i).1+p,(z i).2)) *
      dualWeight I (ρ := ρ) j ηR χR r w (flipV (Function.update z i ((z i).1+p,(z i).2))) = _
    rw [hψp z i p hp]
    exact congrArg (fun a : ℝ => ψ z * a) (h z i p hp)
  have hrow (w : ForwardPaths N) : (∫ z, f w z ∂ν) = ∫ y, g (revNoise N r w) y ∂ν := by
    simp_rw [hpoint]
    exact Phi_cell_invariant I hρ w r (g (revNoise N r w))
      (hgm.comp (measurable_const.prodMk measurable_id))
      (hgperiod _)
      ⟨C*Bψ,fun y => (by simpa [Real.norm_eq_abs] using hgbound (revNoise N r w) y : |g (revNoise N r w) y| ≤ C*|ψ y|).trans
        (mul_le_mul_of_nonneg_left (hBψ y) hC0)⟩
      ⟨R,fun y hy => by simp [g,hR y hy]⟩
      (hgnorm _)
  have hRev : Measure.map (revNoise N r) μ = μ := wiener_rev W hW r
  have hrevint : (∫ w, (∫ y, g (revNoise N r w) y ∂ν) ∂μ) =
      ∫ w, ∫ y, g w y ∂ν ∂μ := by
    have hmeas : Measurable (fun w => ∫ y, g w y ∂ν) :=
      hgm.stronglyMeasurable.integral_prod_right.measurable
    have hh := integral_map (revNoise_measurable (N := N) r).aemeasurable
      (hmeas.aestronglyMeasurable (μ := Measure.map (revNoise N r) μ))
    rw [hRev] at hh
    exact hh.symm
  change (∫ z, Pk I N ρ W j η ψ r z * χ z ∂ν) =
    ∫ y, ψ y * Pk I N ρ W j ηR χR r (flipV y) ∂ν
  calc
    _ = ∫ z, ∫ w, f w z ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with z
      unfold f dualWeight Pk
      rw [integral_mul_const]
    _ = ∫ w, ∫ z, f w z ∂ν ∂μ := (integral_integral_swap hfint).symm
    _ = ∫ w, ∫ y, g (revNoise N r w) y ∂ν ∂μ := integral_congr_ae (Eventually.of_forall hrow)
    _ = ∫ w, ∫ y, g w y ∂ν ∂μ := hrevint
    _ = ∫ y, ∫ w, g w y ∂μ ∂ν := integral_integral_swap hgint
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      unfold g dualWeight Pk
      rw [integral_const_mul]

end VPFPChaos
