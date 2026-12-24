module
public import ThermalChaos.Infra.Torus.ShellCalculus
public import ThermalChaos.Infra.Torus.Mollifier
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Cylindrical coordinates and Newton's shell theorem for radial densities. -/

@[expose] public section
namespace ThermalChaos.GreenProofs
open ThermalChaos MeasureTheory Set Filter InnerProductSpace
open scoped Topology ENNReal

abbrev ShellPlane := EuclideanSpace ℝ (Fin 2)

noncomputable def gdAxis (r : ℝ) : Pos := EuclideanSpace.single (0 : Fin 3) r

theorem gdAxis_norm (r : ℝ) : ‖gdAxis r‖ = |r| := by
  simp [gdAxis,Real.norm_eq_abs]

noncomputable def gdCyl : Pos ≃ᵐ ℝ × ShellPlane :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (0:Fin 3)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

theorem gdCyl_preserving : MeasurePreserving gdCyl volume volume := by
  unfold gdCyl
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)).trans
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (0:Fin 3)).trans
      ((MeasurePreserving.id volume).prod ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).symm _)))

theorem gdCyl_symm_zero (p : ℝ × ShellPlane) : (gdCyl.symm p) 0 = p.1 := by
  rfl

theorem gdCyl_symm_succ (p : ℝ × ShellPlane) (i : Fin 2) : (gdCyl.symm p) i.succ = p.2 i := by
  rfl

theorem gdCyl_norm_sq (p : ℝ × ShellPlane) : ‖gdCyl.symm p‖^2 = p.1^2+‖p.2‖^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),Fin.sum_univ_succ,
    EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [gdCyl_symm_zero,gdCyl_symm_succ,Real.norm_eq_abs,sq_abs]

theorem gdCyl_dist_sq (r : ℝ) (p : ℝ × ShellPlane) :
    ‖gdAxis r-gdCyl.symm p‖^2 = (r-p.1)^2+‖p.2‖^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),Fin.sum_univ_succ,
    EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp [gdAxis,PiLp.sub_apply,gdCyl_symm_zero,gdCyl_symm_succ,EuclideanSpace.single,Real.norm_eq_abs, sq_abs]

theorem gdCyl_norm (p : ℝ × ShellPlane) : ‖gdCyl.symm p‖ = Real.sqrt (p.1^2+‖p.2‖^2) := by
  rw [← gdCyl_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem gdCyl_dist (r : ℝ) (p : ℝ × ShellPlane) :
    ‖gdAxis r-gdCyl.symm p‖ = Real.sqrt ((r-p.1)^2+‖p.2‖^2) := by
  rw [← gdCyl_dist_sq,Real.sqrt_sq (norm_nonneg _)]

theorem gd_shell_integrable {ν : Pos → ℝ} (hnn : ∀ y, 0 ≤ ν y)
    (hb : ∃ B, ∀ y, ν y ≤ B) (hint : Integrable ν) (x : Pos) :
    Integrable (fun y => ‖x-y‖⁻¹*ν y) := by
  obtain ⟨B,hB⟩ := hb
  let P := (Metric.ball (0:Pos) 1).indicator (fun z => ‖z‖⁻¹)
  have hp : Integrable P := (integrable_indicator_iff measurableSet_ball).mpr
    (by simpa only [Real.rpow_neg_one] using (CoulombCutoff.integrableOn_rpow_norm_ball (s:=1) (r:=1) (by norm_num) one_pos))
  have hmp : MeasurePreserving (fun y : Pos => x-y) volume volume :=
    (measurePreserving_add_left (volume : Measure Pos) x).comp (Measure.measurePreserving_neg volume)
  have hp' : Integrable (fun y => P (x-y)) := hmp.integrable_comp_of_integrable hp
  have hdom : Integrable (fun y => max B 0*P (x-y)+ν y) := (hp'.const_mul _).add hint
  apply hdom.mono'
  · exact (continuous_const.sub continuous_id).norm.measurable.inv.aestronglyMeasurable.mul hint.aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hnn y))]
    by_cases hy : x-y ∈ Metric.ball (0:Pos) 1
    · rw [show P (x-y) = ‖x-y‖⁻¹ from indicator_of_mem hy _]
      have h := mul_le_mul_of_nonneg_left ((hB y).trans (le_max_left B 0)) (inv_nonneg.mpr (norm_nonneg (x-y)))
      linarith [hnn y]
    · rw [show P (x-y) = 0 from indicator_of_notMem hy _,mul_zero,zero_add]
      have hr : 1 ≤ ‖x-y‖ := by simpa [Metric.mem_ball,dist_zero_right,not_lt] using hy
      exact mul_le_of_le_one_left (hnn y) (inv_le_one_of_one_le₀ hr)

theorem gd_shell_rotation {ν : Pos → ℝ} (hrad : ∀ x y, ‖x‖=‖y‖ → ν x=ν y) (x : Pos) :
    (∫ y, ‖x-y‖⁻¹*ν y) = ∫ y, ‖gdAxis ‖x‖-y‖⁻¹*ν y := by
  let R := (ℝ ∙ (x-gdAxis ‖x‖))ᗮ.reflection
  have hR : R x = gdAxis ‖x‖ := Submodule.reflection_sub (by rw [gdAxis_norm,abs_norm])
  have hmp := R.measurePreserving
  have he : (fun y => ‖gdAxis ‖x‖-R y‖⁻¹*ν (R y)) = fun y => ‖x-y‖⁻¹*ν y := by
    funext y
    rw [← hR,← map_sub,R.norm_map,hrad _ _ (R.norm_map y)]
  have hh := hmp.integral_comp R.toHomeomorph.measurableEmbedding (fun y => ‖gdAxis ‖x‖-y‖⁻¹*ν y)
  rw [he] at hh
  exact hh


noncomputable def gdShellWeight (θ : ℝ → ℝ) : ℝ → ℝ :=
  (Ioi 0).indicator (fun s => s^2*θ s)

noncomputable def gdShellIntegrand (r : ℝ) (θ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if |p.2| < p.1 then (gdShellWeight θ p.1*p.1⁻¹) * (Real.sqrt (r^2+p.1^2-2*r*p.2))⁻¹ else 0

theorem gd_shell_inner (r : ℝ) (hr : 0 < r) (θ : ℝ → ℝ) (s : ℝ) :
    (∫ z, gdShellIntegrand r θ (s,z)) = 2*gdShellWeight θ s/(max r s) := by
  by_cases hs : 0 < s
  · have he : (fun z => gdShellIntegrand r θ (s,z)) =
        (Ioo (-s) s).indicator (fun z => (gdShellWeight θ s*s⁻¹)*(Real.sqrt (r^2+s^2-2*r*z))⁻¹) := by
      funext z
      unfold gdShellIntegrand
      by_cases hz : |z| < s
      · rw [if_pos hz,indicator_of_mem (show z ∈ Ioo (-s) s from abs_lt.mp hz)]
      · rw [if_neg hz,indicator_of_notMem (fun hh : z ∈ Ioo (-s) s => hz (abs_lt.mpr hh))]
    rw [he,integral_indicator measurableSet_Ioo,integral_const_mul,gd_vertical_integral r s hr hs]
    by_cases h : r ≤ s
    · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
      field_simp
      <;> ring
    · rw [max_eq_left (le_of_not_ge h),abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
      field_simp
      <;> ring
  · have he : (fun z => gdShellIntegrand r θ (s,z)) = fun _ => 0 := by
      funext z
      unfold gdShellIntegrand
      rw [if_neg (by linarith [abs_nonneg z])]
    rw [he,integral_zero]
    simp [gdShellWeight,indicator_of_notMem (show s ∉ Ioi (0:ℝ) from hs)]

theorem gd_shell_integrand_integrable (r : ℝ) (hr : 0 < r) (θ : ℝ → ℝ)
    (hθ : ∀ s, 0 ≤ θ s) (hw : Integrable (gdShellWeight θ)) :
    Integrable (gdShellIntegrand r θ) (volume.prod volume) := by
  let W := gdShellWeight θ
  have hW0 (s : ℝ) : 0 ≤ W s := indicator_nonneg (fun z _ => mul_nonneg (sq_nonneg _) (hθ _)) _
  have h0 (p : ℝ × ℝ) : 0 ≤ gdShellIntegrand r θ p := by
    unfold gdShellIntegrand
    split_ifs with h
    · have hs : 0 < p.1 := (abs_nonneg p.2).trans_lt h
      exact mul_nonneg (mul_nonneg (hW0 _) (inv_nonneg.mpr hs.le)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    · exact le_rfl
  have hm : AEStronglyMeasurable (gdShellIntegrand r θ) (volume.prod volume) := by
    have hm1 : AEStronglyMeasurable (fun p : ℝ×ℝ => W p.1) (volume.prod volume) :=
      hw.aestronglyMeasurable.comp_fst
    have hm2 : Measurable (fun p : ℝ×ℝ => p.1⁻¹) := measurable_fst.inv
    have hm3 : Measurable (fun p : ℝ×ℝ => (Real.sqrt (r^2+p.1^2-2*r*p.2))⁻¹) := by fun_prop
    have hm4 : MeasurableSet {p : ℝ×ℝ | |p.2| < p.1} :=
      measurableSet_lt (continuous_abs.measurable.comp measurable_snd) measurable_fst
    exact ((hm1.mul hm2.aestronglyMeasurable).mul hm3.aestronglyMeasurable).indicator hm4
  apply (integrable_prod_iff hm).mpr
  refine ⟨?_,?_⟩
  · filter_upwards [(countable_singleton r).ae_notMem (volume : Measure ℝ)] with s hsne
    by_cases hs : 0 < s
    · have he : (fun z => gdShellIntegrand r θ (s,z)) =
          (Ioo (-s) s).indicator (fun z => (W s*s⁻¹)*(Real.sqrt (r^2+s^2-2*r*z))⁻¹) := by
        funext z
        unfold gdShellIntegrand W
        by_cases hz : |z| < s
        · rw [if_pos hz,indicator_of_mem (show z ∈ Ioo (-s) s from abs_lt.mp hz)]
        · rw [if_neg hz,indicator_of_notMem (fun hh : z ∈ Ioo (-s) s => hz (abs_lt.mpr hh))]
      rw [he]
      apply (integrable_indicator_iff measurableSet_Ioo).mpr
      apply IntegrableOn.mono_set _ Ioo_subset_Icc_self
      apply ContinuousOn.integrableOn_Icc
      have hC : Continuous (fun z : ℝ => Real.sqrt (r^2+s^2-2*r*z)) := by fun_prop
      have hne (z : ℝ) (hz : z ∈ Icc (-s) s) : Real.sqrt (r^2+s^2-2*r*z) ≠ 0 := by
        apply ne_of_gt
        apply Real.sqrt_pos.mpr
        have hsq : 0 < (r-s)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hsne))
        nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hz.2)]
      exact continuousOn_const.mul (hC.continuousOn.inv₀ hne)
    · have he : (fun z => gdShellIntegrand r θ (s,z)) = fun _ => 0 := by
        funext z
        unfold gdShellIntegrand
        rw [if_neg (by linarith [abs_nonneg z])]
      rw [he]
      exact integrable_zero _ _ _
  · have he : (fun s => ∫ z, ‖gdShellIntegrand r θ (s,z)‖) =
        fun s => 2*W s/(max r s) := by
      funext s
      simp_rw [Real.norm_of_nonneg (h0 _)]
      exact gd_shell_inner r hr θ s
    rw [he]
    have hR : Integrable (fun s => (2/r)*W s) := hw.const_mul _
    apply hR.mono' (by exact ((hw.aestronglyMeasurable.const_mul 2).mul
      ((continuous_const (y:=r) |>.max continuous_id).measurable.inv.aestronglyMeasurable)) |>.congr (ae_of_all _ (fun s => by rfl)))
    filter_upwards with s
    have hmax : 0 < max r s := hr.trans_le (le_max_left _ _)
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (hW0 s)) hmax.le)]
    calc
      _ ≤ 2*W s/r := div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (hW0 s)) hr (le_max_left _ _)
      _ = _ := by ring


/-- Exact radial integral in dimension two. -/
theorem gd_radial_plane (f : ℝ → ℝ) :
    (∫ y : ShellPlane, f ‖y‖) = 2*Real.pi*(∫ s in Ioi (0:ℝ), s*f s) := by
  rw [integral_fun_norm_addHaar volume f]
  simp [finrank_euclideanSpace_fin,Measure.real,ENNReal.toReal_ofReal Real.pi_pos.le,smul_eq_mul,mul_assoc]

theorem gd_radial_space (f : ℝ → ℝ) :
    (∫ y : Pos, f ‖y‖) = 4*Real.pi*(∫ s in Ioi (0:ℝ), s^2*f s) := by
  rw [integral_fun_norm_addHaar volume f]
  simp [finrank_euclideanSpace_fin,Measure.real,ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*4/3),smul_eq_mul]
  ring

/-- Newton's shell integration, including at radii in the density's support. -/
theorem gd_newton_shell_eq {ν : Pos → ℝ} (hnn : ∀ y, 0 ≤ ν y)
    (hb : ∃ B, ∀ y, ν y ≤ B) (hint : Integrable ν)
    (hrad : ∀ x y, ‖x‖=‖y‖ → ν x=ν y) (x : Pos) :
    (∫ y, ‖x-y‖⁻¹*ν y) = ∫ y, (max ‖x‖ ‖y‖)⁻¹*ν y := by
  by_cases hx : x=0
  · subst x
    simp [max_eq_right (norm_nonneg _)]
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let θ := fun s : ℝ => ν (gdAxis s)
  have he (y : Pos) : ν y = θ ‖y‖ := hrad _ _ (by rw [gdAxis_norm,abs_norm])
  have hw : Integrable (gdShellWeight θ) := by
    apply (integrable_indicator_iff measurableSet_Ioi).mpr
    have hi : Integrable (fun y : Pos => θ ‖y‖) := by simpa only [← he] using hint
    simpa [finrank_euclideanSpace_fin,smul_eq_mul] using (integrable_fun_norm_addHaar volume (f:=θ)).mp hi
  have hFi := gd_shell_integrand_integrable r hr θ (fun s => hnn _) hw
  have hi := gd_shell_integrable hnn hb hint (gdAxis r)
  rw [gd_shell_rotation hrad x]
  change (∫ y, ‖gdAxis r-y‖⁻¹*ν y) = _
  have hmp := gdCyl_preserving.symm gdCyl
  let F := fun y : Pos => ‖gdAxis r-y‖⁻¹*ν y
  have hcomp := hmp.integral_comp gdCyl.symm.measurableEmbedding F
  change (∫ p : ℝ×ShellPlane, F (gdCyl.symm p)) = ∫ y, F y at hcomp
  have hInt : Integrable (fun p : ℝ×ShellPlane => F (gdCyl.symm p)) (volume.prod volume) :=
    hmp.integrable_comp_of_integrable hi
  change (∫ y, F y) = _
  rw [← hcomp]
  change (∫ p : ℝ×ShellPlane, F (gdCyl.symm p) ∂volume.prod volume) = _
  rw [integral_prod _ hInt]
  have hslice (z : ℝ) : (∫ w : ShellPlane, F (gdCyl.symm (z,w))) =
      2*Real.pi*(∫ s, gdShellIntegrand r θ (s,z)) := by
    have hEq (w : ShellPlane) : F (gdCyl.symm (z,w)) =
        (Real.sqrt ((r-z)^2+‖w‖^2))⁻¹ * θ (Real.sqrt (z^2+‖w‖^2)) := by
      unfold F
      rw [gdCyl_dist,he,gdCyl_norm]
    simp_rw [hEq]
    rw [gd_radial_plane (fun t => (Real.sqrt ((r-z)^2+t^2))⁻¹ * θ (Real.sqrt (z^2+t^2)))]
    congr 1
    have hE : (∫ t in Ioi (0:ℝ), t*((Real.sqrt ((r-z)^2+t^2))⁻¹*θ (Real.sqrt (z^2+t^2)))) =
        ∫ t in Ioi (0:ℝ), t*((Real.sqrt (r^2+(Real.sqrt (z^2+t^2))^2-2*r*z))⁻¹*θ (Real.sqrt (z^2+t^2))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [Real.sq_sqrt (by positivity : 0 ≤ z^2+t^2)]
      congr 3 <;> ring
    rw [hE,gd_cylindrical_radial_change z (fun s => (Real.sqrt (r^2+s^2-2*r*z))⁻¹*θ s)]
    rw [← integral_indicator measurableSet_Ioi]
    congr 1
    funext s
    unfold gdShellIntegrand
    by_cases hs : |z| < s
    · rw [indicator_of_mem (show s ∈ Ioi |z| from hs),if_pos hs]
      have hs0 : 0 < s := (abs_nonneg z).trans_lt hs
      rw [gdShellWeight,indicator_of_mem (show s ∈ Ioi (0:ℝ) from hs0)]
      field_simp
      <;> ring
    · rw [indicator_of_notMem (show s ∉ Ioi |z| from hs),if_neg hs]
  simp_rw [hslice]
  rw [integral_const_mul]
  have hswi : (∫ z, ∫ s, gdShellIntegrand r θ (s,z)) =
      ∫ s, ∫ z, gdShellIntegrand r θ (s,z) := (integral_integral_swap (f := fun s z => gdShellIntegrand r θ (s,z)) hFi).symm
  rw [hswi]
  simp_rw [gd_shell_inner r hr θ]
  have hEq : (∫ s, 2*gdShellWeight θ s/max r s) =
      2*(∫ s in Ioi (0:ℝ), s^2*((max r s)⁻¹*θ s)) := by
    rw [← integral_const_mul,← integral_indicator measurableSet_Ioi]
    congr 1
    funext s
    unfold gdShellWeight
    by_cases hs : s ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem hs,indicator_of_mem hs]
      simp [div_eq_mul_inv]
      ring
    · rw [indicator_of_notMem hs,indicator_of_notMem hs]
      simp
  rw [hEq]
  simp_rw [he]
  change _ = ∫ y : Pos, (max r ‖y‖)⁻¹*θ ‖y‖
  rw [gd_radial_space (fun s => (max r s)⁻¹*θ s)]
  ring

/-- GD1: integrability and exact Newton shell identity, in blueprint form. -/
theorem gd_newton_shell {ν : Pos → ℝ} (hrad : ∀ x y, ‖x‖ = ‖y‖ → ν x = ν y) (hnn : ∀ y, 0 ≤ ν y)
    (hb : ∃ B, ∀ y, ν y ≤ B) (hint : Integrable ν) (x : Pos) :
    Integrable (fun y => ‖x - y‖⁻¹ * ν y) ∧
      ∫ y, ‖x - y‖⁻¹ * ν y = ∫ y, (max ‖x‖ ‖y‖)⁻¹ * ν y :=
  ⟨gd_shell_integrable hnn hb hint x, gd_newton_shell_eq hnn hb hint hrad x⟩

end ThermalChaos.GreenProofs
