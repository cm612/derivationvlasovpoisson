module

public import RieszChaos.ProofsB.S2.S2CapsTools
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Set.Piecewise

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

/-- Measurability of `u ↦ ‖X u‖ ^ e` on the restricted interval, for `e < 0`,
from `AEStronglyMeasurable X` on the interval. -/
lemma s2_aemeasurable_norm_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {X : α → ℝ} {e : ℝ} (he : e < 0)
    (hX : AEMeasurable X μ) :
    AEMeasurable (fun u => ‖X u‖ ^ e) μ := by
  let F : ℝ → ℝ := (Set.Ioi (0 : ℝ)).piecewise (fun r : ℝ => r ^ e) (fun _ => 0)
  have hFmeas : Measurable F := by
    refine ContinuousOn.measurable_piecewise ?_ ?_ measurableSet_Ioi
    · refine ContinuousOn.rpow_const continuousOn_id ?_
      intro r hr
      left
      exact (mem_Ioi.mp hr).ne'
    · exact continuousOn_const
  have hXnorm : AEMeasurable (fun u => ‖X u‖) μ := hX.norm
  have hcomp : AEMeasurable (fun u => F (‖X u‖)) μ :=
    hFmeas.comp_aemeasurable hXnorm
  refine hcomp.congr ?_
  refine Filter.Eventually.of_forall fun u => ?_
  dsimp only [F]
  have hnn : 0 ≤ ‖X u‖ := norm_nonneg _
  by_cases hpos : 0 < ‖X u‖
  · rw [Set.piecewise_eq_of_mem (Set.Ioi (0 : ℝ)) (fun r : ℝ => r ^ e) (fun _ => 0)
      (mem_Ioi.mpr hpos)]
  · have hzero : ‖X u‖ = 0 := le_antisymm (le_of_not_gt hpos) hnn
    have hnot : ‖X u‖ ∉ Set.Ioi (0 : ℝ) := by simp [hzero]
    rw [Set.piecewise_eq_of_notMem (Set.Ioi (0 : ℝ)) (fun r : ℝ => r ^ e) (fun _ => 0) hnot]
    rw [hzero]
    exact ((Real.rpow_eq_zero_iff_of_nonneg le_rfl).2 ⟨rfl, he.ne⟩).symm

/-- Elementary integral `∫_0^{B^e} (t^{1/e} - B) dt = B^{e+1}/(-e-1)` for `B>0`, `e<-1`. -/
lemma s2_layer_radial_integral {B e : ℝ} (hB : 0 < B) (he : e < -1) :
    (∫ t in (0 : ℝ)..(B ^ e), (t ^ (1 / e) - B))
      = B ^ (e + 1) / (-e - 1) := by
  have heneg : e < 0 := by linarith
  have he0 : e ≠ 0 := ne_of_lt heneg
  have hexp : -1 < 1 / e := by
    have hneg : 0 < -e := by linarith
    have h1 : 1 / e = -(1 / (-e)) := by field_simp
    have h2 : 0 < 1 / (-e) := one_div_pos.mpr hneg
    have h3 : 1 / (-e) < 1 := by
      rw [div_lt_one hneg]
      linarith
    linarith
  have hint_rpow : IntervalIntegrable (fun t : ℝ => t ^ (1 / e)) volume 0 (B ^ e) :=
    intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := B ^ e) hexp
  have hint_const : IntervalIntegrable (fun _ : ℝ => B) volume 0 (B ^ e) :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_sub hint_rpow hint_const]
  rw [integral_rpow (Or.inl hexp)]
  rw [intervalIntegral.integral_const]
  have hzero : (0 : ℝ) ^ (1 / e + 1) = 0 :=
    Real.zero_rpow (by linarith : (1 : ℝ) / e + 1 ≠ 0)
  rw [hzero, sub_zero]
  have hsmul : (B ^ e - (0 : ℝ)) • B = (B ^ e) * B := by simp
  rw [hsmul]
  have hpow : (B ^ e) ^ (1 / e + 1) = B ^ (e + 1) := by
    rw [← Real.rpow_mul hB.le]
    congr 1
    rw [mul_add, mul_one_div_cancel he0, mul_one]
    ring
  have hpow2 : B ^ e * B = B ^ (e + 1) := by
    calc B ^ e * B = B ^ e * B ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = B ^ (e + 1) := by rw [← Real.rpow_add hB]
  rw [hpow, hpow2]
  have h1e1 : (1 / e + 1) = (e + 1) / e := by
    field_simp [he0]; ring
  rw [h1e1]
  have he1 : e + 1 ≠ 0 := by linarith
  have hneg : -e - 1 ≠ 0 := by linarith
  field_simp [he0, he1, hneg]
  ring

/-- Layer-cake bound for the mollified position kernel
`(B + |X u|)^e` with `e < -1`: it is controlled by `B^{e+1}` and the
inverse speed scale. -/
lemma s2_integral_power_add_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {X V A : ℝ → E} {h L U B e : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hL : 0 ≤ L)
    (hLh : L * h ≤ 1 / 8) (hLh2 : L * h ^ 2 ≤ 1 / 8)
    (hU : 0 < U) (hB : 0 < B) (he : e < -1)
    (hX : ∀ u ∈ Set.Icc (0 : ℝ) h, HasDerivWithinAt X (V u) (Set.Icc 0 h) u)
    (hV : ∀ u ∈ Set.Icc (0 : ℝ) h, HasDerivWithinAt V (A u) (Set.Icc 0 h) u)
    (hA : ∀ u ∈ Set.Icc (0 : ℝ) h, ‖A u‖ ≤ L * ‖X u‖)
    (hspeed : ∀ u ∈ Set.Icc (0 : ℝ) h, (1 / 2 : ℝ) * U ≤ ‖V u‖) :
    (∫ u in Set.Icc (0 : ℝ) h, (B + ‖X u‖) ^ e ∂(volume : Measure ℝ))
      ≤ 9 * B ^ (e + 1) / (-e - 1) / min 1 (U / 2) := by
  let v0 : ℝ := min 1 (U / 2)
  have hv0pos : 0 < v0 := lt_min zero_lt_one (by linarith)
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) h)
  let f : ℝ → ℝ := fun u => (B + ‖X u‖) ^ e
  have hXc : ContinuousOn X (Set.Icc (0 : ℝ) h) :=
    fun u hu => (hX u hu).continuousWithinAt
  have hXmeas : AEStronglyMeasurable X μ := hXc.aestronglyMeasurable measurableSet_Icc
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) h) := by
    refine ContinuousOn.rpow_const ?_ ?_
    · exact continuousOn_const.add hXc.norm
    · intro u hu
      left
      have : 0 ≤ ‖X u‖ := norm_nonneg _
      linarith [hB.le]
  have hf_meas : AEStronglyMeasurable f μ := hf_cont.aestronglyMeasurable measurableSet_Icc
  have hf_nonneg : ∀ u, 0 ≤ f u := by
    intro u
    exact Real.rpow_nonneg (by linarith [hB.le, norm_nonneg (X u)]) e
  have hf_bound : ∀ u ∈ Set.Icc (0 : ℝ) h, f u ≤ B ^ e := by
    intro u hu
    apply Real.rpow_le_rpow_of_nonpos hB _ (le_of_lt (by linarith : e < 0))
    linarith [norm_nonneg (X u)]
  have hIcc_fin : μ Set.univ < ⊤ := by
    dsimp [μ]
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hf_int : Integrable f μ := by
    refine Integrable.of_bound hf_meas (B ^ e) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg u)]
    exact hf_bound u hu
  let gB : ℝ → ℝ := fun t => (9 / v0) * (t ^ (1 / e) - B)
  let Bnd : ℝ → ℝ := (Set.Ioc (0 : ℝ) (B ^ e)).indicator gB
  have hBe_pos : 0 < B ^ e := Real.rpow_pos_of_pos hB e
  have hBe_le : 0 ≤ B ^ e := hBe_pos.le
  have heneg : e < 0 := by linarith
  have hinvneg : 1 / e < 0 := by
    rw [one_div]; exact inv_lt_zero.mpr heneg
  have hexp : -1 < 1 / e := by
    have hneg : 0 < -e := by linarith
    have h1 : 1 / e = -(1 / (-e)) := by field_simp
    have h2 : 0 < 1 / (-e) := one_div_pos.mpr hneg
    have h3 : 1 / (-e) < 1 := by
      rw [div_lt_one hneg]
      linarith
    linarith
  have hgB_interval : IntervalIntegrable gB volume 0 (B ^ e) := by
    have hr : IntervalIntegrable (fun t : ℝ => t ^ (1 / e)) volume 0 (B ^ e) :=
      intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := B ^ e) hexp
    have hc : IntervalIntegrable (fun _ : ℝ => B) volume 0 (B ^ e) := intervalIntegrable_const
    have hsub : IntervalIntegrable (fun t : ℝ => t ^ (1 / e) - B) volume 0 (B ^ e) :=
      hr.sub hc
    simpa [gB] using hsub.const_mul (9 / v0)
  have hgB_ioc : IntegrableOn gB (Set.Ioc (0 : ℝ) (B ^ e)) (volume : Measure ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hBe_le).mp hgB_interval
  have hBnd_int : Integrable Bnd (volume : Measure ℝ) := by
    rw [show Bnd = (Set.Ioc (0 : ℝ) (B ^ e)).indicator gB from rfl]
    exact (integrable_indicator_iff measurableSet_Ioc).mpr hgB_ioc
  have hBnd_int_restrict : Integrable Bnd ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) :=
    hBnd_int.restrict
  -- layer-cake formula
  have hconv := hf_int.integral_eq_integral_meas_lt (Eventually.of_forall hf_nonneg)
  -- pointwise bound on the tail measure
  have hmeasure_le : ∀ t ∈ Set.Ioi (0 : ℝ),
      μ.real {u : ℝ | t < f u} ≤ Bnd t := by
    intro t ht
    have htpos : 0 < t := ht
    have hA_real : μ.real {u : ℝ | t < f u} = (volume : Measure ℝ).real
        ({u : ℝ | t < f u} ∩ Set.Icc (0 : ℝ) h) := by
      rw [measureReal_restrict_apply' measurableSet_Icc]
    by_cases hge : B ^ e ≤ t
    · have hempty : {u : ℝ | t < f u} ∩ Set.Icc (0 : ℝ) h = ∅ := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hlt hu
        have hb := hf_bound u hu
        linarith
      by_cases heq : t = B ^ e
      · have hpow_eq : (B ^ e) ^ (1 / e) = B := by
          rw [← Real.rpow_mul hB.le]
          have hmul : e * (1 / e) = 1 := by
            rw [mul_one_div_cancel (ne_of_lt heneg)]
          rw [hmul, Real.rpow_one]
        have hg0 : gB t = 0 := by
          simp only [gB]
          rw [heq, hpow_eq, sub_self, mul_zero]
        have hBnd0 : Bnd t = 0 := by
          have hmem : t ∈ Set.Ioc (0 : ℝ) (B ^ e) := ⟨htpos, le_of_eq heq⟩
          simp [Bnd, Set.indicator_of_mem hmem, hg0]
        have hzero : μ.real {u : ℝ | t < f u} = 0 := by
          rw [hA_real, hempty, measureReal_empty]
        rw [hzero, hBnd0]
      · have hnot : t ∉ Set.Ioc (0 : ℝ) (B ^ e) := by
          intro h
          exact heq (le_antisymm h.2 hge)
        have hzero : μ.real {u : ℝ | t < f u} = 0 := by
          rw [hA_real, hempty, measureReal_empty]
        have hBnd0 : Bnd t = 0 := by simp [Bnd, Set.indicator_of_notMem hnot]
        rw [hzero, hBnd0]
    · have hlt : t < B ^ e := lt_of_not_ge hge
      have hmem : t ∈ Set.Ioc (0 : ℝ) (B ^ e) := ⟨htpos, hlt.le⟩
      have hρpos : 0 < t ^ (1 / e) - B := by
        have hpow_eq : (B ^ e) ^ (1 / e) = B := by
          rw [← Real.rpow_mul hB.le]
          have hmul : e * (1 / e) = 1 := by
            rw [mul_one_div_cancel (ne_of_lt heneg)]
          rw [hmul, Real.rpow_one]
        have hlt' : (B ^ e) ^ (1 / e) < t ^ (1 / e) := by
          rw [Real.rpow_lt_rpow_iff_of_neg hBe_pos htpos hinvneg]
          exact hlt
        linarith
      let ρ : ℝ := t ^ (1 / e) - B
      have hsub : ({u : ℝ | t < f u} ∩ Set.Icc (0 : ℝ) h)
          ⊆ Set.Icc (0 : ℝ) h ∩ {u : ℝ | ‖X u‖ ≤ ρ} := by
        intro u hu
        obtain ⟨htfu, huIcc⟩ := hu
        refine ⟨huIcc, ?_⟩
        dsimp only [f] at htfu
        have hbase_pos : 0 < B + ‖X u‖ := by linarith [hB, norm_nonneg (X u)]
        have hpow_eq : ((B + ‖X u‖) ^ e) ^ (1 / e) = B + ‖X u‖ := by
          rw [← Real.rpow_mul hbase_pos.le]
          have hmul : e * (1 / e) = 1 := by rw [mul_one_div_cancel (ne_of_lt heneg)]
          rw [hmul, Real.rpow_one]
        have hlt' : ((B + ‖X u‖) ^ e) ^ (1 / e) < t ^ (1 / e) := by
          rw [Real.rpow_lt_rpow_iff_of_neg (Real.rpow_pos_of_pos hbase_pos e) htpos hinvneg]
          exact htfu
        rw [hpow_eq] at hlt'
        have hle : B + ‖X u‖ ≤ t ^ (1 / e) := le_of_lt hlt'
        dsimp only [ρ]
        have hle' : ‖X u‖ ≤ t ^ (1 / e) - B := by linarith
        exact hle' 
      have hmono : (volume : Measure ℝ).real
            ({u : ℝ | t < f u} ∩ Set.Icc (0 : ℝ) h)
          ≤ (volume : Measure ℝ).real (Set.Icc (0 : ℝ) h ∩ {u : ℝ | ‖X u‖ ≤ ρ}) :=
        measureReal_mono hsub
      have hball := s2_case1_ball_measure (X := X) (V := V) (A := A)
        (h := h) (L := L) (U := U) (ρ := ρ)
        hh hh1 hL hLh hLh2 hρpos.le hU hX hV hA hspeed
      have hfinal : μ.real {u : ℝ | t < f u} ≤ 9 * ρ / v0 := by
        rw [hA_real]
        exact hmono.trans hball
      have hBnd_val : Bnd t = 9 * ρ / v0 := by
        simp only [Bnd, Set.indicator_of_mem hmem, gB, ρ]
        ring
      rw [hBnd_val]
      exact hfinal
  have hlayer_le : (∫ t in Set.Ioi (0 : ℝ), μ.real {u : ℝ | t < f u})
      ≤ ∫ t in Set.Ioi (0 : ℝ), Bnd t := by
    refine integral_mono_of_nonneg ?_ hBnd_int_restrict ?_
    · refine Filter.Eventually.of_forall fun t => ?_
      exact MeasureTheory.measureReal_nonneg
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hmeasure_le t ht
  have hBnd_eval : (∫ t in Set.Ioi (0 : ℝ), Bnd t) = 9 * B ^ (e + 1) / (-e - 1) / v0 := by
    have hzero_out : ∀ t : ℝ, t ∉ Set.Ioi (0 : ℝ) → Bnd t = 0 := by
      intro t ht
      have hnot : t ∉ Set.Ioc (0 : ℝ) (B ^ e) := by
        intro h; exact ht h.1
      simp [Bnd, Set.indicator_of_notMem hnot]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
    have hind : (∫ t : ℝ, Bnd t) = ∫ t in Set.Ioc (0 : ℝ) (B ^ e), gB t := by
      rw [show Bnd = (Set.Ioc (0 : ℝ) (B ^ e)).indicator gB from rfl]
      rw [integral_indicator measurableSet_Ioc]
    rw [hind]
    rw [← intervalIntegral.integral_of_le hBe_le]
    have hconst : (∫ t in (0 : ℝ)..(B ^ e), gB t)
        = (9 / v0) * (∫ t in (0 : ℝ)..(B ^ e), (t ^ (1 / e) - B)) := by
      simp only [gB]
      rw [intervalIntegral.integral_const_mul]
    rw [hconst, s2_layer_radial_integral hB he]
    field_simp [hv0pos.ne']
  calc (∫ u in Set.Icc (0 : ℝ) h, (B + ‖X u‖) ^ e ∂(volume : Measure ℝ))
      = ∫ u, f u ∂μ := rfl
    _ = ∫ t in Set.Ioi (0 : ℝ), μ.real {u : ℝ | t < f u} := hconv
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), Bnd t := hlayer_le
    _ = 9 * B ^ (e + 1) / (-e - 1) / v0 := hBnd_eval
    _ = 9 * B ^ (e + 1) / (-e - 1) / min 1 (U / 2) := rfl


end RieszChaos
