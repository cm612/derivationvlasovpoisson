module
public import RepulsiveChaos.Fast.Metric.LevelSet
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical Topology

noncomputable def softmaxGapWeight {d : ℕ} (φ : Space d → ℝ) (center : Space d)
    (R u : ℝ) (z ξ : Space d) : ℝ := Real.exp (-supportGap φ center ξ z R/u)

theorem softmaxWeight_gap_eq {d : ℕ} (φ : Space d → ℝ) (center : Space d) (R u : ℝ)
    (hu : u ≠ 0) (z ξ : Space d) :
    softmaxWeight φ center R u z ξ = Real.exp (φ z/u)*softmaxGapWeight φ center R u z ξ := by
  unfold softmaxWeight softmaxGapWeight supportGap
  rw [← Real.exp_add]
  congr 1
  field_simp
  <;> ring

theorem softmaxGapWeight_continuous {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center z : Space d) {R u : ℝ} (hR : 0 ≤ R) :
    Continuous (softmaxGapWeight φ center R u z) :=
  Real.continuous_exp.comp ((metric_supportGap_continuous hφ center z hR).neg.div_const u)

noncomputable def softmaxMassCoeff (d j : ℕ) : ℝ := (j:ℝ)^d*Real.exp (1-j)

theorem softmaxMassCoeff_summable (d : ℕ) : Summable (softmaxMassCoeff d) := by
  have hq : ‖Real.exp (-1:ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_lt_one_iff).2 (by norm_num)
  have hs := (summable_pow_mul_geometric_of_norm_lt_one d hq).mul_left (Real.exp 1)
  apply hs.congr
  intro j
  unfold softmaxMassCoeff
  rw [show (1:ℝ)-(j:ℝ) = 1+(j:ℝ)*(-1) by ring,Real.exp_add,Real.exp_nat_mul]
  ring

noncomputable def softmaxMassConstant (d : ℕ) : ℝ := 1+∑' j : ℕ, softmaxMassCoeff d j

theorem softmaxMassConstant_pos (d : ℕ) : 0 < softmaxMassConstant d := by
  unfold softmaxMassConstant
  have h : 0 ≤ ∑' j : ℕ, softmaxMassCoeff d j := tsum_nonneg fun j => by unfold softmaxMassCoeff; positivity
  linarith

theorem softmax_levelSet_meas {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R : ℝ} (hR : 0 ≤ R) {z : Space d} (hz : z ∈ Metric.closedBall center R) (s : ℝ) :
    MeasurableSet (levelSet φ center z R s) :=
  (metric_levelSet_convex_compact hφ center hR hz s).2.measurableSet

theorem softmax_levelSet_subset {d : ℕ} (φ : Space d → ℝ) (center z : Space d) (R s : ℝ) :
    levelSet φ center z R s ⊆ Metric.closedBall 0 1 := fun _ h => h.1

theorem softmax_gapWeight_lintegral_upper {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R u : ℝ} (hR : 0 < R) (hu : 0 < u)
    {z : Space d} (hz : z ∈ Metric.closedBall center R) :
    (∫⁻ ξ in Metric.closedBall (0:Space d) 1, ENNReal.ofReal (softmaxGapWeight φ center R u z ξ)) ≤
      ENNReal.ofReal (softmaxMassConstant d)*volume (levelSet φ center z R u) := by
  let B := Metric.closedBall (0:Space d) 1
  let F (j : ℕ) (ξ : Space d) : ℝ≥0∞ :=
    if j=0 then 0 else (levelSet φ center z R ((j:ℝ)*u)).indicator
      (fun _ => ENNReal.ofReal (Real.exp (1-j))) ξ
  have hFm (j : ℕ) : Measurable (F j) := by
    unfold F
    split
    · exact measurable_const
    · exact measurable_const.indicator (softmax_levelSet_meas hφ center hR.le hz _)
  have hpoint (ξ : Space d) (hξ : ξ ∈ B) :
      ENNReal.ofReal (softmaxGapWeight φ center R u z ξ) ≤ ∑' j, F j ξ := by
    let D := supportGap φ center ξ z R
    have hD : 0 ≤ D := ((supportGap_facts hφ center hR.le hz).1 ξ hξ).1
    let j := ⌊D/u⌋₊ + 1
    have hj : j ≠ 0 := Nat.succ_ne_zero _
    have hfloor := Nat.floor_le (div_nonneg hD hu.le)
    have hceil := Nat.lt_floor_add_one (D/u)
    have hjD : D ≤ (j:ℝ)*u := (div_le_iff₀ hu).1 (by simpa [j] using hceil.le)
    have hD' : (j:ℝ)-1 ≤ D/u := by simpa [j] using hfloor
    refine le_trans ?_ (ENNReal.le_tsum (f:=fun j => F j ξ) j)
    unfold F
    rw [if_neg hj,Set.indicator_of_mem (show ξ ∈ levelSet φ center z R ((j:ℝ)*u) from ⟨hξ,hjD⟩)]
    unfold softmaxGapWeight
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      change -D/u ≤ 1-(j:ℝ)
      rw [neg_div]; linarith only [hD']))
  have hterm (j : ℕ) :
      (∫⁻ ξ in B, F j ξ) ≤ ENNReal.ofReal (softmaxMassCoeff d j)*volume (levelSet φ center z R u) := by
    by_cases hj : j=0
    · simp [F,hj]
    · have hJ : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
      unfold F
      simp only [if_neg hj]
      rw [lintegral_indicator_const (softmax_levelSet_meas hφ center hR.le hz _),
        Measure.restrict_apply (softmax_levelSet_meas hφ center hR.le hz _),
        inter_eq_left.mpr (softmax_levelSet_subset φ center z R _)]
      have hs := metric_levelSet_scale hφ center hR hz u hu j hJ
      calc
        _ ≤ ENNReal.ofReal (Real.exp (1-(j:ℝ))) *
            (ENNReal.ofReal ((j:ℝ)^d)*volume (levelSet φ center z R u)) := by
          exact mul_le_mul_right hs _
        _ = _ := by
          rw [← mul_assoc,mul_comm (ENNReal.ofReal (Real.exp (1-(j:ℝ)))) _,← ENNReal.ofReal_mul (by positivity)]
          rfl
  calc
    _ ≤ ∫⁻ ξ in B, ∑' j, F j ξ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_closedBall (x:=(0:Space d)) (ε:=1))] with ξ hξ
      exact hpoint ξ hξ
    _ = ∑' j, ∫⁻ ξ in B, F j ξ := lintegral_tsum fun j => (hFm j).aemeasurable
    _ ≤ ∑' j, ENNReal.ofReal (softmaxMassCoeff d j)*volume (levelSet φ center z R u) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' j, softmaxMassCoeff d j)*volume (levelSet φ center z R u) := by
      rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg (fun j => by unfold softmaxMassCoeff; positivity)
        (softmaxMassCoeff_summable d)]
    _ ≤ _ := by
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      unfold softmaxMassConstant
      linarith

theorem softmax_mass_lower {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {φ : Space d → ℝ}, ConvexLip φ → ∀ (center : Space d) {R u : ℝ}, 0 < R → 0 < u →
      ∀ {z : Space d}, z ∈ Metric.closedBall center R → ∀ {K : Set (Space d)}, MeasurableSet K →
        K ⊆ levelSet φ center z R u →
        ENNReal.ofReal (((1:ℝ)/4)^d)*volume (levelSet φ center z R u) ≤ volume K →
        c ≤ (∫ ξ in K, softmaxWeight φ center R u z ξ)/softmaxZ φ center R u z := by
  let A := softmaxMassConstant d
  let q := ((1:ℝ)/4)^d
  let c := Real.exp (-1)*q/A
  have hA : 0 < A := softmaxMassConstant_pos d
  have hq : 0 < q := by unfold q; positivity
  refine ⟨c,by unfold c; positivity,?_⟩
  intro φ hφ center R u hR hu z hz K hm hK hsize
  let U := levelSet φ center z R u
  let B := Metric.closedBall (0:Space d) 1
  let w := softmaxGapWeight φ center R u z
  let G := ∫ ξ in B, w ξ
  let E := Real.exp (φ z/u)
  have hE : 0 < E := Real.exp_pos _
  have hU : IsCompact U := (metric_levelSet_convex_compact hφ center hR.le hz u).2
  have hUfin : volume U ≠ ⊤ := hU.measure_ne_top
  have hUpos : 0 < volume U := metric_levelSet_pos hφ center hR hz u hu
  have hKfin : volume K ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono hK) hUfin.lt_top)
  have hUreal : 0 < (volume U).toReal := ENNReal.toReal_pos hUpos.ne' hUfin
  have hKsize : q*(volume U).toReal ≤ (volume K).toReal := by
    have hh := ENNReal.toReal_mono hKfin hsize
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hq.le] at hh
    exact hh
  have hwc : Continuous w := softmaxGapWeight_continuous hφ center z hR.le
  have hwB : IntegrableOn w B := hwc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hwK : IntegrableOn w K := hwB.mono_set (hK.trans (softmax_levelSet_subset φ center z R u))
  have hG0 : 0 ≤ G := integral_nonneg (fun ξ => (Real.exp_pos _).le)
  have hupper := softmax_gapWeight_lintegral_upper hd hφ center hR hu hz
  have hG : G ≤ A*(volume U).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUfin) hupper
    rw [← ofReal_integral_eq_lintegral_ofReal hwB (Filter.Eventually.of_forall (fun ξ => (Real.exp_pos _).le)),
      ENNReal.toReal_ofReal hG0, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hA.le] at h
    exact h
  have hKlower : Real.exp (-1)*(volume K).toReal ≤ ∫ ξ in K, w ξ := by
    have hh := integral_mono_ae (integrableOn_const (C:=Real.exp (-1)) hKfin) hwK (by
      filter_upwards [ae_restrict_mem (μ:=volume) hm] with ξ hξ
      have hξ' : supportGap φ center ξ z R ≤ u := (hK hξ).2
      unfold w softmaxGapWeight
      apply Real.exp_le_exp.mpr
      apply (le_div_iff₀ hu).2
      linarith)
    rw [setIntegral_const,Measure.real_def,smul_eq_mul,mul_comm] at hh
    exact hh
  have hZ := (softmax_weight_facts hd hφ center hR hu z).2.2
  have hZe : softmaxZ φ center R u z = E*G := by
    unfold softmaxZ E G w
    simp_rw [softmaxWeight_gap_eq φ center R u hu.ne']
    rw [integral_const_mul]
  have hGe : 0 < G := by
    rw [hZe] at hZ
    rcases mul_pos_iff.mp hZ with h|h
    · exact h.2
    · linarith [h.1]
  have hKe : (∫ ξ in K, softmaxWeight φ center R u z ξ) = E*(∫ ξ in K,w ξ) := by
    unfold E w
    simp_rw [softmaxWeight_gap_eq φ center R u hu.ne']
    rw [integral_const_mul]
  rw [hZe,hKe,mul_div_mul_left _ _ hE.ne']
  apply (le_div_iff₀ hGe).2
  calc
    c*G ≤ c*(A*(volume U).toReal) := mul_le_mul_of_nonneg_left hG (by unfold c; positivity)
    _ = Real.exp (-1)*(q*(volume U).toReal) := by unfold c; field_simp
    _ ≤ Real.exp (-1)*(volume K).toReal := mul_le_mul_of_nonneg_left hKsize (Real.exp_pos _).le
    _ ≤ _ := hKlower

end RepulsiveChaos
