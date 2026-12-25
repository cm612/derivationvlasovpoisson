module
public import RepulsiveChaos.Stress.Rest.Shallow
public import RepulsiveChaos.Stress.Rest.Growing.TransitionSuffix

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal

/-- A single level of the suffix excursion sum. All non-fast excursions may
be charged to one common nonnegative time-integrable majorant. Complete
interiors are disjoint, including when the membership time is an endpoint. -/
theorem suffix_level_abs_bound {r I D : ℝ → ℝ} {l T : ℝ} (hT : 0 ≤ T)
    (hr : ContDiff ℝ 1 r) (hD : IntegrableOn D (Icc 0 T))
    (hD0 : ∀ t, 0 ≤ D t) (W : ℝ → (ℝ × ℝ) → ℝ≥0∞)
    (hinc : ∀ ρ ∈ Icc (1/2:ℝ) 1, ∀ e : ℝ × ℝ, CompleteExcursion r T ρ e →
      l ≤ e.1 → ENNReal.ofReal |I e.2-I e.1| ≤
        ENNReal.ofReal (∫ t in Ioo e.1 e.2,D t)+W ρ e) :
    ∀ᵐ ρ ∂volume.restrict (Icc (1/2:ℝ) 1),
      ENNReal.ofReal |∑' e : ℝ × ℝ, if CompleteExcursion r T ρ e ∧ l ≤ e.1 then I e.2-I e.1 else 0| ≤
        ENNReal.ofReal (∫ t in Icc 0 T,D t) +
        ∑' e : ℝ × ℝ, W ρ e := by
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc,
    ae_mono Measure.restrict_le_self (complete_ae_finite r hT hr)] with ρ hρ hfin
  obtain ⟨es,hes⟩ := hfin
  let S := es.filter (fun e => l ≤ e.1)
  have hS (e : ℝ × ℝ) : e ∈ S ↔ CompleteExcursion r T ρ e ∧ l ≤ e.1 := by
    simp [S,hes]
  have hsum : (∑' e : ℝ × ℝ, if CompleteExcursion r T ρ e ∧ l ≤ e.1 then I e.2-I e.1 else 0) =
      ∑ e ∈ S,(I e.2-I e.1) := by
    rw [tsum_eq_sum (s:=S)]
    · exact Finset.sum_congr rfl fun e he => if_pos ((hS e).mp he)
    · intro e he
      rw [if_neg (fun h => he ((hS e).mpr h))]
  have hsub (e : ℝ × ℝ) (he : e ∈ S) : Ioo e.1 e.2 ⊆ Icc 0 T :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc ((hS e).mp he).1.1 ((hS e).mp he).1.2.2.1)
  have hpair : Set.Pairwise (↑S : Set (ℝ × ℝ))
      (fun e f => Disjoint (Ioo e.1 e.2) (Ioo f.1 f.2)) := by
    intro e he f hf hne
    exact complete_interiors_disjoint ((hS e).mp he).1 ((hS f).mp hf).1 hne
  have hUnion : (⋃ e ∈ S,Ioo e.1 e.2) ⊆ Icc 0 T := by
    intro t ht
    simp only [mem_iUnion] at ht
    obtain ⟨e,he,ht⟩ := ht
    exact hsub e he ht
  have hsumD : (∑ e ∈ S,∫ t in Ioo e.1 e.2,D t) ≤ ∫ t in Icc 0 T,D t := by
    calc
      _ = ∫ t in ⋃ e ∈ S,Ioo e.1 e.2,D t :=
        (integral_biUnion_finset S (fun _ _ => measurableSet_Ioo) hpair
          (fun e he => hD.mono_set (hsub e he))).symm
      _ ≤ _ := setIntegral_mono_set hD (Eventually.of_forall hD0) (Eventually.of_forall hUnion)
  rw [hsum]
  calc
    _ ≤ ENNReal.ofReal (∑ e ∈ S,|I e.2-I e.1|) :=
      ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ e ∈ S, ENNReal.ofReal |I e.2-I e.1| :=
      ENNReal.ofReal_sum_of_nonneg (fun e _ => abs_nonneg _)
    _ ≤ ∑ e ∈ S, (ENNReal.ofReal (∫ t in Ioo e.1 e.2,D t)+W ρ e) :=
      Finset.sum_le_sum (fun e he => hinc ρ hρ e ((hS e).mp he).1 ((hS e).mp he).2)
    _ = (∑ e ∈ S, ENNReal.ofReal (∫ t in Ioo e.1 e.2,D t)) + ∑ e ∈ S,W ρ e :=
      Finset.sum_add_distrib
    _ ≤ ENNReal.ofReal (∫ t in Icc 0 T,D t) + ∑' e,W ρ e := by
      apply add_le_add _ (ENNReal.sum_le_tsum S)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun e he => integral_nonneg hD0)]
      exact ENNReal.ofReal_le_ofReal hsumD

/-- Quantitative suffix coarea assembled in extended nonnegative reals.
The level majorant need only be measurable a.e.; no joint enumeration of
the membership endpoints and the levels is required. -/
theorem suffix_integral_le {r I : ℝ → ℝ} {l T CI Cθ M : ℝ}
    (hl : l ∈ Icc 0 T) (hr : ContDiff ℝ 1 r) (hI : ContinuousOn I (Icc 0 T))
    (hCI : ∀ u ∈ Icc 0 T, |I u| ≤ CI)
    (hθ : ∀ r, 0 ≤ deriv stressTheta r ∧ deriv stressTheta r ≤ Cθ)
    (hM : 0 ≤ M) (V : ℝ → ℝ≥0∞)
    (hV : AEMeasurable V (volume.restrict (Icc (1/2:ℝ) 1)))
    (hbound : ∀ᵐ ρ ∂volume.restrict (Icc (1/2:ℝ) 1),
      ENNReal.ofReal |∑' e : ℝ × ℝ, if CompleteExcursion r T ρ e ∧ l ≤ e.1 then I e.2-I e.1 else 0| ≤
        ENNReal.ofReal M + V ρ) :
    ENNReal.ofReal |∫ u in Icc l T, deriv stressTheta (r u)*deriv r u*I u| ≤
      ENNReal.ofReal (2*Cθ*CI)+ENNReal.ofReal Cθ*(ENNReal.ofReal M+∫⁻ ρ in Icc (1/2:ℝ) 1,V ρ) := by
  let S := Icc (1/2:ℝ) 1
  let μ := volume.restrict S
  let F := fun ρ => ∑' e : ℝ × ℝ, if CompleteExcursion r T ρ e ∧ l ≤ e.1 then I e.2-I e.1 else 0
  let X := ∫ u in Icc l T, deriv stressTheta (r u)*deriv r u*I u
  let Y := ∫ ρ in S, deriv stressTheta ρ * F ρ
  have hCθ0 : 0 ≤ Cθ := (hθ 0).1.trans (hθ 0).2
  have hCI0 : 0 ≤ CI := (abs_nonneg _).trans (hCI 0 ⟨le_rfl,hl.1.trans hl.2⟩)
  have hxy : |X-Y| ≤ 2*Cθ*CI := suffix_pair_level_formula hl hr hI hCI hθ
  have hY : ENNReal.ofReal |Y| ≤ ENNReal.ofReal Cθ*(ENNReal.ofReal M+∫⁻ ρ,V ρ ∂μ) := by
    calc
      _ ≤ ∫⁻ ρ, ENNReal.ofReal |deriv stressTheta ρ * F ρ| ∂μ := by
        simpa only [Y,Real.eNorm_eq_ofReal_abs] using
          (eNorm_integral_le_lintegral_eNorm (μ:=μ) (fun ρ => deriv stressTheta ρ * F ρ))
      _ ≤ ∫⁻ ρ, ENNReal.ofReal Cθ*(ENNReal.ofReal M+V ρ) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hbound] with ρ hρ
        rw [abs_mul,abs_of_nonneg (hθ ρ).1,ENNReal.ofReal_mul (hθ ρ).1]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hθ ρ).2) hρ
      _ = ENNReal.ofReal Cθ*((∫⁻ _ρ,ENNReal.ofReal M ∂μ)+∫⁻ ρ,V ρ ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left' aemeasurable_const]
      _ ≤ _ := by
        have hvol : μ univ ≤ 1 := by
          unfold μ S
          rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
          norm_num
        rw [lintegral_const]
        exact mul_le_mul_of_nonneg_left (add_le_add
          ((mul_le_mul_of_nonneg_left hvol bot_le).trans_eq (mul_one _)) le_rfl) bot_le
  calc
    _ ≤ ENNReal.ofReal (|X-Y|+|Y|) := by
      apply ENNReal.ofReal_le_ofReal
      simpa only [sub_add_cancel] using abs_add_le (X-Y) Y
    _ = ENNReal.ofReal |X-Y|+ENNReal.ofReal |Y| :=
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := add_le_add (ENNReal.ofReal_le_ofReal hxy) hY

end RepulsiveChaos.StressRest
