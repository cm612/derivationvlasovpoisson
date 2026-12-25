module
public import RepulsiveChaos.Stress.Rest.Crossings
public import RepulsiveChaos.Stress.Rest.Weight

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- At almost every level, the regular crossings form a finite set. The
critical levels and the two endpoint levels are excluded. -/
theorem regular_crossings_ae_finite (r : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hr : ContDiff ℝ 1 r) :
    ∀ᵐ rho : ℝ ∂volume, ∃ X : Finset ℝ, ∀ u, u ∈ X ↔ regularCrossing r T rho u := by
  have hcrit : ∀ᵐ rho : ℝ ∂volume, rho ∉ CriticalValues r T := by
    rw [ae_iff]; simpa only [not_not,setOf_mem_eq] using criticalValues_null r T hr
  have h0 : ∀ᵐ rho : ℝ ∂volume, r 0 ≠ rho := by
    rw [ae_iff]; simp only [not_ne_iff]
    have he : {rho : ℝ | r 0 = rho} = {r 0} := by ext x; simp [eq_comm]
    rw [he,measure_singleton]
  have hT' : ∀ᵐ rho : ℝ ∂volume, r T ≠ rho := by
    rw [ae_iff]; simp only [not_ne_iff]
    have he : {rho : ℝ | r T = rho} = {r T} := by ext x; simp [eq_comm]
    rw [he,measure_singleton]
  filter_upwards [hcrit,h0,hT'] with rho hc hleft hright
  obtain ⟨X,_,_,hX,_,_,_,_,_⟩ := crossing_pairs r hT hr hc hleft hright
  exact ⟨X,hX⟩

/-- Conversion of positive coarea to real integrals, including integrability
of the real crossing sum. -/
theorem positive_crossing_coarea {r : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hr : ContDiff ℝ 1 r)
    (q : ℝ → ℝ) (hq : Measurable q) (hq0 : ∀ u, 0 ≤ q u)
    (hI : IntegrableOn (fun u => q u * |deriv r u|) (Ioo 0 T) volume) :
    Integrable (fun rho => ∑' u : ℝ, if regularCrossing r T rho u then q u else 0) ∧
    (∫ u in Ioo 0 T,q u * |deriv r u|) =
      ∫ rho, ∑' u : ℝ, if regularCrossing r T rho u then q u else 0 := by
  classical
  let w := fun u => ENNReal.ofReal (q u)
  let E := crossingWeight r T w
  let R := fun rho => ∑' u : ℝ, if regularCrossing r T rho u then q u else 0
  have hw : Measurable w := ENNReal.measurable_ofReal.comp hq
  obtain ⟨hE,heq⟩ := level_coarea r hT hr w hw
  have hcost : (∫⁻ rho,E rho) = ENNReal.ofReal (∫ u in Ioo 0 T,q u * |deriv r u|) := by
    rw [heq,ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun u => mul_nonneg (hq0 u) (abs_nonneg _)))]
    apply lintegral_congr
    intro u
    exact (ENNReal.ofReal_mul (hq0 u)).symm
  have hfin : (∫⁻ rho,E rho) ≠ ⊤ := by rw [hcost]; exact ENNReal.ofReal_ne_top
  have hRealI := integrable_toReal_of_lintegral_ne_top hE hfin
  have hR : (fun rho => (E rho).toReal) =ᵐ[volume] R := by
    filter_upwards [regular_crossings_ae_finite r hT hr] with rho hX
    obtain ⟨X,hX⟩ := hX
    have hsumR : R rho = ∑ u ∈ X,q u := by
      unfold R
      rw [tsum_eq_sum (s:=X)]
      · apply Finset.sum_congr rfl
        intro u hu; rw [if_pos ((hX u).mp hu)]
      · intro u hu
        exact if_neg (fun h => hu ((hX u).mpr h))
    have hsumE : E rho = ENNReal.ofReal (∑ u ∈ X,q u) := by
      unfold E crossingWeight
      rw [tsum_eq_sum (s:=X),ENNReal.ofReal_sum_of_nonneg (fun u _ => hq0 u)]
      · apply Finset.sum_congr rfl
        intro u hu
        rw [if_pos ((hX u).mp hu)]
      · intro u hu
        exact if_neg (fun h => hu ((hX u).mpr h))
    rw [hsumE,hsumR,ENNReal.toReal_ofReal (Finset.sum_nonneg fun u _ => hq0 u)]
  refine ⟨hRealI.congr hR,?_⟩
  rw [← integral_congr_ae hR,integral_toReal hE (ae_lt_top' hE hfin),hcost,ENNReal.toReal_ofReal]
  exact integral_nonneg fun u => mul_nonneg (hq0 u) (abs_nonneg _)

/-- Signed real coarea with an integrable absolute weight. -/
theorem signed_crossing_coarea {r : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hr : ContDiff ℝ 1 r)
    (q : ℝ → ℝ) (hq : Measurable q)
    (hIp : IntegrableOn (fun u => max 0 (q u) * |deriv r u|) (Ioo 0 T) volume)
    (hIm : IntegrableOn (fun u => max 0 (-q u) * |deriv r u|) (Ioo 0 T) volume) :
    Integrable (fun rho => ∑' u : ℝ, if regularCrossing r T rho u then q u else 0) ∧
    (∫ u in Ioo 0 T,q u * |deriv r u|) =
      ∫ rho, ∑' u : ℝ, if regularCrossing r T rho u then q u else 0 := by
  classical
  let qp := fun u => max 0 (q u)
  let qm := fun u => max 0 (-q u)
  obtain ⟨hP,hPeq⟩ := positive_crossing_coarea hT hr qp (measurable_const.max hq)
    (fun _ => le_max_left _ _) hIp
  obtain ⟨hN,hNeq⟩ := positive_crossing_coarea hT hr qm (measurable_const.max hq.neg)
    (fun _ => le_max_left _ _) hIm
  let Rp := fun rho => ∑' u : ℝ, if regularCrossing r T rho u then qp u else 0
  let Rm := fun rho => ∑' u : ℝ, if regularCrossing r T rho u then qm u else 0
  let R := fun rho => ∑' u : ℝ, if regularCrossing r T rho u then q u else 0
  have hqeq (u : ℝ) : qp u-qm u = q u := by
    unfold qp qm
    rcases le_or_gt 0 (q u) with hu|hu
    · rw [max_eq_right hu,max_eq_left (by linarith : -q u ≤ 0),sub_zero]
    · rw [max_eq_left hu.le,max_eq_right (by linarith : 0 ≤ -q u)]
      ring
  have heq : (fun rho => Rp rho-Rm rho) =ᵐ[volume] R := by
    filter_upwards [regular_crossings_ae_finite r hT hr] with rho hrho
    obtain ⟨X,hX⟩ := hrho
    have hall (Q : ℝ → ℝ) : (∑' u : ℝ, if regularCrossing r T rho u then Q u else 0) =
        ∑ u ∈ X,Q u := by
      rw [tsum_eq_sum (s:=X)]
      · apply Finset.sum_congr rfl
        intro u hu; rw [if_pos ((hX u).mp hu)]
      · intro u hu; exact if_neg (fun h => hu ((hX u).mpr h))
    unfold Rp Rm R
    rw [hall qp,hall qm,hall q,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => hqeq u
  refine ⟨(hP.sub hN).congr heq,?_⟩
  have hleft : (fun u => q u * |deriv r u|) =
      (fun u => qp u*|deriv r u|-qm u*|deriv r u|) := by
    funext u
    rw [← sub_mul,hqeq]
  rw [hleft,integral_sub hIp hIm,hPeq,hNeq,← integral_sub hP hN]
  exact integral_congr_ae heq

/-- B2. Signed weighted coarea, using a continuous clamped extension for the
time weight. Integrability is supplied by compactness, not by a global bound
on the original weight outside its interval. -/
theorem signed_level_coarea_integrable {r : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hr : ContDiff ℝ 1 r) {I g : ℝ → ℝ}
    (hI : ContinuousOn I (Icc 0 T)) (hg : Continuous g) (hsupp : ∀ ρ, ρ ∉ Icc (1 / 2 : ℝ) 1 → g ρ = 0) :
    Integrable (fun ρ => g ρ * ∑' t : ℝ, if regularCrossing r T ρ t then
      (if 0 < deriv r t then (1:ℝ) else -1)*I t else 0) ∧
    (∫ t in Ioo 0 T, g (r t) * deriv r t * I t) =
      ∫ ρ, g ρ * ∑' t : ℝ, if regularCrossing r T ρ t then
        (if 0 < deriv r t then (1 : ℝ) else -1) * I t else 0 := by
  classical
  let K := restClamp T
  let J := fun t => g (r t)*I (K t)
  let sg := fun t => if 0 < deriv r t then (1:ℝ) else -1
  let q := fun t => sg t * J t
  have hJ : Continuous J := (hg.comp hr.continuous).mul
    (hI.comp_continuous (restClamp_cont _) (restClamp_mem hT))
  have hdr : Continuous (deriv r) := (contDiff_one_iff_deriv.mp hr).2
  have hsg : Measurable sg := Measurable.ite (measurableSet_lt measurable_const hdr.measurable)
    measurable_const measurable_const
  have hq : Measurable q := hsg.mul hJ.measurable
  have hb (u : ℝ) : |q u| = |J u| := by
    unfold q sg
    split <;> simp
  have hdom : IntegrableOn (fun u => |J u| * |deriv r u|) (Ioo 0 T) volume :=
    ((hJ.abs.mul hdr.abs).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hIp : IntegrableOn (fun u => max 0 (q u) * |deriv r u|) (Ioo 0 T) volume := by
    refine hdom.mono' ?_ (Eventually.of_forall fun u => ?_)
    · exact ((measurable_const.max hq).mul hdr.abs.measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (le_max_left _ _) (abs_nonneg _))]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [← hb u]
      exact max_le (abs_nonneg _) (le_abs_self _)
  have hIm : IntegrableOn (fun u => max 0 (-q u) * |deriv r u|) (Ioo 0 T) volume := by
    refine hdom.mono' ?_ (Eventually.of_forall fun u => ?_)
    · exact ((measurable_const.max hq.neg).mul hdr.abs.measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (le_max_left _ _) (abs_nonneg _))]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [← hb u]
      exact max_le (abs_nonneg _) (neg_le_abs _)
  obtain ⟨hInt,h⟩ := signed_crossing_coarea hT hr q hq hIp hIm
  have hleft (t : ℝ) (ht : t ∈ Ioo 0 T) : g (r t)*deriv r t*I t = q t * |deriv r t| := by
    have he : K t = t := restClamp_eq (Ioo_subset_Icc_self ht)
    unfold q sg J
    rw [he]
    split
    · rw [abs_of_pos ‹0 < deriv r t›]; ring
    · rw [abs_of_nonpos (le_of_not_gt ‹¬0 < deriv r t›)]; ring
  have hright (rho : ℝ) :
      (∑' t : ℝ, if regularCrossing r T rho t then q t else 0) =
        g rho * ∑' t : ℝ, if regularCrossing r T rho t then
        (if 0 < deriv r t then (1:ℝ) else -1)*I t else 0 := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro t
    by_cases ht : regularCrossing r T rho t
    · have he : K t = t := restClamp_eq (Ioo_subset_Icc_self ht.1)
      rw [if_pos ht,if_pos ht]
      unfold q J sg
      rw [he,ht.2.1]
      ring
    · rw [if_neg ht,if_neg ht,mul_zero]
  refine ⟨hInt.congr (Eventually.of_forall hright),?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hleft,h]
  exact integral_congr_ae (Eventually.of_forall hright)

theorem signed_level_coarea {r : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hr : ContDiff ℝ 1 r) {I g : ℝ → ℝ}
    (hI : ContinuousOn I (Icc 0 T)) (hg : Continuous g) (hsupp : ∀ ρ, ρ ∉ Icc (1 / 2 : ℝ) 1 → g ρ = 0) :
    (∫ t in Ioo 0 T, g (r t) * deriv r t * I t) =
      ∫ ρ, g ρ * ∑' t : ℝ, if regularCrossing r T ρ t then
        (if 0 < deriv r t then (1 : ℝ) else -1) * I t else 0 :=
  (signed_level_coarea_integrable hT hr hI hg hsupp).2

end RepulsiveChaos.StressRest
