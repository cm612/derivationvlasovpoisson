module
public import RepulsiveChaos.Fast.Metric.Energy
public import RepulsiveChaos.Stress.Chord.Calculus

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical Topology

theorem convex_comp_hasDerivAt {d : ℕ} {φ : Space d → ℝ} {Z : ℝ → Space d} {Z' : Space d} {t : ℝ}
    (hZ : HasDerivAt Z Z' t) (hφZ : DifferentiableAt ℝ (fun u => φ (Z u)) t) {ζ : Space d}
    (hζ : ζ ∈ supportSlopes φ (Z t)) :
    HasDerivAt (fun u => φ (Z u)) (inner ℝ ζ Z') t := by
  have hlin : HasDerivAt (fun u => inner ℝ ζ (Z u)) (inner ℝ ζ Z') t :=
    (innerSL ℝ ζ).hasFDerivAt.comp_hasDerivAt t hZ
  have hdiff := hφZ.hasDerivAt.sub hlin
  have hmin : IsLocalMin (fun u => φ (Z u)-inner ℝ ζ (Z u)) t := by
    apply IsMinOn.isLocalMin (s:=univ) _ (by simp)
    intro u _
    have hh := hζ (Z u)
    rw [inner_sub_right] at hh
    change φ (Z t)-inner ℝ ζ (Z t) ≤ φ (Z u)-inner ℝ ζ (Z u)
    linarith only [hh]
  have hzero := hmin.hasDerivAt_eq_zero hdiff
  rw [sub_eq_zero] at hzero
  have hh := hφZ.hasDerivAt
  rwa [hzero] at hh

theorem curve_ae_differentiable {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ) {T : ℝ}
    (hT : 0 ≤ T) {Z Z' : ℝ → Space d} (hZ' : IntegrableOn Z' (Icc 0 T))
    (hZ : ∀ t ∈ Icc 0 T, Z t = Z 0 + ∫ s in Icc 0 t, Z' s) :
    AbsolutelyContinuousOnInterval Z 0 T ∧
    AbsolutelyContinuousOnInterval (fun u => φ (Z u)) 0 T ∧
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      HasDerivAt Z (Z' t) t ∧ DifferentiableAt ℝ (fun u => φ (Z u)) t := by
  have hint : IntervalIntegrable Z' volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hZ'
  have hrep (t : ℝ) (ht : t ∈ Icc 0 T) : Z t = Z 0+∫ s in 0..t, Z' s := by
    rw [hZ t ht,intervalIntegral.integral_of_le ht.1,integral_Icc_eq_integral_Ioc]
  have hAC := StressChord.ac_of_integral_repr hT hint hrep
  have hφAC := hφ.2.comp_absolutelyContinuousOnInterval hAC
  refine ⟨hAC,hφAC,?_⟩
  have hder := StressChord.hasDerivAt_ae_of_integral_repr hint hrep
  have hφder := hφAC.ae_differentiableAt
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=T)),
    ae_restrict_of_ae hder,ae_restrict_of_ae hφder] with t ht h1 h2
  exact ⟨h1 ht,h2 (by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self ht)⟩

theorem gapMetric_deriv_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {φ : Space d → ℝ}, ConvexLip φ → ∀ (center : Space d) {R κ : ℝ}, 0 < κ → κ ≤ R →
      ∀ (Z : ℝ → Space d) (Z' : Space d) (t : ℝ), HasDerivAt Z Z' t →
        DifferentiableAt ℝ (fun u => φ (Z u)) t → Z t ∈ Metric.closedBall center R →
        ∀ ξ ∈ Metric.closedBall (0:Space d) 1,
          DifferentiableAt ℝ (fun u => gapMetric φ center ξ (Z u) R κ) t ∧
          |deriv (fun u => gapMetric φ center ξ (Z u) R κ) t|^2 ≤
            C*metricEnergy φ center R κ (Z t) Z' := by
  obtain ⟨c,hc,henergy⟩ := energy_ge_slope_gap hd
  refine ⟨(4*c)⁻¹,by positivity,?_⟩
  intro φ hφ center R κ hκ hκR Z Z' t hZ hφZ hz ξ hξ
  obtain ⟨ζ,hζ⟩ := (supportSlopes_compact hφ (Z t)).1
  have hφd := convex_comp_hasDerivAt hZ hφZ hζ
  have hlin : HasDerivAt (fun u => inner ℝ ξ (Z u)) (inner ℝ ξ Z') t :=
    (innerSL ℝ ξ).hasFDerivAt.comp_hasDerivAt t hZ
  let D := κ+supportGap φ center ξ (Z t) R
  have hD : 0 < D := add_pos_of_pos_of_nonneg hκ
    ((supportGap_facts hφ center (hκ.trans_le hκR).le hz).1 ξ hξ).1
  have hd' : HasDerivAt (fun u => κ+supportGap φ center ξ (Z u) R) (inner ℝ (ζ-ξ) Z') t := by
    unfold supportGap
    rw [inner_sub_left]
    exact ((hφd.add_const _).sub hlin).const_add κ
  have hs := hd'.sqrt hD.ne'
  refine ⟨hs.differentiableAt,?_⟩
  have he := henergy hφ center hκ hκR hz Z' ξ hξ ζ hζ
  have he' : c*(inner ℝ (ζ-ξ) Z')^2 ≤ D*metricEnergy φ center R κ (Z t) Z' := by
    rw [inner_sub_left] at he ⊢
    nlinarith only [he]
  change |deriv (fun u => Real.sqrt (κ+supportGap φ center ξ (Z u) R)) t|^2 ≤ _
  rw [hs.deriv,sq_abs,div_pow]
  have hh : (2*Real.sqrt D)^2 = 4*D := by rw [mul_pow,Real.sq_sqrt hD.le]; ring
  rw [hh]
  apply (div_le_iff₀ (by positivity : 0 < 4*D)).2
  have hcc : 0 < 4*c := by positivity
  calc
    _ ≤ D*metricEnergy φ center R κ (Z t) Z'/c :=
      (le_div_iff₀ hc).2 (by simpa only [mul_comm] using he')
    _ = _ := by field_simp

set_option maxHeartbeats 500000 in
theorem gapMetric_ac {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ) (center : Space d)
    {R κ : ℝ} (hκ : 0 < κ) {T : ℝ} (hT : 0 ≤ T) {Z : ℝ → Space d}
    (hZ : AbsolutelyContinuousOnInterval Z 0 T)
    (hball : ∀ t ∈ Icc 0 T, Z t ∈ Metric.closedBall center R) {ξ : Space d}
    (hξ : ξ ∈ Metric.closedBall (0:Space d) 1) :
    AbsolutelyContinuousOnInterval (fun u => gapMetric φ center ξ (Z u) R κ) 0 T := by
  have hR : 0 ≤ R := (dist_nonneg : 0 ≤ dist (Z 0) center).trans (hball 0 ⟨le_rfl,hT⟩)
  have hφAC : AbsolutelyContinuousOnInterval (fun t => φ (Z t)) 0 T :=
    hφ.2.comp_absolutelyContinuousOnInterval hZ
  have hinner : AbsolutelyContinuousOnInterval (fun t => inner ℝ ξ (Z t)) 0 T :=
    (innerSL ℝ ξ).lipschitz.comp_absolutelyContinuousOnInterval hZ
  let g (t : ℝ) := κ+supportGap φ center ξ (Z t) R
  have hg : AbsolutelyContinuousOnInterval g 0 T := by
    unfold g supportGap
    have h₁ : AbsolutelyContinuousOnInterval (fun _ : ℝ => κ) 0 T := by
      simp [AbsolutelyContinuousOnInterval]
      exact tendsto_const_nhds
    have h₂ : AbsolutelyContinuousOnInterval (fun _ : ℝ => supportingCost φ center ξ R) 0 T := by
      simp [AbsolutelyContinuousOnInterval]
      exact tendsto_const_nhds
    exact (h₁.fun_add ((hφAC.fun_add h₂).fun_sub hinner))
  have hpos (t : ℝ) (ht : t ∈ Icc 0 T) : g t ∈ Ioi 0 :=
    add_pos_of_pos_of_nonneg hκ ((supportGap_facts hφ center hR (hball t ht)).1 ξ hξ).1
  have hsqrt : ContDiffOn ℝ 1 Real.sqrt (Ioi 0) := by
    exact contDiffOn_id.sqrt (fun x hx => (show 0 < x from hx).ne')
  exact StressChord.ac_comp_contDiffOn isOpen_Ioi hsqrt hT hg hpos

end RepulsiveChaos
