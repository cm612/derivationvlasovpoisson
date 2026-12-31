module

public import RieszChaos.ProofsB.Cut.OuterAnnulusPoint
public import RieszChaos.ProofsB.ShgL2Core

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 520000 in
/-- The late annulus satisfies the same independent two-visit occupation
bound for both the averaged shell and its triangular primitive. -/
theorem cut_outer_annulus_l2 {α T d : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hα₂ : α ≤ 2) (hf : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) (hd : 0 ≤ d) (hdα : d ≤ 2-α) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ a r h s : ℝ, 0 < a → a ≤ r → r ≤ 2*a →
      r ≤ h → h ≤ h₀ → s ∈ Icc 0 T → ∀ β : ℝ → ℝ,
      (∀ u ∈ Ioc 0 h, |β u| ≤ 1) → ∀ z : Phase,
      let Q (w : Phase) := ∫ u in (0:ℝ)..h,
        β u*bKernel (cut_annulus_pair α χ a r f) (micClamp T (s+u))
          (Φ (micClamp T (s+u)) s z) (Φ (micClamp T (s+u)) s w)
      (∫⁻ w, ENNReal.ofReal ((Q w)^2) ∂vlasovMeasure f s) ≤ ENNReal.ofReal (C^2*h*r^(2*d)) := by
  obtain ⟨Cv,hCv,u₀,hu₀,hu₀₁,hvis⟩ := shl_visit_bound2 hf hΦ
  obtain ⟨C1,hC1,H1⟩ := shl_one_radius_bound hf hΦ
  obtain ⟨K,hK,HK⟩ := cut_outer_annulus_point hα hα₂ hf hχ
  refine ⟨u₀,hu₀,10*(K*(2:ℝ)^α+K)*(1+(C1+Cv)),by positivity,?_⟩
  intro a r h s ha har hra hrh hh hs β hβ z Q
  have hr : 0 < r := ha.trans_le har
  have hh₁ : h ≤ 1 := hh.trans hu₀₁
  let F (u : ℝ) (x w : Phase) := β u*bKernel (cut_annulus_pair α χ a r f) (micClamp T (s+u))
    (Φ (micClamp T (s+u)) s x) (Φ (micClamp T (s+u)) s w)
  have hF (u : ℝ) (hu : u ∈ Ioc 0 h) (x w : Phase) :
      |F u x w| ≤ K*(2:ℝ)^α*r^(-α)*
        (shgVis T Φ s r x u).indicator (fun _ => (1:ℝ)) w + K*r^(3-α) := by
    let t := micClamp T (s+u)
    let p := Φ t s x
    let q := Φ t s w
    have hp := (HK a r ha har hra t (micClamp_mem hf.hT _) p q).1
    have ht : 0 ≤ K*r^(-α) := by positivity
    have hlarge : K*r^(-α) ≤ K*(2:ℝ)^α*r^(-α) := by
      have hpow := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (zero_le_one.trans hα.one_lt.le)
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hK) (Real.rpow_nonneg hr.le (-α))
    change |β u*bKernel (cut_annulus_pair α χ a r f) t p q| ≤ _
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (hβ u hu)).trans
    rw [← Real.norm_eq_abs]
    apply hp.trans
    have he : (if ‖position p-position q‖ ≤ 2*r then (1:ℝ) else 0) =
        (shgVis T Φ s r x u).indicator (fun _ => (1:ℝ)) w := by
      by_cases hv : w ∈ shgVis T Φ s r x u
      · rw [ite_eq_left (show ‖position p-position q‖ ≤ 2*r from hv),indicator_of_mem hv]
      · rw [ite_eq_right (show ¬ ‖position p-position q‖ ≤ 2*r from hv),indicator_of_notMem hv]
    rw [he]
    exact add_le_add (mul_le_mul_of_nonneg_right hlarge
      (indicator_nonneg (fun _ _ => zero_le_one) _)) le_rfl
  have hL := shg_L2_core (zero_lt_one.trans hα.one_lt) hf.hT hf hΦ hK hC1 hCv H1 hvis
    hu₀₁ hd hdα hs hr (hrh.trans hh₁) (hr.le.trans hrh) hh₁ hh F hF z
  exact hL

end RieszChaos.ProofsB
