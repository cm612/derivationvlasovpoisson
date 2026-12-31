module
public import RieszChaos.ProofsB.Cut.MixJetWeightedVisit
public import RieszChaos.ProofsB.Cut.MixJetCanonical
public import RieszChaos.ProofsB.Cut.SwcMixField
public import RieszChaos.ProofsB.N2.N2TimePair
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 650000 in
theorem cut_DA_weighted_visit (V : CutTrial)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F) (hαl : 3/2 < V.α) (hα2 : V.α ≤ 2) :
    ∃ C ≥ 0, ∃ L₀ > 0, L₀ ≤ 1 ∧
      ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 V.T, ∀ L : ℝ, 0 < L → L ≤ L₀ →
      ∀ a u : ℝ, 0 < a → a ≤ 2*L → u ∈ Icc 0 L → ∀ ζ : Pos, ∀ p : Phase,
      (∫ z, ({z : Phase | ‖relPos V.flow.Φ (s+u) s z p‖ ≤ a}).indicator
        (fun z => ‖rieszKernel V.α (ζ-position z)‖) z ∂vlasovMeasure (V.F N) s)
        ≤ C*a^3*(max a u)^(-V.α) := by
  obtain ⟨L₀,hL₀,C,hC,H⟩ := cut_mix_weighted_visits V hm hα2
    (cut_mix_canonical_measure_preserving V hm) (d := 2-V.α) (by linarith) le_rfl (by linarith)
  obtain ⟨K,hK,HK⟩ := cut_swc_mix_kernel_row V hm
  refine ⟨C*(2:ℝ)^V.α,by positivity,min L₀ 1,lt_min hL₀ zero_lt_one,min_le_right _ _,?_⟩
  intro N hN s hs L hL hLL a u ha haL hu ζ p
  let μ := vlasovMeasure (V.F N) s
  let E := {z : Phase | ‖relPos V.flow.Φ (s+u) s z p‖ ≤ a}
  let G (z : Phase) := ‖rieszKernel V.α (ζ-position z)‖
  let S := {z : Phase | ‖position (V.flow.Φ (s+u) s p)-position (V.flow.Φ (s+u) s z)‖ ≤ 2*(a/2)}
  have hE : E = S := by
    ext z
    simp only [E,S,mem_setOf_eq,relPos,norm_sub_rev (position (V.flow.Φ (s+u) s p))]
    rw [show 2 * (a/2)=a by ring]
  have hnorm (z : Phase) : ‖rieszKernel V.α (position z-ζ)‖ = G z := by
    unfold G
    rw [show position z-ζ=-(ζ-position z) by abel,pr_norm_riesz_neg]
  have H' := H N hN (a/2) L s u (by positivity) (by linarith)
    hL (hLL.trans (min_le_left _ _)) hs hu.1 hu.2 ζ p
  change (∫⁻ z, ENNReal.ofReal (S.indicator (fun z => ‖rieszKernel V.α (position z-ζ)‖) z) ∂μ) ≤ _ at H'
  simp only [hnorm,←hE,show (-2+(2-V.α):ℝ) = -V.α by ring] at H'
  have hL1 := hLL.trans (min_le_right _ _)
  have ht : s+u ∈ profileTimeInterval V.T := ⟨by linarith [hs.1,hu.1],by linarith [hs.2, hu.2]⟩
  have hEm : MeasurableSet E := (continuous_norm.comp ((continuous_fst.comp
    (flow_two_time_continuous V.frame (profileTimeInterval_subset hs) ht)).sub continuous_const)).measurable measurableSet_Iic
  have hGm : Measurable G := ((pr_rieszKernel_measurable V.α).comp
    (measurable_const.sub (measurable_fst : Measurable (position : Phase → Pos)))).norm
  have hGI : Integrable G μ := by
    refine ⟨hGm.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simp only [G,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (norm_nonneg _)]
    exact (HK N hN s hs ζ).trans_lt ENNReal.ofReal_lt_top
  have hG0 : ∀ z, 0 ≤ E.indicator G z := fun z => indicator_nonneg (fun _ _ => norm_nonneg _) z
  have hm : 0 < max a u := ha.trans_le (le_max_left _ _)
  have hau : 0 < a/2+u := by linarith [hu.1]
  have hn0 : 0 ≤ C*(a/2)^3*(a/2+u)^(-V.α) := by positivity
  have hh := ENNReal.toReal_le_of_le_ofReal hn0 H'
  rw [← ofReal_integral_eq_lintegral_ofReal (hGI.indicator hEm) (ae_of_all _ hG0),
    ENNReal.toReal_ofReal (integral_nonneg hG0)] at hh
  refine hh.trans ?_
  have hMax : max a u/2 ≤ a/2+u := by
    rw [div_le_iff₀ (by norm_num : 0 < (2:ℝ)),max_le_iff]
    constructor <;> linarith [hu.1]
  calc
    C*(a/2)^3*(a/2+u)^(-V.α)
        ≤ C*a^3*(max a u/2)^(-V.α) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) 3) hC)
        (Real.rpow_le_rpow_of_nonpos (by positivity [hm]) hMax (by linarith)) (by positivity) (by positivity)
    _ = C*(2:ℝ)^V.α*a^3*(max a u)^(-V.α) := by
      rw [Real.div_rpow (ha.le.trans (le_max_left _ _)) (by norm_num : 0 ≤ (2:ℝ)),
        Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)),div_inv_eq_mul]
      ring

end RieszChaos.ProofsB
