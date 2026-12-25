module
public import RieszChaos.ProofsB.Mid.MidMutualSoftSplit
public import RieszChaos.ProofsB.Mid.MidSlowForceShellRow
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs RieszChaos.N2 MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
/-- True soft inner and discarded slow mutual forces have first row
costs c^(1+d) and (dyadic count) B^(1+d)ν³. -/
theorem mid_mutual_small_rows {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdα : d≤2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C₁ C₂ : ℝ,0≤C₁ ∧ 0≤C₂ ∧ ∀ s∈profileTimeInterval T,∀ c B ν : ℝ,0<c→c≤B→B≤1→0<ν→
      let μ := vlasovMeasure f s
      ∀ i : Phase,
      (∫⁻ k,ENNReal.ofReal ‖χ (‖i.1-k.1‖/c)•rieszKernel α (i.1-k.1)‖ ∂μ)≤ENNReal.ofReal (C₁*c^(1+d)) ∧
      (∫⁻ k,ENNReal.ofReal ‖χ (‖i.2-k.2‖/ν)•midAnnulusSpace α χ c B (i.1-k.1)‖ ∂μ)≤
        ENNReal.ofReal (C₂*(shellJ B (c/2):ℝ)*ν^3*B^(1+d)) := by
  obtain ⟨Ci,hCi,Hi⟩ := inddb_kin_bound hα hb
  obtain ⟨Cp,hCp,HP⟩ := mid_phase_visit hb hframe
  refine ⟨Ci*(2:ℝ)^(3-α),Cp*(2:ℝ)^α*(2:ℝ)^(3-α)*8,by positivity,by positivity,?_⟩
  intro s hs c B ν hc hcB hB1 hν μ i
  have hc1 := hcB.trans hB1
  have hB : 0<B := hc.trans_le hcB
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs
  constructor
  · refine (lintegral_mono (fun k=>ENNReal.ofReal_le_ofReal (mid_mutual_small_support hχ hc hcB hν i k).1)).trans ?_
    refine (Hi s hs (2*c) (by positivity) i.1).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hc.le]
    calc _ = (Ci*(2:ℝ)^(3-α))*c^(3-α) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hc hc1 (by linarith)) (by positivity)
  · let Y (k : Phase) := ‖i.1-k.1‖
    let W (k : Phase) := ‖i.2-k.2‖
    have hYm : Measurable Y := (measurable_const.sub measurable_fst).norm
    have hWm : Measurable W := (measurable_const.sub measurable_snd).norm
    have hP (a : ℝ) (ha : 0<a) : μ.real {k | Y k≤a ∧ W k≤2*ν}≤Cp*a^3*(2*ν)^3 := by
      have H := HP s hs s hs a (2*ν) ha (by positivity) i
      unfold relPos relVel at H
      simp_rw [hframe.characteristics.identity s hs] at H
      have he : {k : Phase | Y k≤a ∧ W k≤2*ν}={k : Phase | ‖position k-position i‖≤a ∧ ‖velocity k-velocity i‖≤2*ν} := by
        ext k
        simp only [Y,W,position,velocity,mem_setOf]
        rw [norm_sub_rev i.1 k.1,norm_sub_rev i.2 k.2]
      rwa [he]
    have H := mid_slow_force_shell_row Y W hYm hWm (fun k=>norm_nonneg _) hα.1 hα2 hc hcB hB1 hν hd hdα hCp hP
    refine (lintegral_mono (fun k=>ENNReal.ofReal_le_ofReal (mid_mutual_small_support hχ hc hcB hν i k).2)).trans ?_
    have h0 (k : Phase) : 0≤(if c≤Y k ∧ Y k≤2*B ∧ W k≤2*ν then (Y k)^(-α) else 0) := by split_ifs <;> positivity
    rw [←ofReal_integral_eq_lintegral_ofReal H.1 (ae_of_all _ h0)]
    exact ENNReal.ofReal_le_ofReal H.2
end RieszChaos.ProofsB
