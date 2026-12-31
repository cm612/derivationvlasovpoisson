module
public import RieszChaos.ProofsB.Mid.MidMutualSmallRows
public import RieszChaos.ProofsB.Cut.SwcMixForceMoment
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs RieszChaos.N2 MeasureTheory Set Metric
open scoped ENNReal

theorem cut_nine_phase_density (D : CutTrial) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N s, s ∈ profileTimeInterval D.T → ∀ z, D.F N s z ≤ M := by
  rcases D.regime with ⟨hF,hb,_⟩|⟨hm,_⟩
  · obtain ⟨C,hC,HC⟩ := density_value_bound_of_baseProfile hb
    exact ⟨C,hC,fun N s hs z => by rw [hF N]; exact HC s hs z⟩
  · obtain ⟨C,hC,HC⟩ := cut_mix_density_decay D hm 0
    exact ⟨C,hC,fun N s hs z => by simpa using (HC N s hs z).2⟩

theorem cut_nine_phase_ball (D : CutTrial) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ N s, s ∈ profileTimeInterval D.T → ∀ a b : ℝ,0<a→0<b→∀ q : Phase,
      (vlasovMeasure (D.F N) s).real {k : Phase | ‖q.1 - k.1‖ ≤ a ∧ ‖q.2 - k.2‖ ≤ b}
        ≤ C*a^3*b^3 := by
  obtain ⟨M,hM,hMbound⟩ := cut_nine_phase_density D
  refine ⟨M*V3^2,by positivity,?_⟩
  intro N s hs a b ha hb q
  let E : Set Phase := closedBall q.1 a ×ˢ closedBall q.2 b
  have hE : MeasurableSet E := measurableSet_closedBall.prod measurableSet_closedBall
  have he : {k : Phase | ‖q.1 - k.1‖ ≤ a ∧ ‖q.2 - k.2‖ ≤ b} = E := by
    ext k
    simp only [E,mem_setOf,mem_prod,mem_closedBall,dist_eq_norm]
    rw [norm_sub_rev q.1 k.1,norm_sub_rev q.2 k.2]
  rw [he,measureReal_def]
  have hvol : (volume : Measure Phase) E=ENNReal.ofReal (V3^2*a^3*b^3) := by
    unfold E
    rw [show (volume : Measure Phase)=(volume : Measure Pos).prod (volume : Measure Pos) from rfl,Measure.prod_prod]
    have h1 := Measure.addHaar_closedBall (volume : Measure Pos) q.1 ha.le
    have h2 := Measure.addHaar_closedBall (volume : Measure Pos) q.2 hb.le
    rw [finrank_euclideanSpace_fin] at h1 h2
    rw [h1,h2,←ofReal_V3,←ENNReal.ofReal_mul (by positivity : 0≤a^3),
      ←ENNReal.ofReal_mul (by positivity : 0≤b^3),←ENNReal.ofReal_mul (by positivity [V3_nonneg] : 0≤a^3*V3)]
    congr 1
    ring
  have hμ : vlasovMeasure (D.F N) s E≤ENNReal.ofReal (M*V3^2*a^3*b^3) := by
    calc vlasovMeasure (D.F N) s E
        = ∫⁻ z in E,ENNReal.ofReal (D.F N s z) := by rw [vlasovMeasure,withDensity_apply _ hE]
      _ ≤ ∫⁻ z in E,ENNReal.ofReal M := lintegral_mono (fun z=>ENNReal.ofReal_le_ofReal (hMbound N s hs z))
      _ = ENNReal.ofReal M*(volume : Measure Phase) E := setLIntegral_const _ _
      _ = ENNReal.ofReal (M*V3^2*a^3*b^3) := by rw [hvol,←ENNReal.ofReal_mul hM]; congr 1; ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hμ

theorem cut_nine_kin (D : CutTrial) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ b : ℝ, 0 < b → ∀ x : Pos,
      (∫⁻ z : Phase, ENNReal.ofReal ‖ind_Kin D.α b (x-position z)‖ ∂vlasovMeasure (D.F N) s) ≤
        ENNReal.ofReal (C*b^(3-D.α)) := by
  rcases D.regime with ⟨hF,hb,_⟩|⟨hm,_⟩
  · obtain ⟨C,hC,H⟩ := inddb_kin_bound D.hα hb
    exact ⟨C,hC,fun N _ s hs => by rw [hF N]; exact H s (profileTimeInterval_subset hs)⟩
  · exact cut_swc_mix_kin_bound D hm

set_option maxHeartbeats 700000 in
theorem cut_nine_small_rows (D : CutTrial) {d : ℝ} (hα2 : D.α ≤ 2) (hd : 0≤d) (hdα : d≤2-D.α) :
    ∃ C₁ C₂ : ℝ,0≤C₁ ∧ 0≤C₂ ∧ ∀ N, 1 ≤ N → ∀ s∈Icc 0 D.T,∀ c B ν : ℝ,0<c→c≤B→B≤1→0<ν→
      let μ := vlasovMeasure (D.F N) s
      ∀ i : Phase,
      (∫⁻ k,ENNReal.ofReal ‖D.χ (‖i.1-k.1‖/c)•rieszKernel D.α (i.1-k.1)‖ ∂μ)≤ENNReal.ofReal (C₁*c^(1+d)) ∧
      (∫⁻ k,ENNReal.ofReal ‖D.χ (‖i.2-k.2‖/ν)•midAnnulusSpace D.α D.χ c B (i.1-k.1)‖ ∂μ)≤
        ENNReal.ofReal (C₂*(shellJ B (c/2):ℝ)*ν^3*B^(1+d)) := by
  obtain ⟨Ci,hCi,Hi⟩ := cut_nine_kin D
  obtain ⟨Cp,hCp,HP⟩ := cut_nine_phase_ball D
  refine ⟨Ci*(2:ℝ)^(3-D.α),Cp*(2:ℝ)^D.α*(2:ℝ)^(3-D.α)*8,by positivity,by positivity,?_⟩
  intro N hn s hs c B ν hc hcB hB1 hν μ i
  have hc1 := hcB.trans hB1
  have hB : 0<B := hc.trans_le hcB
  haveI : IsProbabilityMeasure μ := D.prob N hn s (profileTimeInterval_subset hs)
  constructor
  · refine (lintegral_mono (fun k=>ENNReal.ofReal_le_ofReal (mid_mutual_small_support D.hχ hc hcB hν i k).1)).trans ?_
    refine (Hi N hn s hs (2*c) (by positivity) i.1).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hc.le]
    calc _ = (Ci*(2:ℝ)^(3-D.α))*c^(3-D.α) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hc hc1 (by linarith)) (by positivity)
  · let Y (k : Phase) := ‖i.1-k.1‖
    let W (k : Phase) := ‖i.2-k.2‖
    have hYm : Measurable Y := (measurable_const.sub measurable_fst).norm
    have hWm : Measurable W := (measurable_const.sub measurable_snd).norm
    have hP (a : ℝ) (ha : 0<a) : μ.real {k | Y k≤a ∧ W k≤2*ν}≤Cp*a^3*(2*ν)^3 := by
      exact HP N s (profileTimeInterval_subset hs) a (2*ν) ha (by positivity) i
    have H := mid_slow_force_shell_row Y W hYm hWm (fun k=>norm_nonneg _) D.hα.1 hα2 hc hcB hB1 hν hd hdα hCp hP
    refine (lintegral_mono (fun k=>ENNReal.ofReal_le_ofReal (mid_mutual_small_support D.hχ hc hcB hν i k).2)).trans ?_
    have h0 (k : Phase) : 0≤(if c≤Y k ∧ Y k≤2*B ∧ W k≤2*ν then (Y k)^(-D.α) else 0) := by split_ifs <;> positivity
    rw [←ofReal_integral_eq_lintegral_ofReal H.1 (ae_of_all _ h0)]
    exact ENNReal.ofReal_le_ofReal H.2
end RieszChaos.ProofsB
