module
public import RieszChaos.ProofsB.Cut.SymLogOne
public import RieszChaos.ProofsB.Mid.MidN3Final
public import RieszChaos.ProofsB.Cut.SymCenteredBounds

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set MeasureTheory
open scoped ENNReal NNReal Interval

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 780000 in
theorem cut_sym_N2_A_bounds {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hdα : α≤2-d) (hd : 0≤d) (h : cut_sym_profile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C : ℝ,0<L₀ ∧ 0≤C ∧ ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤L₀→L≤1→
      ∀ c B ν : ℝ,0<c→c≤B→2*B≤1→0<ν→ν≤1→
      let A := n2A α f χ B c ν L s Φ
      Measurable (Function.uncurry A) ∧
      (∀ z z',‖A z z'‖≤C*c^(-1+d)/ν) ∧
      (∀ x y v v' b : Pos,‖A (x,v') (y,v'+b)-A (x,v) (y,v+b)‖≤
        C*(L+L^3*c^(-2+d)/ν)*‖v'-v‖) := by
  obtain ⟨M,hM,HM⟩ := mid_N2_raw_row_uniform hα hdα hd h.toBaseProfile hframe hχ
  obtain ⟨L₀,C,hL₀,hC,H⟩ := cut_sym_centered_impulse_bounds hα hdα hM h hframe hχ
  refine ⟨L₀,C,hL₀,hC,?_⟩
  intro s hs L hL hLL₀ hL1 c B ν hc hB h2B hν hν1 A
  have hB0 : 0<B := hc.trans_le hB
  have hc1 : c≤1 := by linarith
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  have hr (r : ℝ) (hr : r∈Icc s (s+L)) : r∈profileTimeInterval T :=
    ⟨by linarith [hs.1,hr.1],by linarith [hs.2,hr.2]⟩
  have hEq (r : ℝ) (hr' : r∈profileTimeInterval T) (z q : Phase) :
      rawKernel α χ B c ν Φ r r z q=midAnnulusRaw α χ c B ν z q := by
    rw [mid_N2_raw_eq,hframe.characteristics.identity r hr' z,hframe.characteristics.identity r hr' q]
  have hI (r : ℝ) (hr' : r∈Icc s (s+L)) (z : Phase) :
      Integrable (fun q=>f r q*‖midAnnulusRaw α χ c B ν z q‖) volume := by
    haveI : IsProbabilityMeasure (vlasovMeasure f r) := h.toBaseProfile.isProbabilityMeasure_vlasovMeasure hframe (hr r hr')
    have H := (N2.integrable_rawKernel_row hframe (hr r hr') (hr r hr') hχ hB0 hc hν hB (by linarith : 0<α) z).norm
    have HH := (densityPackage_vlasov_integrable_iff h.toBaseProfile.toC2 (hr r hr')
      (fun q=>‖rawKernel α χ B c ν Φ r r z q‖)).mp H
    simpa only [smul_eq_mul,hEq r (hr r hr')] using HH
  have hRows (r : ℝ) (hr' : r∈Icc s (s+L)) (z : Phase) :
      ∫ q,f r q*‖midAnnulusRaw α χ c B ν z q‖≤M := by
    have H := HM r (hr r hr') r (hr r hr') B c ν hc hB h2B hν z
    rw [densityPackage_vlasov_integral h.toBaseProfile.toC2 (hr r hr')] at H
    simp only [smul_eq_mul,hEq r (hr r hr')] at H
    refine H.trans (mul_le_of_le_one_right hM ?_)
    exact Real.rpow_le_one (by positivity) (by linarith) (by linarith)
  have hw : Continuous (fun u : ℝ=>1-u/L) := continuous_const.sub (continuous_id.div_const L)
  have hwb (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    have hh₀ : 0≤u/L := div_nonneg hu.1 hL.le
    have hh₁ : u/L≤1 := (div_le_one hL).2 hu.2
    rw [abs_of_nonneg (by linarith)]
    linarith
  obtain ⟨HV,HL⟩ := H s hs' L hL hLL₀ (by linarith [hs.2]) c B ν hc hB hc1 hν hν1 hI hRows
    (fun u=>1-u/L) hw hwb (fun z=>mid_N2_mean_time_integrable hα h.toBaseProfile hframe hs hL.le hL1 hχ hc hB hν _ hw hwb z)
  refine ⟨mid_N2_A_measurable hframe hs hL.le hL1 hχ hc hB0 hν,?_,?_⟩
  · intro z z'
    change ‖n2A α f χ B c ν L s Φ z z'‖≤_
    rw [mid_N2_A_eq hα h.toBaseProfile hframe hs hL hL1 hχ hc hB hν]
    exact HV z z'
  · intro x y v v' b
    change ‖n2A α f χ B c ν L s Φ (x,v') (y,v'+b)-n2A α f χ B c ν L s Φ (x,v) (y,v+b)‖≤_
    rw [mid_N2_A_eq hα h.toBaseProfile hframe hs hL hL1 hχ hc hB hν,
      mid_N2_A_eq hα h.toBaseProfile hframe hs hL hL1 hχ hc hB hν]
    exact HL x y v v' b

end RieszChaos.ProofsB
