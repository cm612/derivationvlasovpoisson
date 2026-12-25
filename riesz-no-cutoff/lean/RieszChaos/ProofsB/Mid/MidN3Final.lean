module

public import RieszChaos.ProofsB.Mid.MidN2RowUniform
public import RieszChaos.ProofsB.Mid.MidTranslateSmall

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set MeasureTheory
open scoped ENNReal NNReal Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Measurability of N2's actual triangular impulse from the joint
clamped kernel and centering; no exceptional starting marks. -/
theorem mid_N2_A_measurable {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hframe : IsVlasovFrame α T f Φ) {s L : ℝ} (hs : s∈Icc 0 T) (hL : 0≤L) (hL1 : L≤1)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {B c ν : ℝ} (hc : 0<c) (hB : 0<B) (hν : 0<ν) :
    Measurable (Function.uncurry (n2A α f χ B c ν L s Φ)) := by
  have hr := N2.measurable_rawKernel_clamped hframe hs hL hL1 hχ hB hc hν
  have hm := N2.stronglyMeasurable_centring_time_joint hframe hs hL hL1 hχ hB hc hν
  have hp : Measurable (fun q : (Phase×Phase)×ℝ=>(q.2,q.1)) := measurable_swap
  have hr' : Measurable (fun q : (Phase×Phase)×ℝ=>
      rawKernel α χ B c ν Φ (s+clamp01 L q.2) s q.1.1 q.1.2) := by
    have H := hr.comp hp
    convert H using 1 <;> rfl
  have hc' : Measurable (fun q : (Phase×Phase)×ℝ=>
      centring α f χ B c ν Φ (s+clamp01 L q.2) s q.1.1) := by
    have hp' : Measurable (fun q : (Phase×Phase)×ℝ=>(q.2,q.1.1)) := measurable_snd.prodMk measurable_fst.fst
    have H := hm.measurable.comp hp'
    convert H using 1 <;> rfl
  have hclock : Measurable (fun q : (Phase×Phase)×ℝ=>1-q.2/L) := measurable_const.sub (measurable_snd.div_const L)
  have hg : StronglyMeasurable (fun q : (Phase×Phase)×ℝ=>
      (1-q.2/L) • centredKernel α f χ B c ν Φ (s+clamp01 L q.2) s q.1.1 q.1.2) := by
    change StronglyMeasurable (fun q : (Phase×Phase)×ℝ=>
      (1-q.2/L) • (rawKernel α χ B c ν Φ (s+clamp01 L q.2) s q.1.1 q.1.2-
        centring α f χ B c ν Φ (s+clamp01 L q.2) s q.1.1))
    exact (hclock.smul (hr'.sub hc')).stronglyMeasurable
  have H := hg.integral_prod_right' (ν:=volume.restrict (Ioc (0:ℝ) L))
  have he : Function.uncurry (n2A α f χ B c ν L s Φ)=
      fun p=>(∫ u in Ioc (0:ℝ) L,(1-u/L) • centredKernel α f χ B c ν Φ (s+clamp01 L u) s p.1 p.2) := by
    funext p
    change (∫ u in (0:ℝ)..L,(1-u/L) • centredKernel α f χ B c ν Φ (s+u) s p.1 p.2)=_
    rw [intervalIntegral.integral_of_le hL]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [clamp01_eq_of_mem_Ioc hu]
  rw [he]
  exact H.measurable

/-- N3's analytic bounds for the actual N2 impulse, with no explicit
auxiliary row or time-integrability hypotheses beyond the reference
profile and physical scales. -/
theorem mid_N2_A_bounds {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hdα : α≤2-d) (hd : 0≤d) (h : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C : ℝ,0<L₀ ∧ 0≤C ∧ ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤L₀→L≤1→
      ∀ c B ν : ℝ,0<c→c≤B→2*B≤1→0<ν→ν≤1→
      let A := n2A α f χ B c ν L s Φ
      Measurable (Function.uncurry A) ∧
      (∀ z z',‖A z z'‖≤C*c^(-1+d)/ν) ∧
      (∀ x y v v' b : Pos,‖A (x,v') (y,v'+b)-A (x,v) (y,v+b)‖≤
        C*(L+L^3*c^(-2+d)/ν)*‖v'-v‖) := by
  obtain ⟨M,hM,HM⟩ := mid_N2_raw_row_uniform hα hdα hd h.toBaseProfile hframe hχ
  obtain ⟨L₀,C,hL₀,hC,H⟩ := mid_centered_impulse_bounds hα hdα hM h hframe hχ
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
