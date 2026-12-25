module

public import RieszChaos.ProofsB.Mid.MidCenteredBounds
public import RieszChaos.ProofsB.N2.N2VisitCore
public import RieszChaos.ProofsB.N2.N2TimeMeas
public import RieszChaos.ProofsB.N2.N2CentringBound
public import RieszChaos.ProofsB.DensityBounds

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set MeasureTheory
open scoped Interval ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- N2's raw force, expressed in the common-shift N3 variables. -/
theorem mid_N2_raw_eq (α : ℝ) (χ : ℝ→ℝ) (B c ν : ℝ)
    (Φ : ℝ→ℝ→Phase→Phase) (r s : ℝ) (z z' : Phase) :
    N2.rawKernel α χ B c ν Φ r s z z' =
      midAnnulusRaw α χ c B ν (Φ r s z) (Φ r s z') := rfl

/-- N2 centers under the launch law, exactly equivalent to centering
under the physical Vlasov law at the actual path time. -/
theorem mid_N2_mean_eq {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (h : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {r s : ℝ} (hr : r∈profileTimeInterval T) (hs : s∈profileTimeInterval T)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {B c ν : ℝ} (hc : 0<c) (hB : c≤B) (hν : 0<ν)
    (z : Phase) :
    N2.centring α f χ B c ν Φ r s z=midAnnulusMean α χ c B ν f r (Φ r s z) := by
  let G := fun w=>midAnnulusRaw α χ c B ν (Φ r s z) w
  have hpair : Measurable (fun w : Phase=>(Φ r s z,w)) := measurable_const.prodMk measurable_id
  have hG : Measurable G := by
    have H := (mid_annulus_raw_continuous hα hχ hc hB hν).measurable.comp hpair
    convert H using 1 <;> rfl
  have hmp := N2.measurePreserving_shifted hframe hr hs
  have H : (∫ w,G (Φ r s w) ∂(vlasovMeasure f s))=∫ w,G w ∂(vlasovMeasure f r) := by
    rw [←hmp.map_eq,integral_map hmp.measurable.aemeasurable hG.aestronglyMeasurable]
  change (∫ w,N2.rawKernel α χ B c ν Φ r s z w ∂(vlasovMeasure f s))=_
  simp_rw [mid_N2_raw_eq]
  change (∫ w,G (Φ r s w) ∂(vlasovMeasure f s))=_
  rw [H]
  exact densityPackage_vlasov_integral h.toC2 hr G

/-- N2's centering is interval-integrable for any continuous bounded
clock. Consequently the exact centered impulse can be split into the
raw and physical-mean contributions proved in N3. -/
theorem mid_N2_mean_time_integrable {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (h : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s L : ℝ} (hs : s∈Icc 0 T) (hL : 0≤L) (hL1 : L≤1)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {B c ν : ℝ} (hc : 0<c) (hB : c≤B) (hν : 0<ν)
    (w : ℝ→ℝ) (hw : Continuous w) (hwb : ∀ u∈Icc 0 L,|w u|≤1) (z : Phase) :
    IntervalIntegrable (fun u=>w u • midAnnulusMean α χ c B ν f (s+u) (Φ (s+u) s z)) volume 0 L := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL]
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  have hclamp : StronglyMeasurable (fun u : ℝ=>N2.centring α f χ B c ν Φ (s+N2.clamp01 L u) s z) :=
    N2.stronglyMeasurable_centring_time hframe hs hL hL1 hχ (hc.trans_le hB) hc hν z
  have hm : AEStronglyMeasurable (fun u=>w u • midAnnulusMean α χ c B ν f (s+u) (Φ (s+u) s z))
      (volume.restrict (Ioc 0 L)) := by
    refine (hw.stronglyMeasurable.smul hclamp).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have ht : s+u∈profileTimeInterval T := ⟨by linarith [hs.1,hu.1],by linarith [hs.2,hu.2]⟩
    change w u • N2.centring α f χ B c ν Φ (s+N2.clamp01 L u) s z = _
    rw [N2.clamp01_eq_of_mem_Ioc hu,mid_N2_mean_eq hα h hframe ht hs' hχ hc hB hν]
  refine (integrable_const (c^(-α))).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have ht : s+u∈profileTimeInterval T := ⟨by linarith [hs.1,hu.1],by linarith [hs.2,hu.2]⟩
  rw [norm_smul,Real.norm_eq_abs,←mid_N2_mean_eq hα h hframe ht hs' hχ hc hB hν]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hwb u ⟨hu.1.le,hu.2⟩)).trans
    (N2.norm_centring_le_cpow (by linarith) h hframe hχ (hc.trans_le hB) hc hν hB ht hs' z)

/-- Exact identification with N2's triangular centered impulse. -/
theorem mid_N2_A_eq {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (h : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s L : ℝ} (hs : s∈Icc 0 T) (hL : 0<L) (hL1 : L≤1)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {B c ν : ℝ} (hc : 0<c) (hB : c≤B) (hν : 0<ν)
    (z z' : Phase) :
    N2.n2A α f χ B c ν L s Φ z z'=
      midCenteredImpulse α χ c B ν L s f Φ (fun u=>1-u/L) z z' := by
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  have ht (u : ℝ) (hu : u∈Icc 0 L) : s+u∈profileTimeInterval T :=
    ⟨by linarith [hs.1,hu.1],by linarith [hs.2,hu.2]⟩
  have hw : Continuous (fun u : ℝ=>1-u/L) := continuous_const.sub (continuous_id.div_const L)
  have hwb (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    have hh₀ : 0≤u/L := div_nonneg hu.1 hL.le
    have hh₁ : u/L≤1 := (div_le_one hL).2 hu.2
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hφ (q : Phase) : ContinuousOn (fun u=>Φ (s+u) s q) (Icc 0 L) := by
    have H : ContinuousOn (fun u=>Φ u s q) (profileTimeInterval T) :=
      fun u hu=>(hframe.characteristics.deriv u hu s hs' q).continuousWithinAt
    exact H.comp (continuous_const.add continuous_id').continuousOn ht
  have hpair : ContinuousOn (fun u : ℝ=>(Φ (s+u) s z,Φ (s+u) s z')) (Icc 0 L) := (hφ z).prodMk (hφ z')
  have hcont : ContinuousOn (fun u=>midAnnulusRaw α χ c B ν (Φ (s+u) s z) (Φ (s+u) s z')) (Icc 0 L) := by
    have H := (mid_annulus_raw_continuous hα hχ hc hB hν).comp_continuousOn hpair
    convert H using 1 <;> rfl
  have hprod : ContinuousOn (fun u=> (1-u/L) • midAnnulusRaw α χ c B ν (Φ (s+u) s z) (Φ (s+u) s z')) (Icc 0 L) := by
    have H := (hw.continuousOn (s:=Icc 0 L)).smul hcont
    convert H using 1 <;> rfl
  have hI := hprod.intervalIntegrable_of_Icc (μ:=volume) hL.le
  have hM := mid_N2_mean_time_integrable hα h hframe hs hL.le hL1 hχ hc hB hν (fun u=>1-u/L) hw hwb z
  unfold N2.n2A midCenteredImpulse midRawImpulse
  rw [←intervalIntegral.integral_sub hI hM]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hL.le] at hu
  change (1-u/L) • (N2.rawKernel α χ B c ν Φ (s+u) s z z'-N2.centring α f χ B c ν Φ (s+u) s z)=_
  rw [mid_N2_raw_eq,mid_N2_mean_eq hα h hframe (ht u hu) hs' hχ hc hB hν,smul_sub]

end RieszChaos.ProofsB
