module

public import RieszChaos.ProofsB.Mid.MidPhysicalDerivativeDomination
public import RieszChaos.ProofsB.Mid.MidRawDerivativeFixedMeas

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000
set_option diagnostics false

/-- The genuine instantaneous derivative of N2's pulled-back raw
force has both first rows, with the exact localized spatial and
velocity-cutoff powers. No additional row or measurability assumption. -/
theorem mid_actual_raw_derivative_rows {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hα2 : α≤2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈Icc 0 T,∀ u : ℝ,0≤u→u≤1→
      ∀ c B ν d : ℝ,0<c→c≤B→B≤1→0<ν→0≤d→d≤2-α→∀ p : Phase,
      let F := midRawDerivNorm α χ B c ν Φ (s+u) s
      let μ := vlasovMeasure f s
      Integrable (F p) μ ∧ Integrable (fun z=>F z p) μ ∧
      (∫ z,F p z ∂μ)≤C*(shellJ B c+1 : ℕ)*(u*B^d+ν^2*B^(1+d)) ∧
      (∫ z,F z p ∂μ)≤C*(shellJ B c+1 : ℕ)*(u*B^d+ν^2*B^(1+d)) := by
  obtain ⟨C1,C2,hC1,hC2,HR⟩ := mid_physical_shell_rows hα hα2 hbase hframe
  obtain ⟨D,hD,HD⟩ := mid_physical_derivative_domination hα hbase hframe hχ
  let C := D*max C1 C2
  have hC : 0≤C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro s hs u hu hu1 c B ν d hc hcB hB1 hν hd hdα p F μ
  have hB : 0<B := hc.trans_le hcB
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  have ht : s+u∈profileTimeInterval T := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  let R1 := midPhysicalSpatialWeight α Φ (s+u) s c B p
  let R2 := midPhysicalVelocityWeight α Φ (s+u) s c B ν p
  let J : ℝ := shellJ B (c/2)
  have hJ0 : 0≤J := by unfold J; positivity
  have hJ : J≤((shellJ B c+1 : ℕ):ℝ) := by unfold J; exact_mod_cast mid_shell_count_half hB hc
  obtain ⟨h1I,h2I,h1,h2⟩ := HR s hs' (s+u) ht c B ν d hc hcB hB1 hν hd hdα p
  have hF : Measurable (Function.uncurry F) :=
    mid_raw_derivative_fixed_measurable hα hframe hχ hs hu hu1 hc hcB hν
  have hdom (z : Phase) : F z p≤D*u*R1 z+D/ν*R2 z ∧ F p z≤D*u*R1 z+D/ν*R2 z :=
    HD s hs' u hu hu1 ht.2 c B ν hc hcB hν p z
  have hrow (G : Phase→ℝ) (hm : Measurable G) (h0 : ∀ z,0≤G z)
      (hG : ∀ z,G z≤D*u*R1 z+D/ν*R2 z) :
      Integrable G μ ∧ ∫ z,G z ∂μ≤C*(shellJ B c+1 : ℕ)*(u*B^d+ν^2*B^(1+d)) := by
    obtain ⟨hI,hR⟩ := mid_derivative_row_assembly G R1 R2 hm h0 h1I h2I hD hC1 hC2 hJ0 hB hu hν hG h1 h2
    exact ⟨hI,hR.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hC) (by positivity))⟩
  have hm_pair1 : Measurable (fun z : Phase=>(p,z)) := (measurable_const : Measurable (fun _ : Phase=>p)).prodMk measurable_id
  have hm_pair2 : Measurable (fun z : Phase=>(z,p)) := measurable_id.prodMk (measurable_const : Measurable (fun _ : Phase=>p))
  have hF0 : Measurable (fun q : Phase×Phase=>F q.1 q.2) := hF
  have hm1 : Measurable (F p) := by
    have hm : Measurable ((fun q : Phase×Phase=>F q.1 q.2) ∘ (fun z : Phase=>(p,z))) :=
      hF0.comp hm_pair1
    exact hm
  have hm2 : Measurable (fun z=>F z p) := by
    have hm : Measurable ((fun q : Phase×Phase=>F q.1 q.2) ∘ (fun z : Phase=>(z,p))) :=
      hF0.comp hm_pair2
    exact hm
  have hnonneg (p z : Phase) : 0≤F p z := by change 0≤‖fderiv ℝ (fun w : Pos=>rawKernel α χ B c ν Φ (s+u) s (p.1,w) z) p.2‖; exact norm_nonneg _
  obtain ⟨hI1,hR1⟩ := hrow (F p) hm1 (hnonneg p) (fun z=>(hdom z).2)
  obtain ⟨hI2,hR2⟩ := hrow (fun z=>F z p) hm2 (fun z=>hnonneg z p) (fun z=>(hdom z).1)
  exact ⟨hI1,hI2,hR1,hR2⟩

end RieszChaos.ProofsB
