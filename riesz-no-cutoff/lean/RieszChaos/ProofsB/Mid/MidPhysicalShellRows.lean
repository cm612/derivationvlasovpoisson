module

public import RieszChaos.ProofsB.Mid.MidDerivativeShellRows
public import RieszChaos.ProofsB.Mid.MidPhaseVisit

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000

/-- Physical spatial derivative shell row weights. -/
noncomputable def midPhysicalSpatialWeight (α : ℝ) (Φ : ℝ→ℝ→Phase→Phase)
    (r s c B : ℝ) (p z : Phase) : ℝ :=
  let Y := ‖relPos Φ r s z p‖
  if c≤Y ∧ Y≤2*B then Y^(-(1+α)) else 0

/-- Physical velocity transition shell row weights. -/
noncomputable def midPhysicalVelocityWeight (α : ℝ) (Φ : ℝ→ℝ→Phase→Phase)
    (r s c B ν : ℝ) (p z : Phase) : ℝ :=
  let Y := ‖relPos Φ r s z p‖
  let W := ‖relVel Φ r s z p‖
  if c≤Y ∧ Y≤2*B ∧ ν≤W ∧ W≤2*ν then Y^(-α) else 0

/-- Actual Vlasov spatial/velocity shell weights satisfy the
unweighted derivative row norms. We instantiate the scalar
derivative shell estimate with the physical ball and phase visits. -/
theorem mid_physical_shell_rows {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hα2 : α≤2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C1 C2 : ℝ,0≤C1 ∧ 0≤C2 ∧ ∀ s∈profileTimeInterval T,∀ r∈profileTimeInterval T,
      ∀ c B ν d : ℝ,0<c→c≤B→B≤1→0<ν→0≤d→d≤2-α→∀ p : Phase,
        Integrable (midPhysicalSpatialWeight α Φ r s c B p) (vlasovMeasure f s) ∧
        Integrable (midPhysicalVelocityWeight α Φ r s c B ν p) (vlasovMeasure f s) ∧
        (∫ z,midPhysicalSpatialWeight α Φ r s c B p z ∂(vlasovMeasure f s))≤C1*(shellJ B (c/2):ℝ)*B^d ∧
        (∫ z,midPhysicalVelocityWeight α Φ r s c B ν p z ∂(vlasovMeasure f s))≤C2*(shellJ B (c/2):ℝ)*ν^3*B^(1+d) := by
  obtain ⟨Cv,hCv,HV⟩ := measure_laterBall_le hbase hframe
  obtain ⟨Cp,hCp,HP⟩ := mid_phase_visit hbase hframe
  refine ⟨Cv*(2:ℝ)^(1+α)*(2:ℝ)^(2-α),Cp*(2:ℝ)^α*(2:ℝ)^(3-α)*8,by positivity,by positivity,?_⟩
  intro s hs r hr c B ν d hc hcB hB1 hν hd hdα p
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  let Y (z : Phase) := ‖relPos Φ r s z p‖
  let W (z : Phase) := ‖relVel Φ r s z p‖
  have hflow := continuous_flow_shifted hframe hr hs
  have hYc : Continuous (fun z : Phase=> (Φ r s z).1-(Φ r s p).1) :=
    (continuous_fst.comp hflow).sub continuous_const
  have hWc : Continuous (fun z : Phase=> (Φ r s z).2-(Φ r s p).2) :=
    (continuous_snd.comp hflow).sub continuous_const
  have hYm : Measurable Y := hYc.norm.measurable
  have hWm : Measurable W := hWc.norm.measurable
  have hV (a : ℝ) (ha : 0<a) : μ.real {z | Y z≤a}≤Cv*a^3 := by
    change (vlasovMeasure f s).real {z : Phase | ‖position (Φ r s z)-position (Φ r s p)‖≤a}≤Cv*a^3
    exact HV s hs r hr a ha p
  have hP (a : ℝ) (ha : 0<a) : μ.real {z | Y z≤a ∧ W z≤2*ν}≤Cp*a^3*(2*ν)^3 := by
    change (vlasovMeasure f s).real {z : Phase | ‖relPos Φ r s z p‖≤a ∧ ‖relVel Φ r s z p‖≤2*ν}≤_
    exact HP s hs r hr a (2*ν) ha (by positivity) p
  exact mid_derivative_shell_rows Y W hYm hWm (fun z=>norm_nonneg _) hα hα2 hc hcB hB1 hν hd hdα hCv hCp hV hP

end RieszChaos.ProofsB
