module

public import RieszChaos.ProofsB.Mid.MidActualCenteredDerivative
public import RieszChaos.ProofsB.Mid.MidActualDerivativeRows
public import RieszChaos.ProofsB.Mid.MidCenteredDerivativeRow

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000

/-- Actual centered first velocity derivative norm. -/
noncomputable def midCenteredDerivNorm (α : ℝ) (f : ℝ→Phase→ℝ) (χ : ℝ→ℝ) (B c ν : ℝ)
    (Φ : ℝ→ℝ→Phase→Phase) (r s : ℝ) (p z : Phase) : ℝ :=
  ‖fderiv ℝ (fun w : Pos=>centredKernel α f χ B c ν Φ r s (p.1,w) z) p.2‖

/-- The actual centered first-starting-velocity derivative has both
sharp first rows; centering costs at most a factor two. All inputs are
the actual previously proved N2 derivative and measure estimates. -/
theorem mid_actual_centered_derivative_rows {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈Icc 0 T,∀ u : ℝ,0≤u→u≤1→
      ∀ c B ν d : ℝ,0<c→c≤B→B≤1→0<ν→0≤d→d≤2-α→∀ p : Phase,
      let F := midCenteredDerivNorm α f χ B c ν Φ (s+u) s
      let μ := vlasovMeasure f s
      Integrable (F p) μ ∧ Integrable (fun z=>F z p) μ ∧
      (∫ z,F p z ∂μ)≤C*(shellJ B c+1 : ℕ)*(u*B^d+ν^2*B^(1+d)) ∧
      (∫ z,F z p ∂μ)≤C*(shellJ B c+1 : ℕ)*(u*B^d+ν^2*B^(1+d)) := by
  obtain ⟨C,hC,HR⟩ := mid_actual_raw_derivative_rows hα.1 hα2 hbase hframe hχ
  obtain ⟨Csup,hCsup,HS⟩ := mid_raw_derivative_uniform hα.1 hbase hframe hχ
  refine ⟨2*C,by positivity,?_⟩
  intro s hs u hu hu1 c B ν d hc hcB hB1 hν hd hdα p F μ
  have hB : 0<B := hc.trans_le hcB
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  have ht : s+u∈profileTimeInterval T := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  let D (p z : Phase) := fderiv ℝ (fun w : Pos=>rawKernel α χ B c ν Φ (s+u) s (p.1,w) z) p.2
  let M := C*(shellJ B c+1 : ℕ)*(u*B^d+ν^2*B^(1+d))
  let M' := Csup*(c^(-(1+α))+ν⁻¹*c^(-α))
  have hM : 0≤M := by unfold M; positivity
  have hM' : 0≤M' := by unfold M'; positivity
  have hm := mid_raw_derivative_clamped_measurable hα.1 hframe hχ hs (L:=1) zero_le_one le_rfl hc hcB hν
  have hp : Measurable (fun q : Phase×Phase=>(u,q)) := (measurable_const : Measurable (fun _ : Phase×Phase=>u)).prodMk measurable_id
  have hDm : Measurable (Function.uncurry D) := by
    have Hm : Measurable ((fun q : ℝ×Phase×Phase=>fderiv ℝ (fun v : Pos=>rawKernel α χ B c ν Φ (s+clamp01 1 q.1) s (q.2.1.1,v) q.2.2) q.2.1.2) ∘ (fun q : Phase×Phase=>(u,q))) := hm.comp hp
    have he : clamp01 1 u=u := by unfold clamp01; rw [min_eq_left hu1,max_eq_right hu]
    change Measurable (fun q : Phase×Phase=>fderiv ℝ (fun w : Pos=>rawKernel α χ B c ν Φ (s+clamp01 1 u) s (q.1.1,w) q.2) q.1.2) at Hm
    rwa [he] at Hm
  have hDb (x y : Phase) : ‖D x y‖≤M' := HS s hs' u hu hu1 ht.2 c B ν hc hcB hν x.1 x.2 y
  have hRow (x : Phase) : ∫ y,‖D x y‖ ∂μ≤M := (HR s hs u hu hu1 c B ν d hc hcB hB1 hν hd hdα x).2.2.1
  have hCol (y : Phase) : ∫ x,‖D x y‖ ∂μ≤M := (HR s hs u hu hu1 c B ν d hc hcB hB1 hν hd hdα y).2.2.2
  obtain ⟨hR,hC'⟩ := mid_center_derivative_rows D hDm hM' hM hDb hRow hCol
  have he (x y : Phase) : F x y=‖D x y-(∫ w,D x w ∂μ)‖ := by
    have H := (mid_actual_centered_derivative hα.1 hbase hframe hχ hs hu hu1 hc hcB hν x.1 x.2 y).fderiv
    exact congrArg norm H
  have hR' := hR p
  have hC'' := hC' p
  rw [show F p=(fun y=>‖D p y-(∫ w,D p w ∂μ)‖) from funext (he p)]
  simp_rw [he]
  refine ⟨hR'.1,hC''.1,hR'.2.trans_eq ?_,hC''.2.trans_eq ?_⟩ <;> unfold M <;> ring

end RieszChaos.ProofsB
