module

public import RieszChaos.ProofsB.Mid.MidActualCenteredDerivative

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency true

/-- Fixed-cutoff uniform bound for the actual centered derivative,
used only to justify time differentiation and Fubini. -/
theorem mid_centered_derivative_uniform {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈Icc 0 T,∀ u : ℝ,0≤u→u≤1→
      ∀ c B ν : ℝ,0<c→c≤B→0<ν→∀ x v : Pos,∀ z : Phase,
      ‖fderiv ℝ (fun w : Pos=>centredKernel α f χ B c ν Φ (s+u) s (x,w) z) v‖≤
        C*(c^(-(1+α))+ν⁻¹*c^(-α)) := by
  obtain ⟨C,hC,H⟩ := mid_raw_derivative_uniform hα hbase hframe hχ
  refine ⟨2*C,by positivity,?_⟩
  intro s hs u hu hu1 c B ν hc hcB hν x v z
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  have ht : s+u≤T+1 := by linarith [hs.2]
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  let D (y : Phase) := fderiv ℝ (fun w : Pos=>rawKernel α χ B c ν Φ (s+u) s (x,w) y) v
  let M := C*(c^(-(1+α))+ν⁻¹*c^(-α))
  have hDb (y : Phase) : ‖D y‖≤M := H s hs' u hu hu1 ht c B ν hc hcB hν x v y
  have hMean : ‖∫ y,D y ∂μ‖≤M := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have HH := integral_mono_of_nonneg (μ:=μ) (ae_of_all _ (fun _=>norm_nonneg _)) (integrable_const M) (ae_of_all _ hDb)
    simpa using HH
  have he := (mid_actual_centered_derivative hα hbase hframe hχ hs hu hu1 hc hcB hν x v z).fderiv
  rw [he]
  change ‖D z-(∫ y,D y ∂μ)‖≤_
  exact (norm_sub_le _ _).trans ((add_le_add (hDb z) hMean).trans_eq (by unfold M; ring))

end RieszChaos.ProofsB
