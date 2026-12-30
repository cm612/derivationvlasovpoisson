module

public import RieszChaos.ProofsB.Mid.MidRawDerivativeMeas

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000

/-- Physical fixed-time derivative measurability, obtained by
specializing the checked clamped time/phase derivative. -/
theorem mid_raw_derivative_fixed_measurable {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {s u B c ν : ℝ} (hs : s∈Icc 0 T)
    (hu : 0≤u) (hu1 : u≤1) (hc : 0<c) (hcB : c≤B) (hν : 0<ν) :
    Measurable (fun q : Phase×Phase=>
      ‖fderiv ℝ (fun v : Pos=>rawKernel α χ B c ν Φ (s+u) s (q.1.1,v) q.2) q.1.2‖) := by
  have H := mid_raw_derivative_clamped_measurable hα hframe hχ hs (L:=1) zero_le_one le_rfl hc hcB hν
  have hm : Measurable (fun q : Phase×Phase=>(u,q)) := measurable_const.prodMk measurable_id
  have H' := (H.comp hm).norm
  have he : clamp01 1 u=u := by unfold clamp01; rw [min_eq_left hu1,max_eq_right hu]
  change Measurable (fun q : Phase×Phase=>
    ‖fderiv ℝ (fun v : Pos=>rawKernel α χ B c ν Φ (s+clamp01 1 u) s (q.1.1,v) q.2) q.1.2‖) at H'
  rwa [he] at H'

end RieszChaos.ProofsB
