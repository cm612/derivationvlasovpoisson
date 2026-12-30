module
public import RieszChaos.ProofsB.Mid.MidE2DAMeas
public import RieszChaos.ProofsB.Mid.MidIndependentFiveIdentity
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
/-- Physical fixed-scale DA bound with exact primitive rows. This
specialization isolates the transport/analytic term from uniform
scale arithmetic. -/
theorem mid_E2_DA_actual_bound {α T d τ : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hd : 0 ≤ d) (hdhalf : d<1/2) (hdα : d ≤ 2-α)
    (hτ : 0<τ) (hτ1 : τ<1) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C Cw CF CE : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ 0≤Cw ∧ 0≤CF ∧ 0≤CE ∧
      ∀ (N : ℕ),0<N→∀ (a : MidScales),MidPhysicalScales a N→a.L N ≤ L₀→a.B N ≤ a.L N→2*a.B N ≤ 1→a.nu N ≤ 1→
      ∀ s∈Icc (0:ℝ) T,
      let g := midPrimitiveG (shlP T (a.h N) α χ (a.r N) f Φ s)
      ∀ D W : ℝ≥0∞,
      (∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂(vlasovMeasure f s) ≤ D)→
      (∀ i (x : Pos),∫⁻ j,ENNReal.ofReal (‖g i j‖*‖rieszKernel α (x-position j)‖) ∂(vlasovMeasure f s) ≤ W)→
      let R := ENNReal.ofReal (C*(shellJ (a.B N) (a.c N)+1 : ℕ)*a.L N^2*a.B N^d)
      let Rw := ENNReal.ofReal (Cw*(shellJ (a.B N) (a.c N)+1 : ℕ)*(a.c N^(-τ)*a.B N^(2-α)+(a.nu N)⁻¹*a.B N^(4-2*α)+a.L N^2*a.B N^d))
      let V := midPhysicalE2Part (N:=N) α T f Φ χ a s 3
      Measurable V ∧ (∫⁻ X,ENNReal.ofReal |V X| ∂(productLaw f s N)) ≤
      2*((N:ℝ≥0∞)*ENNReal.ofReal (CF*(N:ℝ)^(-(1+d)/3))*(D*R)+W*R+D*Rw+ENNReal.ofReal (3*CE)*(D*R)) := by
  obtain ⟨L₀,C,Cw,CF,CE,hL₀,hL₀1,hC,hCw,hCF,hCE,H⟩ := mid_N8_DA_actual hα hα2 hd hdhalf hdα hτ hτ1 hb hframe hχ
  refine ⟨L₀,C,Cw,CF,CE,hL₀,hL₀1,hC,hCw,hCF,hCE,?_⟩
  intro N hN a hsc hLL hBL hB2 hν1 s hs g D W hDr hWr R Rw V
  obtain ⟨hr,hhp,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  refine ⟨mid_E2_DA_measurable hα hb hframe hχ ⟨hr,hhp,hh1,hc,hcB,hν,hL,hL1⟩ hs,?_⟩
  obtain ⟨Cg,hCg,HG⟩ := mid_primitive_reg_bound hα hb hframe hχ hr
  obtain ⟨_,_,hgm,_⟩ := HG s hs _ hhp hh1
  have HD := H s hs _ hL hLL _ _ _ hc hcB hBL hB2 hν hν1 N hN g hgm D W hDr hWr
  have heV := funext (mid_E2_DA_eval (N:=N) α T f Φ χ a s)
  unfold V
  rw [heV]
  exact HD
end RieszChaos.ProofsB
