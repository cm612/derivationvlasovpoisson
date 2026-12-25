module

public import RieszChaos.ProofsB.Mid.MidConditionalEnnreal
public import RieszChaos.Estimates.MidScaleBasic

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

/-- N6 exact inner-force scale assembly. The linear term is grouped
by the three frozen marks and has conditional √N C₂ cost. The
quadratic remainder has four-label L¹ envelope. These are exactly
the two interfaces proved by conditional centering and the
second-order chord row, with all N powers retained. -/
theorem mid_N6_of_grouped_rows {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} (hN : 1≤N)
    (sc : MidScales) (hh : 0<sc.h N) (hr : 0<sc.r N) (hB : 0<sc.B N) (hL : 0<sc.L N)
    (he : 0<sc.e N) {C : ℝ} (hC : 0≤C)
    (Linear : (Fin 3→Fin N)→Ω→ℝ) (Rem : (Fin 4→Fin N)→Ω→ℝ)
    (hIntL : ∀ p,Integrable (Linear p) μ) (hIntR : ∀ p,Integrable (Rem p) μ)
    (hLin : ∀ p,∫ ω,|Linear p ω| ∂μ≤C*sc.e N^(1+sc.d)*midM1 sc N*(Real.sqrt (N:ℝ)*midC2 sc N))
    (hRem : ∀ p,∫ ω,|Rem p ω| ∂μ≤C*sc.e N^(1+sc.d)*(sc.h N/sc.r N)*midM1 sc N*midC2 sc N^2) :
    ∫ ω,|((N:ℝ)^3)⁻¹*(∑ p : Fin 3→Fin N,Linear p ω)+
        ((N:ℝ)^4)⁻¹*(∑ p : Fin 4→Fin N,Rem p ω)| ∂μ≤
      C*(N:ℝ)*sc.e N^(1+sc.d)*midM1 sc N*(midC2 sc N/Real.sqrt (N:ℝ)+midX sc N) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos_of_pos hn
  let a := C*sc.e N^(1+sc.d)*midM1 sc N*(Real.sqrt (N:ℝ)*midC2 sc N)
  let b := C*sc.e N^(1+sc.d)*(sc.h N/sc.r N)*midM1 sc N*midC2 sc N^2
  have ha : 0≤a := by unfold a midM1 midD midC2; positivity
  have hb : 0≤b := by unfold b midM1 midD midC2; positivity
  have HL := mid_tuple_sum_l1 Linear ha hIntL hLin
  have HR := mid_tuple_sum_l1 Rem hb hIntR hRem
  let L := fun ω=>∑ p : Fin 3→Fin N,Linear p ω
  let R := fun ω=>∑ p : Fin 4→Fin N,Rem p ω
  have hLi : Integrable L μ := integrable_finsetSum _ (fun p _=>hIntL p)
  have hRi : Integrable R μ := integrable_finsetSum _ (fun p _=>hIntR p)
  have hL' : Integrable (fun ω=>|((N:ℝ)^3)⁻¹*L ω|) μ := (hLi.const_mul _).abs
  have hR' : Integrable (fun ω=>|((N:ℝ)^4)⁻¹*R ω|) μ := (hRi.const_mul _).abs
  change (∫ ω,|((N:ℝ)^3)⁻¹*L ω+((N:ℝ)^4)⁻¹*R ω| ∂μ)≤_
  have H := integral_mono_of_nonneg (ae_of_all _ fun _=>abs_nonneg _) (hL'.add hR')
    (ae_of_all _ fun ω=>by
      change |((N:ℝ)^3)⁻¹*L ω+((N:ℝ)^4)⁻¹*R ω|≤
        |((N:ℝ)^3)⁻¹*L ω|+|((N:ℝ)^4)⁻¹*R ω|
      exact abs_add_le _ _)
  rw [integral_add' hL' hR'] at H
  simp_rw [abs_mul,abs_of_nonneg (show 0≤((N:ℝ)^3)⁻¹ by positivity),
    abs_of_nonneg (show 0≤((N:ℝ)^4)⁻¹ by positivity),integral_const_mul] at H
  refine H.trans ((add_le_add (mul_le_mul_of_nonneg_left HL (by positivity))
    (mul_le_mul_of_nonneg_left HR (by positivity))).trans_eq ?_)
  rw [←mul_assoc,inv_mul_cancel₀ (by positivity : (N:ℝ)^3≠0),one_mul,
    ←mul_assoc,inv_mul_cancel₀ (by positivity : (N:ℝ)^4≠0),one_mul]
  unfold a b midX
  have hsq : Real.sqrt (N:ℝ)^2=(N:ℝ) := Real.sq_sqrt hn.le
  field_simp
  ring_nf
  rw [hsq]
  ring

end RieszChaos.ProofsB
