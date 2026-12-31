module
public import RieszChaos.ProofsB.Mid.MidIndependentFiveIdentity
public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixE2Eval
public import RieszChaos.ProofsB.Cut.MixDAFromRows
public import RieszChaos.ProofsB.Cut.MixDAWeighted
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000 in
/-- Physical fixed-scale DA bound with exact primitive rows. This
specialization isolates the transport/analytic term from uniform
scale arithmetic. -/
theorem cut_DA_actual (V : CutTrial)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F)
    (ha : cut_mix_symbol V)
    (hα2 : V.α ≤ 2)
    {d τ : ℝ} (hd : 0 ≤ d) (hdhalf : d<1/2) (hdα : d ≤ 2-V.α)
    (hτ : 0<τ) (hτ1 : τ<1) :
    ∃ L₀ C Cw CF CE : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ 0≤Cw ∧ 0≤CF ∧ 0≤CE ∧
      ∀ (N : ℕ),0<N→∀ (a : MidScales),MidPhysicalScales a N→a.L N ≤ L₀→a.B N ≤ a.L N→2*a.B N ≤ 1→a.nu N ≤ 1→
      ∀ s∈Icc (0:ℝ) V.T,
      let g := midPrimitiveG (cut_mix_p V (a.h N) (a.r N) N s)
      ∀ D W : ℝ≥0∞,
      (∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂(vlasovMeasure (V.F N) s) ≤ D)→
      (∀ i (x : Pos),∫⁻ j,ENNReal.ofReal (‖g i j‖*‖rieszKernel V.α (x-position j)‖) ∂(vlasovMeasure (V.F N) s) ≤ W)→
      let R := ENNReal.ofReal (C*(shellJ (a.B N) (a.c N)+1 : ℕ)*a.L N^2*a.B N^d)
      let Rw := ENNReal.ofReal (Cw*(shellJ (a.B N) (a.c N)+1 : ℕ)*(a.c N^(-τ)*a.B N^(2-V.α)+(a.nu N)⁻¹*a.B N^(4-2*V.α)+a.L N^2*a.B N^d))
      let Q := cut_mix_E2Part (N:=N) V a s 3
      Measurable Q ∧ (∫⁻ X,ENNReal.ofReal |Q X| ∂(productLaw (V.F N) s N)) ≤
      2*((N:ℝ≥0∞)*ENNReal.ofReal (CF*(N:ℝ)^(-(1+d)/3))*(D*R)+W*R+D*Rw+ENNReal.ofReal (3*CE)*(D*R)) := by
  obtain ⟨Cw,hCw,L₀,hL₀,hL₀1,HW⟩ := cut_DA_weighted_rows V hm hα2 hτ hτ1
  obtain ⟨C1,hC1,H1⟩ := cut_mix_impulse_derivative_rows V hm hα2
  obtain ⟨C2,hC2,H2⟩ := cut_DA_second_impulse_rows V hm hα2
  obtain ⟨CF,CE,hCF,hCE,HF⟩ := cut_DA_from_rows V hm hd hdhalf hdα
  refine ⟨L₀,max C1 C2,Cw,CF,CE,hL₀,hL₀1,hC1.trans (le_max_left _ _),hCw,hCF,hCE,?_⟩
  intro N hN a hsc hLL hBL hB2 hν1 s hs g D W hDr hWr R Rw Q
  obtain ⟨hr,hhp,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  let A := n2A V.α (V.F N) V.χ (a.B N) (a.c N) (a.nu N) (a.L N) s V.flow.Φ
  let D1 (i k : Phase) := fderiv ℝ (fun v : Pos => A (i.1,v) k) i.2
  let D2 (i k : Phase) := fderiv ℝ (fun v : Pos => A i (k.1,v)) k.2
  let Δ (i : Fin N) (Z : Config N) := rieszAcceleration V.α Z i -
    rieszField V.α (V.F N) s (position (Z i))
  let μ := vlasovMeasure (V.F N) s
  let w (u : ℝ) := 1-u/a.L N
  have hwm : Measurable w := measurable_const.sub (measurable_id.div_const _)
  have hw (u : ℝ) (hu : u ∈ Icc 0 (a.L N)) : |w u| ≤ 1 := by
    dsimp only [w]
    rw [abs_le]
    exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,
      by have := div_nonneg hu.1 hL.le; linarith⟩
  obtain ⟨hAm,h1m,h2m⟩ := cut_DA_impulse_meas V hm hN hc hcB hν hL.le hL1 hs
  have hgm : Measurable (Function.uncurry g) :=
    cut_mix_shift_G_meas V hm ha hN hr _ _
  have hΔm := cut_DA_discrepancy_meas V hm hN hs
  have hQeq := funext (cut_mix_E2_DA_eval (N:=N) V a s)
  change Q = _ at hQeq
  rw [hQeq]
  refine ⟨mid_DA_sum_measurable A g D1 D2 Δ hAm hgm h1m h2m hΔm,?_⟩
  have hR1 (i : Phase) : (∫⁻ k,ENNReal.ofReal ‖D1 i k‖ ∂μ) ≤ R := by
    obtain ⟨hI,_,hB,_⟩ := H1 N hN s hs (a.L N) hL hL1 (a.c N) (a.B N) (a.nu N)
      d hc hcB hBL hν hν1 hd hdα w hwm hw i
    change Integrable (fun k => ‖D1 i k‖) μ at hI
    change (∫ k,‖D1 i k‖ ∂μ) ≤ _ at hB
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun _=>norm_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    refine hB.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C1 C2) (by positivity)) (sq_nonneg _))
      (Real.rpow_nonneg (hc.le.trans hcB) _)
  have hR2 (i : Phase) : (∫⁻ k,ENNReal.ofReal ‖D2 i k‖ ∂μ) ≤ R := by
    obtain ⟨_,hI,_,hB⟩ := H2 N hN s hs (a.L N) hL hL1 (a.c N) (a.B N) (a.nu N)
      d hc hcB hBL hν hν1 hd hdα w hwm hw i
    change Integrable (fun k => ‖D2 i k‖) μ at hI
    change (∫ k,‖D2 i k‖ ∂μ) ≤ _ at hB
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun _=>norm_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    refine hB.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C1 C2) (by positivity)) (sq_nonneg _))
      (Real.rpow_nonneg (hc.le.trans hcB) _)
  have hRw (i : Phase) := HW N hN s hs (a.L N) hL hLL (a.c N) (a.B N) (a.nu N)
    d hc hcB hBL hB2 hν hν1 hd hdα w hwm hw (position i) i
  have hWeight (E : Phase → Phase → Pos →L[ℝ] Pos) (i : Phase)
      (hI : Integrable (fun k=>‖rieszKernel V.α (position i-position k)‖*‖E i k‖) μ)
      (hB : (∫ k,‖rieszKernel V.α (position i-position k)‖*‖E i k‖ ∂μ) ≤
        Cw*(shellJ (a.B N) (a.c N)+1 : ℕ)*(a.c N^(-τ)*a.B N^(2-V.α)+
          (a.nu N)⁻¹*a.B N^(4-2*V.α)+a.L N^2*a.B N^d)) :
      (∫⁻ k,ENNReal.ofReal ‖E i k‖*ENNReal.ofReal ‖rieszKernel V.α (position i-position k)‖ ∂μ) ≤ Rw := by
    simp_rw [mul_comm (ENNReal.ofReal ‖E i _‖),← ENNReal.ofReal_mul (norm_nonneg _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (ae_of_all _ (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
    exact ENNReal.ofReal_le_ofReal hB
  exact HF s hs N hN A D1 D2 g hAm h1m h2m hgm D W R Rw hDr hWr hR1 hR2
    (fun i => hWeight D1 i (hRw i).1.1 (hRw i).1.2)
    (fun i => hWeight D2 i (hRw i).2.1 (hRw i).2.2)
end RieszChaos.ProofsB
