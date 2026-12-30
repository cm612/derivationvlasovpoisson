module

public import RieszChaos.ProofsB.E4Inc.E4IncPhysFinalCore

public import RieszChaos.ProofsB.E4Inc.E4IncPhysAdapter
public import RieszChaos.ProofsB.E3.RowPkernel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-! ## Small generic helpers -/

theorem exactCoulombTruncatedIncrementBound_of_physFreeQuad
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hfree : ExactCoulombPhysFreeQuadBound D T) :
    ExactCoulombTruncatedIncrementBound D T := by
  rcases hfree with ⟨C, k, hC0, hfreeN⟩
  obtain ⟨Cg, hCg0, hgradN⟩ := RieszChaos.ProofsB.E3.eq_softgrad_grad_Pkernel D hTpos hT
  obtain ⟨Cr, hCr0, hrowN⟩ := RieszChaos.ProofsB.E3.eq_softgrad_row_Pkernel D hTpos hT
  obtain ⟨Creg, hCreg0, hregN⟩ := regularisedPulledBackKernel_sq_integral_le_const D
  obtain ⟨C0r, hC0r0, hC0r⟩ :=
    regularisedForceKernel_row_sq_le D.base.limiting D.base.hT0 D.base.cutoff
  obtain ⟨C0c, hC0c0, hC0c⟩ :=
    regularisedForceKernel_col_sq_le D.base.limiting D.base.hT0 D.base.cutoff
  obtain ⟨M, hM0, hMback⟩ :=
    soft_backward_flow_fderiv_bound D.base.limiting D.frame D.base.hT0
  let C0 : ℝ := C0r + C0c
  have hC00 : 0 ≤ C0 := add_nonneg hC0r0 hC0c0
  let c1 : ℝ := 2 * Real.sqrt C0 * M * Cg
  let c2 : ℝ := Real.sqrt 24 * Real.sqrt C0 * M * Cg
  let c3 : ℝ := Real.sqrt Creg * Cr
  have hc1 : 0 ≤ c1 := by
    dsimp [c1]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hM0) hCg0
  have hc2 : 0 ≤ c2 := by
    dsimp [c2]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hM0) hCg0
  have hc3 : 0 ≤ c3 := by
    dsimp [c3]
    exact mul_nonneg (Real.sqrt_nonneg _) hCr0
  let C₁ : ℝ := C + 2 * c1 + c2 + c3
  have hC₁0 : 0 ≤ C₁ := by
    dsimp [C₁]
    exact add_nonneg (add_nonneg (add_nonneg hC0 (mul_nonneg (by norm_num) hc1)) hc2) hc3
  refine ⟨C₁, k + 1, hC₁0, ?_⟩
  filter_upwards [hfreeN, hgradN, hrowN, Filter.eventually_ge_atTop 2] with N hfreeN' hgradN' hrowN' hN2
  intro s hs t ht t' ht'
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hΔ : 0 ≤ t' - t := sub_nonneg.mpr ht'.1
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, le_trans hs.2 hT⟩
  have ht0 : t ∈ softTimeInterval T0 := ⟨le_trans hs.1 ht.1, le_trans ht.2 hT⟩
  have ht'0 : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, le_trans ht'.2 hT⟩
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) := e4_prob0 D
  let μ : Measure Phase := vlasovMeasure f s
  haveI hprobs : IsProbabilityMeasure μ := by dsimp [μ]; exact e4_phys_prob D hs0
  haveI hprobprod : IsProbabilityMeasure (productLaw f s N) := by
    apply isProbabilityMeasure_productLaw
    exact hprobs
  haveI hprob2 : IsProbabilityMeasure (μ.prod μ) := inferInstance
  let d : ℝ := softCutoffScale σ N
  let a : ℝ := exactTruncationScale N
  have ha : 0 < a := by dsimp [a]; exact exactTruncationScale_pos hNpos
  have ha1 : a ≤ 1 := by dsimp [a]; exact exactTruncationScale_le_one hN1
  have hd0 : 0 < d := by dsimp [d]; exact softCutoffScale_pos hNpos
  have hd1 : d ≤ 1 := by dsimp [d]; exact softCutoffScale_le_one D.base.hσ0 hN1
  have hσ1 : σ ≤ 1 := by linarith [D.base.hσ]
  have hlog_le : Real.log (1 / d) ≤ Real.log (N : ℝ) := by
    dsimp [d]; exact log_one_div_softCutoffScale_le D.base.hσ0 hσ1 hN1
  have hlog_nn : 0 ≤ Real.log (1 / d) := by
    dsimp [d]; exact log_one_div_softCutoffScale_nonneg D.base.hσ0 hN1
  have hlog1 : 1 ≤ 1 + Real.log (N : ℝ) := by
    have := Real.log_nonneg hNge; linarith
  have hsqrtlog_le : Real.sqrt (1 + Real.log (1 / d)) ≤ 1 + Real.log (N : ℝ) := by
    have h1 : 1 + Real.log (1 / d) ≤ 1 + Real.log (N : ℝ) := by linarith
    exact (Real.sqrt_le_sqrt h1).trans (sqrt_one_add_log_le hN1)
  let Q : Phase → Phase → ℝ := physIncrementKernel D N s t t'
  let g : Phase → Phase → Pos := beG Q
  let L : Phase → Phase → Pos :=
    fun x y : Phase => regularisedForceKernel 2 χ a f s x y
  let hk : Phase → Phase → ℝ := fun x y => inner ℝ (g x y) (L x y)
  have hgm : Measurable (Function.uncurry g) := by
    dsimp [g, Q, Function.uncurry]
    exact beG_physIncrementKernel_measurable D hs0 ht0 ht'0
  have hLm : Measurable (Function.uncurry L) := by
    dsimp [L, Function.uncurry]
    exact regularisedForceKernel_measurable D hs0 ha
  have hgm' : Measurable (fun p : Phase × Phase => g p.1 p.2) := hgm
  have hLm' : Measurable (fun p : Phase × Phase => L p.1 p.2) := hLm
  have hhm : Measurable (Function.uncurry hk) := by
    dsimp [hk, Function.uncurry]
    exact continuous_inner.measurable.comp (hgm'.prodMk hLm')
  obtain ⟨Cb, hCb0, hCb⟩ := physIncrementKernel_beG_bound D hN1
  let Mg : ℝ := Cb / d ^ 3
  have hMg0 : 0 ≤ Mg := by
    dsimp [Mg]; exact div_nonneg hCb0 (pow_nonneg hd0.le 3)
  have hQg_raw : ∀ z z' : Phase,
      ‖beG (physIncrementKernel D N s t t') z z'‖ ≤ Mg := by
    intro z z'
    dsimp [Mg, d]
    exact hCb s hs0 t ht0 t' ht'0 z z'
  have hQg_bd : ∀ z z' : Phase, ‖g z z'‖ ≤ Mg := by
    intro z z'
    simpa [g, Q] using hQg_raw z z'
  let ML : ℝ := 2 * a ^ (-2 : ℝ)
  have hML0 : 0 ≤ ML := by
    dsimp [ML]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg ha.le _)
  have hL_bd : ∀ x z : Phase, ‖L x z‖ ≤ ML := by
    intro x z
    dsimp [L, ML]
    exact regularisedForceKernel_norm_le D hs0 ha x z
  let A : ℝ := C0 * a ^ (-1 : ℝ)
  have hA0 : 0 ≤ A := by
    dsimp [A]; exact mul_nonneg hC00 (Real.rpow_nonneg ha.le _)
  have hL_row : ∀ x : Phase, ∫ z : Phase, ‖L x z‖ ^ 2 ∂μ ≤ A := by
    intro x
    have h := hC0r a ha ha1 s hs0 x
    have h' : ∫ z : Phase, ‖L x z‖ ^ 2 ∂μ ≤ C0r * a ^ (-1 : ℝ) := by
      dsimp [L, μ]
      exact h
    have hle : C0r ≤ C0 := by dsimp [C0]; linarith [hC0c0]
    exact h'.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ha.le _))
  have hL_col : ∀ z : Phase, ∫ x : Phase, ‖L x z‖ ^ 2 ∂μ ≤ A := by
    intro z
    have h := hC0c a ha ha1 s hs0 z
    have h' : ∫ x : Phase, ‖L x z‖ ^ 2 ∂μ ≤ C0c * a ^ (-1 : ℝ) := by
      dsimp [L, μ]
      exact h
    have hle : C0c ≤ C0 := by dsimp [C0]; linarith [hC0r0]
    exact h'.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ha.le _))
  have hMslice : ∀ w : Phase, ‖fderiv ℝ (fun z : Phase => D.Φ 0 s z) w‖ ≤ M := hMback s hs0
  let G : ℝ := gradL2 (vlasovMeasure f 0) (qKernelD D N s t t')
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  let Rg : ℝ := M ^ 2 * G ^ 2
  have hRg0 : 0 ≤ Rg := mul_nonneg (sq_nonneg M) (sq_nonneg G)
  have hIterInt' : ∫ z : Phase, ∫ z' : Phase, ‖g z z'‖ ^ 2 ∂μ ∂μ ≤ Rg := by
    have h := beG_physIncrementKernel_sq_integral_le D hN1 hs0 ht0 ht'0 hM0 hMslice
    dsimp [g, Q, μ, Rg, G]
    exact h
  have hgm2 : Measurable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) :=
    hgm'.norm.pow_const 2
  have hIntG2 : Integrable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) (μ.prod μ) := by
    refine integrable_bdd_prob hgm2 (C := Mg ^ 2) (fun p => ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hQg_bd p.1 p.2) 2
  have hg_le : ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ) ≤ Rg := by
    rw [integral_prod (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) hIntG2]
    exact hIterInt'
  have hg_cent : ∀ x : Phase, ∫ y : Phase, g x y ∂μ = 0 := by
    intro x
    have h := beG_physIncrementKernel_centred D hN1 hs0 ht0 ht'0 hQg_raw x
    simpa [g, Q, μ] using h
  have hL_cent : ∀ x : Phase, ∫ z : Phase, L x z ∂μ = 0 := by
    intro x
    have h := regularisedForceKernel_centred D hs0 ha x
    simpa [L, μ] using h
  let α : ℝ := ((N : ℝ) - 1) / (N : ℝ)
  have hα0 : 0 ≤ α := by
    dsimp [α]
    exact div_nonneg (by linarith) (Nat.cast_nonneg N)
  have hα1 : α ≤ 1 := by
    dsimp [α]
    calc ((N : ℝ) - 1) / (N : ℝ) ≤ (N : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
      _ = 1 := div_self hNne
  let m : ℝ := min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt d)
  have hm0 : 0 ≤ m := by
    dsimp [m]
    exact le_min (Real.sqrt_nonneg _) (div_nonneg hΔ (Real.sqrt_nonneg _))
  let Efac : ℝ := exactCoulombErrorFactor σ N
  have hEfac0 : 0 ≤ Efac := exactCoulombErrorFactor_nonneg σ N
  let S : ℝ := (1 + Real.log (N : ℝ)) ^ (k + 1) * Efac * m
  have hEfac_m_le_S : Efac * m ≤ S := by
    have hxpow1 : 1 ≤ (1 + Real.log (N : ℝ)) ^ (k + 1) := one_le_pow₀ hlog1
    have hEm0 : 0 ≤ Efac * m := mul_nonneg hEfac0 hm0
    calc Efac * m = 1 * (Efac * m) := (one_mul _).symm
      _ ≤ (1 + Real.log (N : ℝ)) ^ (k + 1) * (Efac * m) :=
          mul_le_mul_of_nonneg_right hxpow1 hEm0
      _ = S := by dsimp [S]; ring
  let ERf : Config N → ℝ := fun W => (N : ℝ)⁻¹ * ∑ i : Fin N, pairRowMean μ hk (W i)
  let ECf : Config N → ℝ := fun W => (N : ℝ)⁻¹ * ∑ i : Fin N, pairColMean μ hk (W i)
  have hERm : Measurable ERf := measurable_empirical_row_e4 (N := N) (μ := μ) (h := hk) hhm
  have hECm : Measurable ECf := measurable_empirical_col_e4 (N := N) (μ := μ) (h := hk) hhm
  have hhb : ∀ x y : Phase, |hk x y| ≤ Mg * ML := by
    intro x y
    dsimp [hk]
    have h1 := abs_real_inner_le_norm (g x y) (L x y)
    exact h1.trans (mul_le_mul (hQg_bd x y) (hL_bd x y) (norm_nonneg _) hMg0)
  have hCbd0 : 0 ≤ Mg * ML := mul_nonneg hMg0 hML0
  have hER_emp : ∫ W : Config N, ERf W ^ 2 ∂(productLaw f s N) ≤
      (N : ℝ)⁻¹ * (4 * A * Rg) := by
    have h := empirical_pairRowMean_dot_sq_le (N := N) hN1 (μ := μ) g L hgm hLm
      hMg0 hML0 hA0 hRg0 hQg_bd hL_bd hIntG2 hg_le hL_row
    rw [show productLaw f s N = Measure.pi (fun _ : Fin N => μ) from rfl]
    simpa [ERf, hk] using h
  have hEC_emp : ∫ W : Config N, ECf W ^ 2 ∂(productLaw f s N) ≤
      (N : ℝ)⁻¹ * (4 * A * Rg) := by
    have h := empirical_pairColMean_dot_sq_le (N := N) hN1 (μ := μ) g L hgm hLm
      hMg0 hML0 hA0 hRg0 hQg_bd hL_bd hIntG2 hg_le hL_col
    rw [show productLaw f s N = Measure.pi (fun _ : Fin N => μ) from rfl]
    simpa [ECf, hk] using h
  let BER : ℝ := 2 * Real.sqrt A * Real.sqrt Rg * (N : ℝ) ^ (-(1 / 2 : ℝ))
  have hBER0 : 0 ≤ BER := by
    dsimp [BER]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hBER_sq : BER ^ 2 = (N : ℝ)⁻¹ * (4 * A * Rg) := by
    dsimp [BER]
    simp only [mul_pow]
    rw [Real.sq_sqrt hA0, Real.sq_sqrt hRg0,
      rpow_neg_half_sq (by exact_mod_cast hNpos)]
    rw [inv_eq_rpow_neg_one (by exact_mod_cast hNpos)]
    norm_num
    ring
  have hER_le : ∫ W : Config N, ERf W ^ 2 ∂(productLaw f s N) ≤ BER ^ 2 := by
    rw [hBER_sq]
    exact hER_emp
  have hER_bd : ∀ W : Config N, |ERf W| ≤ 2 * (Mg * ML) := by
    intro W
    dsimp [ERf]
    refine empiricalMean_abs_le hN1 (C := 2 * (Mg * ML)) ?_ ?_ W
    · exact mul_nonneg (by norm_num) hCbd0
    · intro x
      exact pairRowMean_abs_le hhm hCbd0 hhb x
  have hER_int : Integrable (fun W : Config N => ERf W ^ 2) (productLaw f s N) :=
    integrable_sq_of_abs_le hERm (mul_nonneg (by norm_num) hCbd0) hER_bd
  have hERα_m : Measurable (fun W : Config N => α * ERf W) := hERm.const_mul α
  have hERα_bd : ∀ W : Config N, |α * ERf W| ≤ 2 * (Mg * ML) := by
    intro W
    rw [abs_mul, abs_of_nonneg hα0]
    calc α * |ERf W| ≤ 1 * |ERf W| :=
          mul_le_mul_of_nonneg_right hα1 (abs_nonneg _)
      _ = |ERf W| := one_mul _
      _ ≤ 2 * (Mg * ML) := hER_bd W
  have hERα_int : Integrable (fun W : Config N => (α * ERf W) ^ 2) (productLaw f s N) :=
    integrable_sq_of_abs_le hERα_m (mul_nonneg (by norm_num) hCbd0) hERα_bd
  have hERα_le : ∫ W : Config N, (α * ERf W) ^ 2 ∂(productLaw f s N) ≤ BER ^ 2 := by
    have hpoint : ∀ W : Config N, (α * ERf W) ^ 2 ≤ ERf W ^ 2 := by
      intro W
      have hαsq : α ^ 2 ≤ 1 := by
        calc α ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hα0 hα1 2
          _ = 1 := one_pow 2
      calc (α * ERf W) ^ 2 = α ^ 2 * ERf W ^ 2 := by ring
        _ ≤ 1 * ERf W ^ 2 := mul_le_mul_of_nonneg_right hαsq (sq_nonneg _)
        _ = ERf W ^ 2 := one_mul _
    exact (integral_mono hERα_int hER_int hpoint).trans hER_le
  have hF1 : ∫⁻ W : Config N, ENNReal.ofReal ((α * ERf W) ^ 2)
      ∂(productLaw f s N) ≤ ENNReal.ofReal (BER ^ 2) :=
    lintegral_sq_le_ofReal (fun W : Config N => α * ERf W) (BER ^ 2)
      hERα_m.aemeasurable hERα_int hERα_le
  have hEC_le : ∫ W : Config N, ECf W ^ 2 ∂(productLaw f s N) ≤ BER ^ 2 := by
    rw [hBER_sq]
    exact hEC_emp
  have hEC_bd : ∀ W : Config N, |ECf W| ≤ 2 * (Mg * ML) := by
    intro W
    dsimp [ECf]
    refine empiricalMean_abs_le hN1 (C := 2 * (Mg * ML)) ?_ ?_ W
    · exact mul_nonneg (by norm_num) hCbd0
    · intro y
      exact pairColMean_abs_le hhm hCbd0 hhb y
  have hEC_int : Integrable (fun W : Config N => ECf W ^ 2) (productLaw f s N) :=
    integrable_sq_of_abs_le hECm (mul_nonneg (by norm_num) hCbd0) hEC_bd
  have hECα_m : Measurable (fun W : Config N => α * ECf W) := hECm.const_mul α
  have hECα_bd : ∀ W : Config N, |α * ECf W| ≤ 2 * (Mg * ML) := by
    intro W
    rw [abs_mul, abs_of_nonneg hα0]
    calc α * |ECf W| ≤ 1 * |ECf W| :=
          mul_le_mul_of_nonneg_right hα1 (abs_nonneg _)
      _ = |ECf W| := one_mul _
      _ ≤ 2 * (Mg * ML) := hEC_bd W
  have hECα_int : Integrable (fun W : Config N => (α * ECf W) ^ 2) (productLaw f s N) :=
    integrable_sq_of_abs_le hECα_m (mul_nonneg (by norm_num) hCbd0) hECα_bd
  have hECα_le : ∫ W : Config N, (α * ECf W) ^ 2 ∂(productLaw f s N) ≤ BER ^ 2 := by
    have hpoint : ∀ W : Config N, (α * ECf W) ^ 2 ≤ ECf W ^ 2 := by
      intro W
      have hαsq : α ^ 2 ≤ 1 := by
        calc α ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hα0 hα1 2
          _ = 1 := one_pow 2
      calc (α * ECf W) ^ 2 = α ^ 2 * ECf W ^ 2 := by ring
        _ ≤ 1 * ECf W ^ 2 := mul_le_mul_of_nonneg_right hαsq (sq_nonneg _)
        _ = ECf W ^ 2 := one_mul _
    exact (integral_mono hECα_int hEC_int hpoint).trans hEC_le
  have hF2 : ∫⁻ W : Config N, ENNReal.ofReal ((α * ECf W) ^ 2)
      ∂(productLaw f s N) ≤ ENNReal.ofReal (BER ^ 2) :=
    lintegral_sq_le_ofReal (fun W : Config N => α * ECf W) (BER ^ 2)
      hECα_m.aemeasurable hECα_int hECα_le
  let mc : Phase → Phase → Phase → ℝ :=
    fun x y z => tripleDotKernel g L x y z -
      RieszChaos.ProofsB.inde_q μ (tripleDotKernel g L) y z
  have hindeA_m : Measurable (fun W : Config N => indeA mc N W) := by
    have h := measurable_indeA_mc_e4 (N := N) μ g L hgm hLm
    simpa [mc] using h
  have htriple_emp : ∫ W : Config N, indeA mc N W ^ 2 ∂(productLaw f s N) ≤
      12 * (N : ℝ)⁻¹ * (Rg * A + Rg * A) := by
    have h := tripleDotSum_centred_residual_sq_le hN2 μ g L hgm hLm
      hMg0 hML0 hRg0 hA0 hA0 hQg_bd hL_bd hg_cent hL_cent hIterInt' hL_row hL_col
    rw [show productLaw f s N = Measure.pi (fun _ : Fin N => μ) from rfl]
    simpa [mc] using h
  let Bmc : ℝ := Real.sqrt 24 * Real.sqrt A * Real.sqrt Rg * (N : ℝ) ^ (-(1 / 2 : ℝ))
  have hBmc0 : 0 ≤ Bmc := by
    dsimp [Bmc]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hBmc_sq : Bmc ^ 2 = 12 * (N : ℝ)⁻¹ * (Rg * A + Rg * A) := by
    dsimp [Bmc]
    simp only [mul_pow]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24), Real.sq_sqrt hA0, Real.sq_sqrt hRg0,
      rpow_neg_half_sq (by exact_mod_cast hNpos)]
    rw [inv_eq_rpow_neg_one (by exact_mod_cast hNpos)]
    ring
  have htriple_le : ∫ W : Config N, indeA mc N W ^ 2 ∂(productLaw f s N) ≤ Bmc ^ 2 := by
    rw [hBmc_sq]
    exact htriple_emp
  have hindeA_bd : ∀ W : Config N, |indeA mc N W| ≤ (N : ℝ) * (2 * Mg * ML) := by
    intro W
    have h := indeA_mc_abs_le (N := N) hN1 (μ := μ) (g := g) (L := L)
      hMg0 hML0 hQg_bd hL_bd W
    simpa [mc] using h
  have hCbdN0 : 0 ≤ (N : ℝ) * (2 * Mg * ML) :=
    mul_nonneg (Nat.cast_nonneg N) (mul_nonneg (mul_nonneg (by norm_num) hMg0) hML0)
  have hindeA_int : Integrable (fun W : Config N => indeA mc N W ^ 2) (productLaw f s N) :=
    integrable_sq_of_abs_le hindeA_m hCbdN0 hindeA_bd
  have hF3 : ∫⁻ W : Config N, ENNReal.ofReal ((indeA mc N W) ^ 2) ∂(productLaw f s N)
      ≤ ENNReal.ofReal (Bmc ^ 2) :=
    lintegral_sq_le_ofReal (fun W : Config N => indeA mc N W) (Bmc ^ 2)
      hindeA_m.aemeasurable hindeA_int htriple_le
  let Mrow : ℝ := Cr * min (Real.sqrt ((t' - t) * (1 + Real.log (1 / d))))
    ((t' - t) / Real.sqrt d)
  have hMrow0 : 0 ≤ Mrow := by
    dsimp [Mrow]
    refine mul_nonneg hCr0 ?_
    exact le_min (Real.sqrt_nonneg _) (div_nonneg hΔ (Real.sqrt_nonneg _))
  have hrowM : rowSupL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤ Mrow := by
    dsimp [Mrow, d]
    exact hrowN' s hs t ht t' ht'
  let pairing : ℝ := kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
    (regularisedPulledBackKernel 2 χ a f D.Φ s)
  have hqK2 : ∫ p : Phase × Phase, qKernelD D N s t t' p.1 p.2 ^ 2
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ Mrow ^ 2 :=
    qKernelD_sq_integral_le_rowSup D hN1 hs0 ht0 ht'0 hrowM
  have hreg_bound : ∫ p : Phase × Phase,
      regularisedPulledBackKernel 2 χ a f D.Φ s p.1 p.2 ^ 2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ Creg * a ^ (-1 : ℝ) :=
    hregN s hs0 a ha ha1
  have hpair_sq : pairing ^ 2 ≤
      (∫ p : Phase × Phase, qKernelD D N s t t' p.1 p.2 ^ 2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) * (Creg * a ^ (-1 : ℝ)) := by
    have h := kernelPairing_qKernelD_sq_le D hN1 hs0 ht0 ht'0 ha
      (mul_nonneg hCreg0 (Real.rpow_nonneg ha.le _)) hreg_bound
    simpa [pairing] using h
  have hpair_sq2 : pairing ^ 2 ≤ Mrow ^ 2 * (Creg * a ^ (-1 : ℝ)) :=
    hpair_sq.trans (mul_le_mul_of_nonneg_right hqK2
      (mul_nonneg hCreg0 (Real.rpow_nonneg ha.le _)))
  let Bpair : ℝ := Real.sqrt Creg * Real.sqrt (a ^ (-1 : ℝ)) * Mrow * (N : ℝ)⁻¹
  have hBpair0 : 0 ≤ Bpair := by
    dsimp [Bpair]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hMrow0)
      (inv_nonneg.mpr (Nat.cast_nonneg N))
  have hBpair_sq : Bpair ^ 2 = Mrow ^ 2 * (Creg * a ^ (-1 : ℝ)) * ((N : ℝ)⁻¹) ^ 2 := by
    dsimp [Bpair]
    simp only [mul_pow]
    rw [Real.sq_sqrt hCreg0, Real.sq_sqrt (Real.rpow_nonneg ha.le _)]
    ring
  have hpair_term_sq : (pairing / (N : ℝ)) ^ 2 = pairing ^ 2 * ((N : ℝ)⁻¹) ^ 2 := by
    rw [div_eq_mul_inv, mul_pow]
  have hpair_int_bound : ∫ _Z : Config N, (pairing / (N : ℝ)) ^ 2 ∂(productLaw f s N)
      ≤ Bpair ^ 2 := by
    rw [integral_const, probReal_univ]
    simp only [one_smul]
    rw [hpair_term_sq, hBpair_sq]
    exact mul_le_mul_of_nonneg_right hpair_sq2 (sq_nonneg _)
  have hpair_m : Measurable (fun _Z : Config N => pairing / (N : ℝ)) := measurable_const
  have hF4 : ∫⁻ Z : Config N, ENNReal.ofReal ((pairing / (N : ℝ)) ^ 2)
      ∂(productLaw f s N) ≤ ENNReal.ofReal (Bpair ^ 2) :=
    lintegral_sq_le_ofReal (fun _Z : Config N => pairing / (N : ℝ)) (Bpair ^ 2)
      hpair_m.aemeasurable (integrable_const _) hpair_int_bound
  obtain ⟨hRmeas, hRlin⟩ := hfreeN' s hs t ht t' ht'
  have hF0 : ∫⁻ Z : Config N,
      ENNReal.ofReal ((physIncFreeQuadRemainder D T N s t t' Z) ^ 2)
        ∂(productLaw f s N) ≤
      ENNReal.ofReal ((C * (1 + Real.log (N : ℝ)) ^ k * Efac * m) ^ 2) := by
    simpa [Efac, m, d] using hRlin
  let B : Fin 5 → ℝ := ![C * (1 + Real.log (N : ℝ)) ^ k * Efac * m,
    BER, BER, Bmc, Bpair]
  have hB0n : 0 ≤ C * (1 + Real.log (N : ℝ)) ^ k * Efac * m := by
    have hx0 : 0 ≤ (1 + Real.log (N : ℝ)) ^ k := pow_nonneg (by linarith) k
    exact mul_nonneg (mul_nonneg (mul_nonneg hC0 hx0) hEfac0) hm0
  have hBnonneg : ∀ i : Fin 5, 0 ≤ B i := by
    intro i
    fin_cases i
    · simpa [B] using hB0n
    · simpa [B] using hBER0
    · simpa [B] using hBER0
    · simpa [B] using hBmc0
    · simpa [B] using hBpair0
  let piece : Fin 5 → Config N → ℝ :=
    ![fun Z => physIncFreeQuadRemainder D T N s t t' Z,
      fun Z => α * ERf Z,
      fun Z => α * ECf Z,
      fun Z => indeA mc N Z,
      fun _Z => pairing / (N : ℝ)]
  have hfm : ∀ i : Fin 5, AEMeasurable (piece i) (productLaw f s N) := by
    intro i
    fin_cases i
    · simpa [piece] using hRmeas
    · simpa [piece] using hERα_m.aemeasurable
    · simpa [piece] using hECα_m.aemeasurable
    · simpa [piece] using hindeA_m.aemeasurable
    · simpa [piece] using (show AEMeasurable (fun _Z : Config N => pairing / (N : ℝ))
          (productLaw f s N) from hpair_m.aemeasurable)
  have hF : ∀ i : Fin 5, ∫⁻ Z : Config N, ENNReal.ofReal ((piece i Z) ^ 2)
      ∂(productLaw f s N) ≤ ENNReal.ofReal ((B i) ^ 2) := by
    intro i
    fin_cases i
    · simpa [piece, B] using hF0
    · simpa [piece, B] using hF1
    · simpa [piece, B] using hF2
    · simpa [piece, B] using hF3
    · simpa [piece, B] using hF4
  have hsum_l2 := lintegral_sum_sq_le_of_abs (μ := productLaw f s N) piece hfm B hBnonneg hF
  have hpow_le : (1 + Real.log (N : ℝ)) ^ k ≤ (1 + Real.log (N : ℝ)) ^ (k + 1) :=
    pow_le_pow_right₀ hlog1 (Nat.le_succ k)
  have hB0_le : C * (1 + Real.log (N : ℝ)) ^ k * Efac * m ≤ C * S := by
    dsimp [S]
    calc C * (1 + Real.log (N : ℝ)) ^ k * Efac * m
        ≤ C * (1 + Real.log (N : ℝ)) ^ (k + 1) * Efac * m := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hEfac0) hm0
          exact mul_le_mul_of_nonneg_left hpow_le hC0
      _ = C * ((1 + Real.log (N : ℝ)) ^ (k + 1) * Efac * m) := by ring
  have hsqrtA : Real.sqrt A = Real.sqrt C0 * a ^ (-(1 / 2 : ℝ)) := by
    dsimp [A]
    rw [Real.sqrt_mul hC00, sqrt_rpow_neg_one_eq ha]
  have hsqrtRg : Real.sqrt Rg = M * G := by
    dsimp [Rg]
    rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM0, Real.sqrt_sq hG0]
  have hgradG : G ≤ Cg * (1 / d) * m := by
    dsimp [G, d, m]
    exact hgradN' s hs t ht t' ht'
  have hK0 : 0 ≤ 2 * Real.sqrt C0 * a ^ (-(1 / 2 : ℝ)) * M *
      (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Real.sqrt_nonneg _)) (Real.rpow_nonneg ha.le _)) hM0)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hstepA : BER ≤ 2 * Real.sqrt C0 * a ^ (-(1 / 2 : ℝ)) * M *
      (Cg * (1 / d) * m) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp [BER]
    rw [hsqrtA, hsqrtRg]
    calc 2 * (Real.sqrt C0 * a ^ (-(1 / 2 : ℝ))) * (M * G) *
          (N : ℝ) ^ (-(1 / 2 : ℝ))
        = (2 * Real.sqrt C0 * a ^ (-(1 / 2 : ℝ)) * M *
            (N : ℝ) ^ (-(1 / 2 : ℝ))) * G := by ring
      _ ≤ (2 * Real.sqrt C0 * a ^ (-(1 / 2 : ℝ)) * M *
            (N : ℝ) ^ (-(1 / 2 : ℝ))) * (Cg * (1 / d) * m) :=
          mul_le_mul_of_nonneg_left hgradG hK0
      _ = 2 * Real.sqrt C0 * a ^ (-(1 / 2 : ℝ)) * M *
            (Cg * (1 / d) * m) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  have ht1_eq : 2 * Real.sqrt C0 * a ^ (-(1 / 2 : ℝ)) * M *
      (Cg * (1 / d) * m) * (N : ℝ) ^ (-(1 / 2 : ℝ)) =
        c1 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * d ^ (-1 : ℝ) * a ^ (-(1 / 2 : ℝ)) * m) := by
    dsimp [c1]
    have h1d : (1 / d : ℝ) = d ^ (-1 : ℝ) := by
      rw [one_div, inv_eq_rpow_neg_one hd0]
    rw [h1d]
    ring
  have ht1_le_Efac : (N : ℝ) ^ (-(1 / 2 : ℝ)) * d ^ (-1 : ℝ) * a ^ (-(1 / 2 : ℝ)) ≤ Efac := by
    dsimp [Efac, exactCoulombErrorFactor, d, a]
    have ha' : 0 ≤ exactTruncationScale N := exactTruncationScale_nonneg N
    have h2 : 0 ≤ (N : ℝ) ^ (-1 : ℝ) * (softCutoffScale σ N) ^ (-3 : ℝ) *
        (exactTruncationScale N) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        (Real.rpow_nonneg (softCutoffScale_pos hNpos).le _))
        (Real.rpow_nonneg ha' _)
    linarith
  have hBER_le_E : BER ≤ c1 * (Efac * m) := by
    calc BER
        ≤ 2 * Real.sqrt C0 * a ^ (-(1 / 2 : ℝ)) * M *
            (Cg * (1 / d) * m) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := hstepA
      _ = c1 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * d ^ (-1 : ℝ) * a ^ (-(1 / 2 : ℝ)) * m) := ht1_eq
      _ = c1 * (((N : ℝ) ^ (-(1 / 2 : ℝ)) * d ^ (-1 : ℝ) * a ^ (-(1 / 2 : ℝ))) * m) := by ring
      _ ≤ c1 * (Efac * m) := by
          apply mul_le_mul_of_nonneg_left ?_ hc1
          exact mul_le_mul_of_nonneg_right ht1_le_Efac hm0
  have hBER_le_S : BER ≤ c1 * S :=
    hBER_le_E.trans (mul_le_mul_of_nonneg_left hEfac_m_le_S hc1)
  have hBmc_le_E : Bmc ≤ c2 * (Efac * m) := by
    have hr : 0 ≤ Real.sqrt 24 / 2 := div_nonneg (Real.sqrt_nonneg 24) (by norm_num)
    calc Bmc = (Real.sqrt 24 / 2) * BER := by dsimp [Bmc, BER]; ring
      _ ≤ (Real.sqrt 24 / 2) * (c1 * (Efac * m)) :=
          mul_le_mul_of_nonneg_left hBER_le_E hr
      _ = c2 * (Efac * m) := by dsimp [c2, c1]; ring
  have hBmc_le_S : Bmc ≤ c2 * S :=
    hBmc_le_E.trans (mul_le_mul_of_nonneg_left hEfac_m_le_S hc2)
  have hminRow_le : min (Real.sqrt ((t' - t) * (1 + Real.log (1 / d))))
      ((t' - t) / Real.sqrt d) ≤ Real.sqrt (1 + Real.log (1 / d)) * m := by
    dsimp [m]
    exact min_sqrt_mul_le hΔ hlog_nn hd0
  have hMrow_le : Mrow ≤ Cr * (Real.sqrt (1 + Real.log (1 / d)) * m) := by
    dsimp [Mrow]
    exact mul_le_mul_of_nonneg_left hminRow_le hCr0
  have hsqrt_a_inv : Real.sqrt (a ^ (-1 : ℝ)) = a ^ (-(1 / 2 : ℝ)) := sqrt_rpow_neg_one_eq ha
  have hBpair_le1 : Bpair ≤ Real.sqrt Creg * a ^ (-(1 / 2 : ℝ)) *
      (Cr * (Real.sqrt (1 + Real.log (1 / d)) * m)) * (N : ℝ)⁻¹ := by
    dsimp [Bpair]
    rw [hsqrt_a_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMrow_le
        (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ha.le _)))
      (inv_nonneg.mpr (Nat.cast_nonneg N))
  have hdneg3 : 1 ≤ d ^ (-3 : ℝ) := by
    rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg hd0.le]
    rw [one_le_inv₀ (Real.rpow_pos_of_pos hd0 3)]
    have hd3r : d ^ (3 : ℝ) ≤ 1 := by
      have h := Real.rpow_le_rpow hd0.le hd1 (show (0 : ℝ) ≤ 3 by norm_num)
      simpa using h
    exact hd3r
  have hNa_le : (N : ℝ)⁻¹ * a ^ (-(1 / 2 : ℝ)) ≤
      (N : ℝ)⁻¹ * d ^ (-3 : ℝ) * a ^ (-(1 / 2 : ℝ)) := by
    have hNinv0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
    have ha0' : 0 ≤ a ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ha.le _
    calc (N : ℝ)⁻¹ * a ^ (-(1 / 2 : ℝ)) = (N : ℝ)⁻¹ * 1 * a ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ (N : ℝ)⁻¹ * d ^ (-3 : ℝ) * a ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdneg3 hNinv0) ha0'
  have ht2_le_Efac : (N : ℝ) ^ (-1 : ℝ) * d ^ (-3 : ℝ) * a ^ (-(1 / 2 : ℝ)) ≤ Efac := by
    dsimp [Efac, exactCoulombErrorFactor, d, a]
    have ha' : 0 ≤ exactTruncationScale N := exactTruncationScale_nonneg N
    have h1 : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * (softCutoffScale σ N) ^ (-1 : ℝ) *
        (exactTruncationScale N) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        (Real.rpow_nonneg (softCutoffScale_pos hNpos).le _))
        (Real.rpow_nonneg ha' _)
    linarith
  have hX0 : 0 ≤ (1 + Real.log (N : ℝ)) * m := mul_nonneg (by linarith) hm0
  have hBpair_le2 : Real.sqrt Creg * a ^ (-(1 / 2 : ℝ)) *
      (Cr * (Real.sqrt (1 + Real.log (1 / d)) * m)) * (N : ℝ)⁻¹ ≤
        c3 * ((1 + Real.log (N : ℝ)) * Efac * m) := by
    have hstep1 : Real.sqrt Creg * a ^ (-(1 / 2 : ℝ)) *
        (Cr * (Real.sqrt (1 + Real.log (1 / d)) * m)) * (N : ℝ)⁻¹ ≤
        Real.sqrt Creg * a ^ (-(1 / 2 : ℝ)) *
          (Cr * ((1 + Real.log (N : ℝ)) * m)) * (N : ℝ)⁻¹ := by
      apply mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
      apply mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ha.le _))
      apply mul_le_mul_of_nonneg_left ?_ hCr0
      exact mul_le_mul_of_nonneg_right hsqrtlog_le hm0
    have hstep2 : Real.sqrt Creg * a ^ (-(1 / 2 : ℝ)) *
        (Cr * ((1 + Real.log (N : ℝ)) * m)) * (N : ℝ)⁻¹ =
        (Real.sqrt Creg * Cr) * ((1 + Real.log (N : ℝ)) * m) *
          ((N : ℝ)⁻¹ * a ^ (-(1 / 2 : ℝ))) := by ring
    have hstep3 : (Real.sqrt Creg * Cr) * ((1 + Real.log (N : ℝ)) * m) *
        ((N : ℝ)⁻¹ * a ^ (-(1 / 2 : ℝ))) ≤
        (Real.sqrt Creg * Cr) * ((1 + Real.log (N : ℝ)) * m) * Efac := by
      apply mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCr0) hX0)
      have hNinv_eq : (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) :=
        inv_eq_rpow_neg_one (by exact_mod_cast hNpos)
      have ht2_le_Efac_inv : (N : ℝ)⁻¹ * d ^ (-3 : ℝ) * a ^ (-(1 / 2 : ℝ)) ≤ Efac := by
        simpa [hNinv_eq] using ht2_le_Efac
      exact hNa_le.trans ht2_le_Efac_inv
    calc Real.sqrt Creg * a ^ (-(1 / 2 : ℝ)) *
          (Cr * (Real.sqrt (1 + Real.log (1 / d)) * m)) * (N : ℝ)⁻¹
        ≤ Real.sqrt Creg * a ^ (-(1 / 2 : ℝ)) *
            (Cr * ((1 + Real.log (N : ℝ)) * m)) * (N : ℝ)⁻¹ := hstep1
      _ = (Real.sqrt Creg * Cr) * ((1 + Real.log (N : ℝ)) * m) *
            ((N : ℝ)⁻¹ * a ^ (-(1 / 2 : ℝ))) := hstep2
      _ ≤ (Real.sqrt Creg * Cr) * ((1 + Real.log (N : ℝ)) * m) * Efac := hstep3
      _ = c3 * ((1 + Real.log (N : ℝ)) * Efac * m) := by dsimp [c3]; ring
  have hBpair_le_S : Bpair ≤ c3 * S := by
    have hXpow : (1 + Real.log (N : ℝ)) ≤ (1 + Real.log (N : ℝ)) ^ (k + 1) := by
      have h := pow_le_pow_right₀ hlog1 (show 1 ≤ k + 1 by omega)
      simpa using h
    have hX_m_le : (1 + Real.log (N : ℝ)) * Efac * m ≤ S := by
      dsimp [S]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXpow hEfac0) hm0
    exact (hBpair_le1.trans hBpair_le2).trans (mul_le_mul_of_nonneg_left hX_m_le hc3)
  have hBsum_le : ∑ i : Fin 5, B i ≤ C₁ * S := by
    rw [Fin.sum_univ_five]
    simp only [B]
    calc C * (1 + Real.log (N : ℝ)) ^ k * Efac * m + BER + BER + Bmc + Bpair
        ≤ C * S + c1 * S + c1 * S + c2 * S + c3 * S :=
          add_le_add (add_le_add (add_le_add (add_le_add hB0_le hBER_le_S)
            hBER_le_S) hBmc_le_S) hBpair_le_S
      _ = C₁ * S := by dsimp [C₁]; ring
  have hsum_eq : ∀ Z : Config N, (∑ i : Fin 5, piece i Z) =
      exactCoulombBackwardErrorTruncated D T N s t' Z -
        exactCoulombBackwardErrorTruncated D T N s t Z := by
    intro Z
    have hd := exactCoulombBackwardErrorTruncated_sub_eq_five D hN2 hTpos hT hs ht ht' hQg_bd Z
    dsimp only at hd
    rw [hd]
    rw [Fin.sum_univ_five]
    simp [piece, α, ERf, ECf, mc, pairing, hk, L, g, Q, μ, a]
  have hmain : ∫⁻ Z : Config N,
      ENNReal.ofReal ((exactCoulombBackwardErrorTruncated D T N s t' Z -
        exactCoulombBackwardErrorTruncated D T N s t Z) ^ 2) ∂(productLaw f s N) ≤
      ENNReal.ofReal ((C₁ * S) ^ 2) := by
    have hfun : (fun Z : Config N => ENNReal.ofReal
        ((exactCoulombBackwardErrorTruncated D T N s t' Z -
          exactCoulombBackwardErrorTruncated D T N s t Z) ^ 2)) =
        fun Z : Config N => ENNReal.ofReal ((∑ i : Fin 5, piece i Z) ^ 2) := by
      funext Z
      rw [← hsum_eq Z]
    rw [hfun]
    calc ∫⁻ Z : Config N, ENNReal.ofReal ((∑ i : Fin 5, piece i Z) ^ 2)
          ∂(productLaw f s N)
        ≤ ENNReal.ofReal ((∑ i : Fin 5, B i) ^ 2) := hsum_l2
      _ ≤ ENNReal.ofReal ((C₁ * S) ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hBnonneg i) hBsum_le 2
  have harg : C₁ * S = C₁ * (1 + Real.log (N : ℝ)) ^ (k + 1) *
      exactCoulombErrorFactor σ N *
        min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
    dsimp [S, Efac, m, d]
    ring
  rw [← harg]
  exact hmain


end RieszChaos.ProofsB.E4Inc
