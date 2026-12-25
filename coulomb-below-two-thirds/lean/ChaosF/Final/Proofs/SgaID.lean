module

public import ChaosF.Final.Proofs.SgaIC
public import ChaosF.Final.Proofs.SgaIA
public import ChaosF.Final.Proofs.FluxEq

/-! # Job S-A, A4 step 2-3 (prefix `sgi_`): marginals and the time-fixed identity

* `sgi_marg`: exchangeability, `E[N^-1 sum_i h(Z_i(u))] = int h dg_u` for bounded measurable `h`.
* `sgi_fixed`: `int X_u dP = int <A,J_u> + int <A, E_N - E> dg_u + int K*J dg_u - int (K*J) f_u`
  (`sga_A1` for the force term, `sgi_marg` for the others). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- Averages of uniformly bounded measurable functions of the particles are integrable. -/
lemma sgi_avg_int {N : ℕ} (hN0 : 0 < N) (P : Measure (Config N)) [IsFiniteMeasure P] (g : Fin N → Config N → ℝ)
    (hg : ∀ i, Measurable (g i)) (c : ℝ) (hc : ∀ i Z, ‖g i Z‖ ≤ c) :
    Integrable (fun Z : Config N => (N : ℝ)⁻¹ * ∑ i, g i Z) P :=
  sgi_int_bdd ((Finset.measurable_sum _ fun i _ => hg i).const_mul _) c
    (fun Z => sgi_avg_bound hN0 (fun i => g i Z) c (fun i => hc i Z))

/-- Exchangeability of the particles and `fe_int_first_base`: `E[N^-1 sum_i h(Z_i(u))] = int h dg_u`. -/
theorem sgi_marg (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) (u : ℝ) (h : Phase → ℝ) (hh : Measurable h)
    (B : ℝ) (hB : ∀ z, ‖h z‖ ≤ B) :
    ∫ Z, (N : ℝ)⁻¹ * ∑ i : Fin N, h (particleFlow ζ β u Z i) ∂(productLaw f 0 N) =
      ∫ z, h z ∂(firstMarginal (N := N) ζ β f u (by omega)) := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : 0 < N := by omega
  have hPr : IsProbabilityMeasure (productLaw f 0 N) := tag_productLaw_probB hf N
  have hflow : Measurable (particleFlow (N := N) ζ β u) := sgi_flow_meas ζ hζ β hN1 u
  have hi : ∀ i : Fin N, ∫ Z, h (particleFlow ζ β u Z i) ∂(productLaw f 0 N) =
      ∫ Z, h (particleFlow ζ β u Z ⟨0, hN0⟩) ∂(productLaw f 0 N) := by
    intro i
    have hPL : ∀ j : Fin N, ∫ Z, h (particleFlow ζ β u Z j) ∂(productLaw f 0 N) =
        ∫ Y, h (Y j) ∂(particleLaw (N := N) ζ β f u) := by
      intro j
      exact (integral_map (φ := particleFlow ζ β u) (f := fun Y : Config N => h (Y j)) hflow.aemeasurable
        (hh.comp (measurable_pi_apply j)).aestronglyMeasurable).symm
    rw [hPL i, hPL ⟨0, hN0⟩]
    have hσ := sgi_exch ζ hζ β (f := f) hN1 u (Equiv.swap i ⟨0, hN0⟩)
    have hπ : Measurable (fun Y : Config N => fun k => Y (Equiv.swap i ⟨0, hN0⟩ k)) :=
      Measurable.of_eval (fun k => measurable_pi_apply _)
    have e := integral_map (μ := particleLaw (N := N) ζ β f u) (f := fun Y : Config N => h (Y ⟨0, hN0⟩))
      hπ.aemeasurable (hh.comp (measurable_pi_apply (⟨0, hN0⟩ : Fin N))).aestronglyMeasurable
    rw [hσ] at e
    simp only [Equiv.swap_apply_right] at e
    exact e.symm
  have hbdd : ∀ i : Fin N, Integrable (fun Z : Config N => h (particleFlow ζ β u Z i)) (productLaw f 0 N) :=
    fun i => sgi_int_bdd (hh.comp ((measurable_pi_apply i).comp hflow)) B (fun Z => hB _)
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ (fun i _ => hbdd i)]
  rw [Finset.sum_congr rfl (fun i _ => hi i), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  exact (fe_int_first_base ζ β hζ hf hN1 hN0 u h hh).symm

/-- The time-fixed identity for the integrand `X_u`, from `sga_A1` (flux identity) and `sgi_marg`. -/
theorem sgi_fixed (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K : ℝ) (hT : 0 < T)
    (hpad : 0 < pad) (f φ : ℝ → Phase → ℝ) (hf : BaseData T pad C₀ c₀ f) (hφ : WeakTest T pad K φ)
    {N : ℕ} (hN : 2 ≤ N) (J : ℝ → Phase → Pos) (hJ : sgaIsFlux ζ β T f N hN J) (u : ℝ) (hu : u ∈ Icc 0 T)
    (hIE : Integrable (fun z : Phase => fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1)
      (firstMarginal (N := N) ζ β f u (by omega))) :
    ∫ Z, sgiX ζ β f φ u Z ∂(productLaw f 0 N) =
      (∫ z, inner ℝ (velocityGrad φ u z) (J u z)) +
        (∫ z, inner ℝ (velocityGrad φ u z) (fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1)
          ∂(firstMarginal (N := N) ζ β f u (by omega))) +
        (∫ z, kernelConvolution (testCurrent f φ u) z.1 ∂(firstMarginal (N := N) ζ β f u (by omega))) -
        ∫ z, kernelConvolution (testCurrent f φ u) z.1 * f u z := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : 0 < N := by omega
  have hK0 : 0 ≤ K := hφ.K_pos.le
  have hPr : IsProbabilityMeasure (productLaw f 0 N) := tag_productLaw_probB hf N
  have hdgF : IsFiniteMeasure (firstMarginal (N := N) ζ β f u (by omega)) := by
    unfold firstMarginal particleLaw
    infer_instance
  have hwin : u ∈ paddedWindow T pad := ⟨by linarith [hu.1, hpad], by linarith [hu.2, hpad]⟩
  have hflow : Measurable (particleFlow (N := N) ζ β u) := sgi_flow_meas ζ hζ β hN1 u
  obtain ⟨hcont, hbd⟩ := sgi_grad_bd hpad hφ u hu
  have hAm : Measurable (fun z : Phase => velocityGrad φ u z) := hcont.measurable
  have hA1 := ChaosF.sga_A1 ζ hζ β hβ T pad C₀ c₀ f hf N hN J hJ u hu (fun z => velocityGrad φ u z) hAm K hbd
  -- single-variable pieces
  have hEm : Measurable (fun z : Phase => E f u z.1) := (wrm_E_meas hf hwin).comp measurable_fst
  have hKm : Measurable (fun z : Phase => kernelConvolution (testCurrent f φ u) z.1) :=
    (wrm_conv_meas wc2_K_meas (wc3_J_meas hf hφ hwin)).comp measurable_fst
  have hEA : Measurable (fun z : Phase => inner ℝ (E f u z.1) (velocityGrad φ u z)) :=
    Measurable.inner (𝕜 := ℝ) hEm hAm
  have hEAb : ∀ z : Phase, ‖inner ℝ (E f u z.1) (velocityGrad φ u z)‖ ≤ C₀ * K := fun z =>
    (norm_inner_le_norm _ _).trans (mul_le_mul (wrm_E_bound hf hwin z.1) (hbd z) (norm_nonneg _) hf.C_pos.le)
  obtain ⟨BK, hBK⟩ : ∃ BK : ℝ, ∀ x : Pos, |kernelConvolution (testCurrent f φ u) x| ≤ BK :=
    ⟨_, fun x => by
      have h := win_KJ_bound hf hφ hT hpad u x
      rw [win_cl_eq hu] at h
      exact h⟩
  -- particle-wise measurability and bounds
  have hFm : ∀ i : Fin N, Measurable (fun Z : Config N => newtonForce ζ β (particleFlow ζ β u Z) i) :=
    fun i => (sgi_force_meas_i ζ β hζ hN0 i).comp hflow
  have hAi : ∀ i : Fin N, Measurable (fun Z : Config N => velocityGrad φ u (particleFlow ζ β u Z i)) :=
    fun i => hAm.comp ((measurable_pi_apply i).comp hflow)
  have hGm : ∀ i : Fin N, Measurable (fun Z : Config N =>
      inner ℝ (velocityGrad φ u (particleFlow ζ β u Z i)) (newtonForce ζ β (particleFlow ζ β u Z) i)) :=
    fun i => Measurable.inner (𝕜 := ℝ) (hAi i) (hFm i)
  have hEi : ∀ i : Fin N, Measurable (fun Z : Config N =>
      inner ℝ (E f u (particleFlow ζ β u Z i).1) (velocityGrad φ u (particleFlow ζ β u Z i))) :=
    fun i => hEA.comp ((measurable_pi_apply i).comp hflow)
  have hKi : ∀ i : Fin N, Measurable (fun Z : Config N =>
      kernelConvolution (testCurrent f φ u) (particleFlow ζ β u Z i).1) :=
    fun i => hKm.comp ((measurable_pi_apply i).comp hflow)
  have hGb : ∀ (i : Fin N) (Z : Config N), ‖inner ℝ (velocityGrad φ u (particleFlow ζ β u Z i))
      (newtonForce ζ β (particleFlow ζ β u Z) i)‖ ≤ K * (3 * (N : ℝ) ^ 2) := fun i Z =>
    (norm_inner_le_norm _ _).trans (mul_le_mul (hbd _) (sga_force hζ hβ hN _ i) (norm_nonneg _) hK0)
  have hKb : ∀ (i : Fin N) (Z : Config N), ‖kernelConvolution (testCurrent f φ u) (particleFlow ζ β u Z i).1‖ ≤ BK := fun i Z => by
    rw [Real.norm_eq_abs]; exact hBK _
  have hEb : ∀ (i : Fin N) (Z : Config N), ‖inner ℝ (E f u (particleFlow ζ β u Z i).1) (velocityGrad φ u (particleFlow ζ β u Z i))‖
      ≤ C₀ * K := fun i Z => hEAb _
  -- the three averages are integrable
  have iA := sgi_avg_int hN0 (productLaw f 0 N)
    (fun i Z => inner ℝ (velocityGrad φ u (particleFlow ζ β u Z i)) (newtonForce ζ β (particleFlow ζ β u Z) i))
    hGm _ hGb
  have iE := sgi_avg_int hN0 (productLaw f 0 N)
    (fun i Z => inner ℝ (E f u (particleFlow ζ β u Z i).1) (velocityGrad φ u (particleFlow ζ β u Z i)))
    hEi _ hEb
  have iK := sgi_avg_int hN0 (productLaw f 0 N)
    (fun i Z => kernelConvolution (testCurrent f φ u) (particleFlow ζ β u Z i).1) hKi _ hKb
  -- the marginal identities
  have mE : ∫ Z, (N : ℝ)⁻¹ * ∑ i : Fin N, inner ℝ (E f u (particleFlow ζ β u Z i).1)
      (velocityGrad φ u (particleFlow ζ β u Z i)) ∂(productLaw f 0 N) =
      ∫ z, inner ℝ (E f u z.1) (velocityGrad φ u z) ∂(firstMarginal (N := N) ζ β f u (by omega)) :=
    sgi_marg ζ hζ β hf hN u (fun z => inner ℝ (E f u z.1) (velocityGrad φ u z)) hEA (C₀ * K) hEAb
  have mK : ∫ Z, (N : ℝ)⁻¹ * ∑ i : Fin N, kernelConvolution (testCurrent f φ u) (particleFlow ζ β u Z i).1
      ∂(productLaw f 0 N) =
      ∫ z, kernelConvolution (testCurrent f φ u) z.1 ∂(firstMarginal (N := N) ζ β f u (by omega)) :=
    sgi_marg ζ hζ β hf hN u (fun z => kernelConvolution (testCurrent f φ u) z.1) hKm BK
      (fun z => by rw [Real.norm_eq_abs]; exact hBK _)
  -- the integrand, split into its parts
  have hsplit : ∀ Z : Config N, sgiX ζ β f φ u Z =
      (N : ℝ)⁻¹ * ∑ i : Fin N, inner ℝ (velocityGrad φ u (particleFlow ζ β u Z i)) (newtonForce ζ β (particleFlow ζ β u Z) i)
      - (N : ℝ)⁻¹ * ∑ i : Fin N, inner ℝ (E f u (particleFlow ζ β u Z i).1) (velocityGrad φ u (particleFlow ζ β u Z i))
      + (N : ℝ)⁻¹ * ∑ i : Fin N, kernelConvolution (testCurrent f φ u) (particleFlow ζ β u Z i).1
      - ∫ z : Phase, kernelConvolution (testCurrent f φ u) z.1 * f u z := by
    intro Z
    unfold sgiX
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hI : ∫ Z, sgiX ζ β f φ u Z ∂(productLaw f 0 N) =
      (∫ Z, (N : ℝ)⁻¹ * ∑ i : Fin N, inner ℝ (velocityGrad φ u (particleFlow ζ β u Z i))
          (newtonForce ζ β (particleFlow ζ β u Z) i) ∂(productLaw f 0 N))
      - (∫ Z, (N : ℝ)⁻¹ * ∑ i : Fin N, inner ℝ (E f u (particleFlow ζ β u Z i).1)
          (velocityGrad φ u (particleFlow ζ β u Z i)) ∂(productLaw f 0 N))
      + (∫ Z, (N : ℝ)⁻¹ * ∑ i : Fin N, kernelConvolution (testCurrent f φ u) (particleFlow ζ β u Z i).1
          ∂(productLaw f 0 N))
      - ∫ z : Phase, kernelConvolution (testCurrent f φ u) z.1 * f u z := by
    have iAE : Integrable (fun Z : Config N => (N : ℝ)⁻¹ * ∑ i : Fin N,
        inner ℝ (velocityGrad φ u (particleFlow ζ β u Z i)) (newtonForce ζ β (particleFlow ζ β u Z) i)
        - (N : ℝ)⁻¹ * ∑ i : Fin N, inner ℝ (E f u (particleFlow ζ β u Z i).1)
          (velocityGrad φ u (particleFlow ζ β u Z i))) (productLaw f 0 N) := iA.sub iE
    have iAEK : Integrable (fun Z : Config N => (N : ℝ)⁻¹ * ∑ i : Fin N,
        inner ℝ (velocityGrad φ u (particleFlow ζ β u Z i)) (newtonForce ζ β (particleFlow ζ β u Z) i)
        - (N : ℝ)⁻¹ * ∑ i : Fin N, inner ℝ (E f u (particleFlow ζ β u Z i).1)
          (velocityGrad φ u (particleFlow ζ β u Z i))
        + (N : ℝ)⁻¹ * ∑ i : Fin N, kernelConvolution (testCurrent f φ u) (particleFlow ζ β u Z i).1)
        (productLaw f 0 N) := iAE.add iK
    simp only [hsplit]
    rw [integral_sub iAEK (integrable_const _), integral_add iAE iK, integral_sub iA iE, MeasureTheory.integral_const]
    simp
  -- the flux term, split into the mean-field part and the field part
  have hw : Integrable (fun z : Phase => inner ℝ (velocityGrad φ u z)
      (fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1)) (firstMarginal (N := N) ζ β f u (by omega)) := by
    refine Integrable.mono' (hIE.norm.const_mul K)
      (hAm.aestronglyMeasurable.inner hIE.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbd z) (norm_nonneg _))
  have hEint : Integrable (fun z : Phase => inner ℝ (E f u z.1) (velocityGrad φ u z))
      (firstMarginal (N := N) ζ β f u (by omega)) :=
    sgi_int_bdd hEA (C₀ * K) hEAb
  have hsplitE : ∫ z, inner ℝ (velocityGrad φ u z) (fluxField (N := N) ζ β f u (by omega) z.1)
      ∂(firstMarginal (N := N) ζ β f u (by omega)) =
      (∫ z, inner ℝ (velocityGrad φ u z) (fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1)
        ∂(firstMarginal (N := N) ζ β f u (by omega))) +
      ∫ z, inner ℝ (E f u z.1) (velocityGrad φ u z) ∂(firstMarginal (N := N) ζ β f u (by omega)) := by
    rw [← integral_add hw hEint]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show inner ℝ (velocityGrad φ u z) (fluxField (N := N) ζ β f u (by omega) z.1) =
      inner ℝ (velocityGrad φ u z) (fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1) +
        inner ℝ (E f u z.1) (velocityGrad φ u z)
    rw [real_inner_comm (velocityGrad φ u z) (E f u z.1), ← inner_add_right, sub_add_cancel]
  linarith [hI, hA1, mE, mK, hsplitE]
