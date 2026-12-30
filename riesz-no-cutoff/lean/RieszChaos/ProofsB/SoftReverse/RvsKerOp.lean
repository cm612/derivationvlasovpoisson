module

public import RieszChaos.ProofsB.SoftReverse.RvsKerSpec
public import RieszChaos.ProofsB.SoftReverse.RvsGauLaw
public import RieszChaos.ProofsB.SchattenReduction
public import RieszChaos.ProofsB.I1TraceLog.TraceLogPerturb

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

namespace RvsFeat

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}

section Ops

variable [IsProbabilityMeasure μ]

lemma section_integrable {H : Ω → Ω → ℝ} (hH : IsHilbertSchmidtKernel μ H) (g : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y => H x y * (g : Ω → ℝ) y) μ := by
  filter_upwards [RieszChaos.Proofs.op_ae_memLp_section hH] with x hx
  exact hx.integrable_mul (Lp.memLp g)

lemma Kh_section_integrable (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m) (g : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y => F.Kh h x y * (g : Ω → ℝ) y) μ := by
  obtain ⟨C, hC⟩ := F.Kh_bdd h
  refine Eventually.of_forall fun x => ?_
  have hm : Measurable (fun y => F.Kh h x y) :=
    (F.kernel_meas h).comp (measurable_const.prodMk measurable_id)
  have hM : MemLp (fun y => F.Kh h x y) 2 μ :=
    MemLp.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun y => hC x y)
  exact hM.integrable_mul (Lp.memLp g)

/-- Difference of two represented integral operators. -/
lemma rep_sub {K1 K2 : Ω → Ω → ℝ} {T1 T2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (h1 : RepresentsIntegralOperator K1 T1) (h2 : RepresentsIntegralOperator K2 T2)
    (hi1 : ∀ g : Lp ℝ 2 μ, ∀ᵐ x ∂μ, Integrable (fun y => K1 x y * (g : Ω → ℝ) y) μ)
    (hi2 : ∀ g : Lp ℝ 2 μ, ∀ᵐ x ∂μ, Integrable (fun y => K2 x y * (g : Ω → ℝ) y) μ) :
    RepresentsIntegralOperator (fun z z' => K1 z z' - K2 z z') (T1 - T2) := by
  intro g
  filter_upwards [h1 g, h2 g, hi1 g, hi2 g, Lp.coeFn_sub (T1 g) (T2 g)] with x e1 e2 i1 i2 es
  have hsubg : (T1 - T2) g = T1 g - T2 g := rfl
  rw [hsubg, es, Pi.sub_apply, e1, e2, ← integral_sub i1 i2]
  congr 1
  funext y
  simp only [sub_mul]

/-- Core difference bound (K3/K4 engine): for two Hilbert–Schmidt kernels with
`∫∫(K1 − K2)² ≤ ε²`, the operator difference is Hilbert–Schmidt with
`‖T1 − T2‖_HS ≤ ε` and `‖T1 − T2‖ ≤ ε`. -/
theorem diff_bounds {K1 K2 : Ω → Ω → ℝ} {T1 T2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hK1 : IsHilbertSchmidtKernel μ K1) (hK2 : IsHilbertSchmidtKernel μ K2)
    (h1 : RepresentsIntegralOperator K1 T1) (h2 : RepresentsIntegralOperator K2 T2)
    (hi1 : ∀ g : Lp ℝ 2 μ, ∀ᵐ x ∂μ, Integrable (fun y => K1 x y * (g : Ω → ℝ) y) μ)
    (hi2 : ∀ g : Lp ℝ 2 μ, ∀ᵐ x ∂μ, Integrable (fun y => K2 x y * (g : Ω → ℝ) y) μ)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∫ p : Ω × Ω, (K1 p.1 p.2 - K2 p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ ε ^ 2) :
    ∃ hd : IsHilbertSchmidt (T1 - T2), hsNorm (T1 - T2) hd ≤ ε ∧ ‖T1 - T2‖ ≤ ε := by
  have hdK : IsHilbertSchmidtKernel μ (fun x y => K1 x y - K2 x y) := hK1.sub hK2
  have hdR := rep_sub h1 h2 hi1 hi2
  have hd := RieszChaos.Proofs.isHilbertSchmidt_of_representsIntegralOperator_proof hdK hdR
  have hle := hsNorm_le_kernelHSNorm_of_representsIntegralOperator hdK hdR hd
  have hK : kernelHSNorm μ (fun x y => K1 x y - K2 x y) ≤ ε := by
    unfold kernelHSNorm kernelHSNormSq
    calc Real.sqrt (∫ p : Ω × Ω, (K1 p.1 p.2 - K2 p.1 p.2) ^ 2 ∂(μ.prod μ))
        ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hε
      _ = ε := Real.sqrt_sq hε0
  have hs : hsNorm (T1 - T2) hd ≤ ε := hle.trans hK
  exact ⟨hd, hs, (RieszChaos.I1.opNorm_le_hsNorm hd).trans hs⟩

/-- **K3.** If `T` is represented by `H` with `‖T‖ ≤ θ` and `∫∫(H − ⟪e,h e⟫)² ≤ ε²`, then
`‖h x‖ ≤ (θ + ε)‖x‖`. -/
theorem rvs_ker_opnorm (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m)
    (hh : h.toLinearMap.IsSymmetric) {H : Ω → Ω → ℝ} (hH : IsHilbertSchmidtKernel μ H)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator H T)
    {ε θ : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∫ p : Ω × Ω, (H p.1 p.2 - F.Kh h p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ ε ^ 2)
    (hθ : ‖T‖ ≤ θ) (x : RvsV m) : ‖h x‖ ≤ (θ + ε) * ‖x‖ := by
  obtain ⟨-, -, hn⟩ := diff_bounds hH (F.kernel_hs h) hT (F.rep_Th h hh)
    (fun g => section_integrable hH g) (fun g => F.Kh_section_integrable h g) hε0 hε
  have hTh : ‖F.Th h‖ ≤ θ + ε := by
    have e : F.Th h = T - (T - F.Th h) := (sub_sub_cancel _ _).symm
    rw [e]
    calc ‖T - (T - F.Th h)‖ ≤ ‖T‖ + ‖T - F.Th h‖ := norm_sub_le _ _
      _ ≤ θ + ε := add_le_add hθ hn
  have hx : ‖h x‖ = ‖F.Th h (F.emb x)‖ := by
    rw [Th_apply, F.adj_emb, F.emb_norm]
  have hnn : 0 ≤ θ + ε := add_nonneg ((norm_nonneg _).trans hθ) hε0
  calc ‖h x‖ = ‖F.Th h (F.emb x)‖ := hx
    _ ≤ ‖F.Th h‖ * ‖F.emb x‖ := (F.Th h).le_opNorm _
    _ ≤ (θ + ε) * ‖x‖ := by
      rw [F.emb_norm]
      exact mul_le_mul_of_nonneg_right hTh (norm_nonneg _)

/-- **K4.** `|√(rvsHS h) − ‖T‖_HS| ≤ ε`. -/
theorem rvs_ker_hs (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m)
    (hh : h.toLinearMap.IsSymmetric) {H : Ω → Ω → ℝ} (hH : IsHilbertSchmidtKernel μ H)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator H T)
    (hTS : IsHilbertSchmidt T)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∫ p : Ω × Ω, (H p.1 p.2 - F.Kh h p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ ε ^ 2) :
    |Real.sqrt (rvsHS h) - hsNorm T hTS| ≤ ε := by
  obtain ⟨b, lam, heig, -⟩ := rvs_spec h hh
  have hsq := F.hsNorm_Th_sq h hh b lam heig
  have hTh_eq : Real.sqrt (rvsHS h) = hsNorm (F.Th h) (F.Th_hs h hh) := by
    rw [← hsq, Real.sqrt_sq (hsNorm_nonneg _ _)]
  have hε' : ∫ p : Ω × Ω, (F.Kh h p.1 p.2 - H p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ ε ^ 2 := by
    refine le_of_eq_of_le ?_ hε
    exact integral_congr_ae (Eventually.of_forall fun p => by ring)
  obtain ⟨hA, hAb, -⟩ := diff_bounds hH (F.kernel_hs h) hT (F.rep_Th h hh)
    (fun g => section_integrable hH g) (fun g => F.Kh_section_integrable h g) hε0 hε
  obtain ⟨hB, hBb, -⟩ := diff_bounds (F.kernel_hs h) hH (F.rep_Th h hh) hT
    (fun g => F.Kh_section_integrable h g) (fun g => section_integrable hH g) hε0 hε'
  -- T = (T - Th) + Th and Th = (Th - T) + T
  have e1 : (T - F.Th h) + F.Th h = T := sub_add_cancel _ _
  have e2 : (F.Th h - T) + T = F.Th h := sub_add_cancel _ _
  have hAB : IsHilbertSchmidt ((T - F.Th h) + F.Th h) := by rw [e1]; exact hTS
  have hBA : IsHilbertSchmidt ((F.Th h - T) + T) := by rw [e2]; exact F.Th_hs h hh
  have hup := hsNorm_add_le hA (F.Th_hs h hh) hAB
  have hdown := hsNorm_add_le hB hTS hBA
  rw [hsNorm_congr_op e1 hAB hTS] at hup
  rw [hsNorm_congr_op e2 hBA (F.Th_hs h hh)] at hdown
  rw [hTh_eq]
  rw [abs_sub_le_iff]
  constructor <;> linarith

end Ops

end RvsFeat

end RieszChaos.ProofsB
