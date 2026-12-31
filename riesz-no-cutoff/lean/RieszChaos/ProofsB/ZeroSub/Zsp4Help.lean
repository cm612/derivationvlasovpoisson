module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.ProofsB.ZeroSub.Zsp4Cont
public import RieszChaos.ProofsB.ZeroSub.Zsp4Bridge

/-! # zsp_4 helpers for the assembly: flow measurability, integrability of kernel slices,
`L²` membership of a weight power, measurability of the pulled-back kernel. -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

theorem zsp4_flow_meas {T : ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (h : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ p.1 0 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)))
    {t : ℝ} (ht : t ∈ profileTimeInterval T) : Measurable (Φ t 0) :=
  (h.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht, mem_univ _⟩)).measurable

/-- Integrability of a kernel slice against an `L²` function under a product bound. -/
theorem zsp4_kernel_int {μ : Measure Phase} {K : Phase → Phase → ℝ} {V : Phase → ℝ} {c : ℝ}
    (hV : MemLp V 2 μ) (hK : ∀ z w, |K z w| ≤ c * V z * V w) (hKz : ∀ z, Measurable (K z))
    (f : Lp ℝ 2 μ) (z : Phase) : Integrable (fun w => K z w * (f : Phase → ℝ) w) μ := by
  have hVf : Integrable (fun w => V w * (f : Phase → ℝ) w) μ :=
    MemLp.integrable_mul hV (Lp.memLp f)
  refine Integrable.mono' ((hVf.abs).const_mul |c * V z|)
    ((hKz z).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  refine Eventually.of_forall fun w => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc |K z w| * |(f : Phase → ℝ) w| ≤ |c * V z * V w| * |(f : Phase → ℝ) w| :=
        mul_le_mul_of_nonneg_right ((hK z w).trans (le_abs_self _)) (abs_nonneg _)
    _ = |c * V z| * |V w * (f : Phase → ℝ) w| := by
        rw [abs_mul (c * V z) (V w), abs_mul (V w) ((f : Phase → ℝ) w)]
        ring

/-- The weight `G^(-1/16)` is in `L²` when `G^(-1/8)` is integrable. -/
theorem zsp4_memLp_pow {μ : Measure Phase} {G : Phase → ℝ} (hGm : Measurable G)
    (hG0 : ∀ z, 0 ≤ G z)
    (hfin : ∫⁻ z, ENNReal.ofReal (G z ^ (-(1 / 8 : ℝ))) ∂μ < ⊤) :
    MemLp (fun z => G z ^ (-(1 / 16 : ℝ))) 2 μ := by
  refine (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    ((hGm.pow_const _).aestronglyMeasurable)).2 ?_
  have e : ∀ z, ‖G z ^ (-(1 / 16 : ℝ))‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (G z ^ (-(1 / 8 : ℝ))) := by
    intro z
    have hsq : (G z ^ (-(1 / 16 : ℝ))) ^ 2 = G z ^ (-(1 / 8 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hG0 z)]
      norm_num
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, hsq]
  simp only [ENNReal.toReal_ofNat]
  simp only [e]
  exact hfin

/-- Measurability of the pulled-back regularised kernel for one time slice. -/
theorem zsp4_pulled_meas {α : ℝ} {χ : ℝ → ℝ} {F : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {t R : ℝ} (hχ : SmoothCutoff χ) (hR : 0 < R)
    (hFm : Measurable (F t)) (hΦm : Measurable (Φ t 0))
    (hψm : Measurable (velocityScore F t))
    (hEm : Measurable (fun x : Pos => regularisedRieszField α χ R F t x)) :
    Measurable (Function.uncurry fun z z' : Phase => regularisedPulledBackKernel α χ R F Φ t z z') := by
  have hKm := pr_regKernel_measurable (α := α) hχ hR
  have hW1 : Measurable (fun z : Phase => (Φ t 0 z).1) := measurable_fst.comp hΦm
  have hforce : Measurable (Function.uncurry fun z z' : Phase =>
      regularisedForceKernel α χ R F t (Φ t 0 z) (Φ t 0 z')) := by
    refine Measurable.sub ?_ ((hEm.comp hW1).comp measurable_fst)
    exact hKm.comp ((hW1.comp measurable_fst).sub (hW1.comp measurable_snd))
  have hpsi : Measurable (fun p : Phase × Phase => velocityScore F t (Φ t 0 p.1)) :=
    (hψm.comp hΦm).comp measurable_fst
  have e : (Function.uncurry fun z z' : Phase => regularisedPulledBackKernel α χ R F Φ t z z') =
      fun p : Phase × Phase => ⟪velocityScore F t (Φ t 0 p.1),
        regularisedForceKernel α χ R F t (Φ t 0 p.1) (Φ t 0 p.2)⟫_ℝ := rfl
  rw [e]
  exact hpsi.inner hforce

end RieszChaos.ProofsB
