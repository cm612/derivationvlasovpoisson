module

public import RieszChaos.ProofsB.VarSup.Square

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- A series of kernels dominated in absolute sum by a square-integrable
envelope converges almost everywhere to a Hilbert–Schmidt kernel. -/
theorem varSup_sum_HS {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (B : ℕ → X → X → ℝ)
    (hb : ∀ i, Measurable (Function.uncurry (B i)))
    (G : X → X → ℝ≥0∞) (hg : Measurable (Function.uncurry G))
    (hfin : (∫⁻ p : X × X, G p.1 p.2 ^ 2 ∂μ.prod μ) < ⊤)
    (hle : ∀ x z, (∑' i, ‖B i x z‖ₑ) ≤ G x z) :
    (∀ᵐ p ∂μ.prod μ, Summable (fun n => B n p.1 p.2)) ∧
      IsHilbertSchmidtKernel μ (fun x z => ∑' i, B i x z) := by
  have hG : ∀ᵐ p : X × X ∂μ.prod μ, G p.1 p.2 ^ 2 < ⊤ :=
    ae_lt_top (hg.pow_const 2) hfin.ne
  refine ⟨hG.mono (fun p h => ?_), ?_⟩
  · have h' : G p.1 p.2 < ⊤ := (ENNReal.pow_lt_top_iff.mp h).resolve_right (by decide)
    exact ((tsum_eNorm_ne_top_iff_summable_norm).mp ((hle p.1 p.2).trans_lt h').ne).of_norm
  · let K := fun p : X × X => ∑' i, B i p.1 p.2
    have hK : Measurable K := Measurable.tsum hb
    change MemLp K 2 (μ.prod μ)
    refine (memLp_two_iff_integrable_sq hK.aestronglyMeasurable).mpr ?_
    have hKbound (p : X × X) : ‖K p‖ₑ ≤ G p.1 p.2 :=
      eNorm_tsum_le_tsum_eNorm.trans (hle p.1 p.2)
    have hKfin : (∫⁻ p : X × X, ‖K p‖ₑ ^ 2 ∂μ.prod μ) < ⊤ :=
      (lintegral_mono fun p => pow_le_pow_left (hKbound p) 2).trans_lt hfin
    have hi := integrable_toReal_of_lintegral_ne_top
      (μ := μ.prod μ) (hK.eNorm.pow_const 2).aemeasurable hKfin.ne
    simpa only [ENNReal.toReal_pow, toReal_eNorm, Real.norm_eq_abs, sq_abs] using hi

end RieszChaos.ProofsB
