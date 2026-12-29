module

public import RieszChaos.Estimates.BackwardDefs
public import RieszChaos.Proofs.HSkernel

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory RieszChaos.Proofs

/-- The product-space squared norm of a physical kernel increment is bounded
by the corresponding squared Hilbert–Schmidt operator bound. -/
theorem varSup_process_phys_l2 {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) {χ : ℝ → ℝ} {R : ℝ}
    (D : RegularisedBackwardData α T f χ R) {s t u B : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) (hu : u ∈ profileTimeInterval T)
    (hop : ∃ h : IsHilbertSchmidt (P_R D.UR s t - P_R D.UR s u), hsNorm _ h ≤ B) :
    let μ := vlasovMeasure f s
    (∫ p, (backwardPhysicalKernel D s t p.1 p.2 - backwardPhysicalKernel D s u p.1 p.2)^2
      ∂μ.prod μ) ≤ B ^ 2 := by
  intro μ
  let μ₀ := vlasovMeasure f 0
  let : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure D.base.frame hs
  let : IsProbabilityMeasure μ₀ := isProbabilityMeasure_vlasovMeasure_zero hf
  let K (x y : Phase) := D.Pkernel s t x y - D.Pkernel s u x y
  let A := P_R D.UR s t - P_R D.UR s u
  have htm : Measurable (Function.uncurry (D.Pkernel s t)) :=
    (D.phase_contDiff s hs t ht).continuous.measurable
  have hum : Measurable (Function.uncurry (D.Pkernel s u)) :=
    (D.phase_contDiff s hs u hu).continuous.measurable
  have hKm : Measurable (Function.uncurry K) := htm.sub hum
  obtain ⟨C, hC, hbound⟩ := D.bounded
  have hnorm (v : ℝ) (hv : v ∈ profileTimeInterval T) (x y : Phase) :
      ‖D.Pkernel s v x y‖ ≤ C := by simpa only [Real.norm_eq_abs] using hbound s hs v hv x y
  have hKb (x y : Phase) : ‖K x y‖ ≤ C + C :=
    (norm_sub_le _ _).trans (add_le_add (hnorm t ht x y) (hnorm u hu x y))
  have hrep : RepresentsIntegralOperator K A :=
    hk_represents_sub htm (hnorm t ht) hum (hnorm u hu)
      (D.represents_Pkernel s hs t ht) (D.represents_Pkernel s hs u hu)
  have hpush := D.base.frame.pushes_measure_backward s hs
  have hprod := hpush.prod hpush
  have htransport :
      (∫ p, (backwardPhysicalKernel D s t p.1 p.2 - backwardPhysicalKernel D s u p.1 p.2)^2
        ∂μ.prod μ) = ∫ p, (K p.1 p.2)^2 ∂μ₀.prod μ₀ := by
    have hm : Measurable (fun p : Phase × Phase => (K p.1 p.2)^2) := hKm.pow_const 2
    have hi := integral_map (μ := (vlasovMeasure f s).prod (vlasovMeasure f s))
      hprod.measurable.aemeasurable hm.aestronglyMeasurable
    rw [hprod.map_eq] at hi
    exact hi.symm
  obtain ⟨hA, hAB⟩ := hop
  obtain ⟨ι, e, he⟩ := hk_exists_countable_basis μ₀
  let : Countable ι := he
  have hKi := integrable_kernelSq_prod (μ := μ₀) hKm
    ⟨C + C, add_nonneg hC hC, fun x y => by simpa only [Real.norm_eq_abs] using hKb x y⟩
  calc
    _ = ∫ p, (K p.1 p.2)^2 ∂μ₀.prod μ₀ := htransport
    _ = ‖hlJ e A‖ ^ 2 := (integral_prod _ hKi).trans (hk_norm_sq e hKm hKb hrep).symm
    _ = ‖hlJ (hsBasis A hA) A‖ ^ 2 := hl_norm_sq_basis hA e (hsBasis A hA)
    _ = hsNormSq A hA := hl_norm_sq hA (hsBasis A hA)
    _ = hsNorm A hA ^ 2 := (hsNorm_sq A hA).symm
    _ ≤ B ^ 2 := pow_le_pow_left₀ (hsNorm_nonneg A hA) hAB 2

end RieszChaos.ProofsB
