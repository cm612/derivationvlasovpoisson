module

public import RieszChaos.ProofsB.SoftReverse.RvsKerOp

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

section Mass

variable [IsProbabilityMeasure μ]

/-- **K5.** With `‖h x‖ ≤ ½‖x‖`, a spectral resolution `res` of `T` with gap `1/2 ≤ 1 + λ`, and
`T` represented by `H`:
`|rvsM h − m(T)| ≤ (2‖T‖_HS + ε) ε`. -/
theorem rvs_ker_mass (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m)
    (hh : h.toLinearMap.IsSymmetric) {H : Ω → Ω → ℝ} (hH : IsHilbertSchmidtKernel μ H)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator H T)
    (hTS : IsHilbertSchmidt T) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∫ p : Ω × Ω, (H p.1 p.2 - F.Kh h p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ ε ^ 2)
    (res : RieszChaos.HasSpectralResolution T) (hres : ∀ i, 1 / 2 ≤ 1 + res.lam i)
    (hnorm : ∀ x, ‖h x‖ ≤ 1 / 2 * ‖x‖) :
    |rvsM h - RieszChaos.m T| ≤ (2 * hsNorm T hTS + ε) * ε := by
  obtain ⟨b, lam, heig, hbd⟩ := rvs_spec h hh
  have hh2 : ‖h‖ ≤ 1 / 2 := ContinuousLinearMap.opNorm_le_bound h (by norm_num) hnorm
  have hlam : ∀ i, |lam i| ≤ 1 / 2 := fun i => (hbd i).trans hh2
  have hpos : ∀ i, 0 < 1 + lam i := fun i => by
    have := (abs_le.1 (hlam i)).1
    linarith
  obtain ⟨resh, g, hg, hbg, hoff, hlg⟩ := F.rvs_ker_spec h b lam heig hpos
  have hgap : ∀ i, 1 / 2 ≤ 1 + resh.lam i := by
    intro x
    by_cases hx : x ∈ Set.range g
    · obtain ⟨i, rfl⟩ := hx
      rw [hlg i]
      have := (abs_le.1 (hlam i)).1
      linarith
    · rw [hoff x hx]
      norm_num
  obtain ⟨hd, hdb, -⟩ := diff_bounds hH (F.kernel_hs h) hT (F.rep_Th h hh)
    (fun g => section_integrable hH g) (fun g => F.Kh_section_integrable h g) hε0 hε
  have hab := RieszChaos.I1.abs_m_sub_le_hsNorm resh res (F.Th_hs h hh) hTS hd
    (by norm_num : (0 : ℝ) < 1 / 2) hgap hres
  have hK4 := F.rvs_ker_hs h hh hH hT hTS hε0 hε
  have hTh : hsNorm (F.Th h) (F.Th_hs h hh) = Real.sqrt (rvsHS h) := by
    rw [← F.hsNorm_Th_sq h hh b lam heig, Real.sqrt_sq (hsNorm_nonneg _ _)]
  have hcomp : hsNorm (F.Th h) (F.Th_hs h hh) ≤ hsNorm T hTS + ε := by
    rw [hTh]
    have := (abs_le.1 hK4).2
    linarith
  have hX : hsNorm (F.Th h) (F.Th_hs h hh) + hsNorm T hTS ≤ 2 * hsNorm T hTS + ε := by
    linarith
  rw [← F.m_Th h b lam heig hpos]
  refine hab.trans ?_
  have h1 : (1 / (2 * (1 / 2)) : ℝ) = 1 := by norm_num
  rw [h1, one_mul]
  exact mul_le_mul hX hdb (hsNorm_nonneg _ _)
    (by linarith [hsNorm_nonneg T hTS])

end Mass

end RvsFeat

end RieszChaos.ProofsB
