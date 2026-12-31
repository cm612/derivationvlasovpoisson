module

public import RieszChaos.ProofsB.Cut.SymbolProduct
public import RieszChaos.ProofsB.PolySymbol.PseWeight

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set MeasureTheory RieszChaos.Proofs
open scoped ENNReal InnerProductSpace

set_option maxHeartbeats 490000 in
theorem pse_symbol_product (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval D.T, ∀ N : ℕ, 1 ≤ N →
    [IsProbabilityMeasure (vlasovMeasure (D.F N) s)] → ∀ K : Phase → Phase → ℝ,
      (∀ z w, K z w = K w z) → Measurable (Function.uncurry K) →
      ∀ B : ℝ, 0 ≤ B → (∀ z w, |K z w| ≤ B * japaneseBracket z ^ k * japaneseBracket w ^ k) →
      let μ := vlasovMeasure (D.F N) s
      let Q := pairKernelAverage (N := N) (separatelyCentredKernel μ K)
      ((∀ z, Integrable (K z) μ) ∧ Integrable (Function.uncurry K) (μ.prod μ)) ∧
      Integrable Q (productLaw (D.F N) s N) ∧ configL1Norm (D.F N) s Q ≤ C*B := by
  obtain ⟨G₂,hG₂,hGi⟩ := cut_asm_mix_bracket_moment D hmix (2*k)
  let G := Real.sqrt G₂
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  let g := fun z => japaneseBracket z ^ k
  have hg : Measurable g := by
    apply Continuous.measurable
    unfold g japaneseBracket phaseNormSq
    fun_prop
  have hg₀ (z : Phase) : 0 ≤ g z := pow_nonneg (japaneseBracket_pos z).le _
  have hgEq (z : Phase) : g z ^ 2 = japaneseBracket z ^ (2*k) := by
    dsimp [g]
    rw [← pow_mul, mul_comm k]
  refine ⟨4*G*G,by positivity,?_⟩
  intro s hs N hN hμ K hS hK B hB hBound μ Q
  let _ := hμ
  have hgi : Integrable (fun z => g z ^ 2) μ := by
    simp_rw [hgEq]
    exact (hGi N hN s hs).1
  have hg₂ : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 hgi
  have hb : (∫⁻ w, ENNReal.ofReal (g w^2) ∂μ) ≤ ENNReal.ofReal (G^2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simp_rw [hgEq]
    rw [show G^2 = G₂ from Real.sq_sqrt hG₂]
    exact (hGi N hN s hs).2
  have hGn := indc_eLpNorm_two_le μ g hG hg.aestronglyMeasurable hb
  have hrow (z : Phase) : (∫⁻ w, ENNReal.ofReal (K z w ^ 2) ∂μ) ≤
      ENNReal.ofReal ((B*G)^2 * g z ^ 2) := by
    calc
      _ ≤ ∫⁻ w, ENNReal.ofReal ((B*g z)^2) * ENNReal.ofReal (g w^2) ∂μ := by
        refine lintegral_mono fun w => ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow,← sq_abs (K z w)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hBound z w) 2)
      _ ≤ ENNReal.ofReal ((B*g z)^2) * ENNReal.ofReal (G^2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl hb
      _ = _ := by rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
  obtain ⟨hi,h₁⟩ := cut_symbol_pair_L1 (f := (D.F N)) (s := s) N hS hK hg hg₀
    (mul_nonneg hB hG) hG hg₂ hGn hrow
  obtain ⟨_,_,h₁i⟩ := cut_asm_mix_bracket_moment D hmix k
  have hgI : Integrable g μ := (h₁i N hN s hs).1
  refine ⟨⟨fun z => ?_,?_⟩,hi,h₁.trans_eq (by ring)⟩
  · exact (hgI.const_mul (B*g z)).mono'
      (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun w => hBound z w)
  · exact ((hgI.const_mul B).mul_prod hgI).mono' hK.aestronglyMeasurable
      (ae_of_all _ fun p => hBound p.1 p.2)

#print axioms pse_symbol_product

end RieszChaos.ProofsB
