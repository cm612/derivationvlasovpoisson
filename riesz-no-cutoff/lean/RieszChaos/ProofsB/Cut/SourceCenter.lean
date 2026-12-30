module

public import RieszChaos.ProofsB.Cut.SourcePair

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- Centering a symmetric source kernel is justified by Fubini and the
integrability of each kernel row. -/
theorem cut_source_center {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → Phase → ℝ} (hs : ∀ z w, K z w = K w z)
    (hK : Measurable (Function.uncurry K))
    (hi : ∀ z, Integrable (K z) μ)
    (hK₂ : MemLp (Function.uncurry K) 2 (μ.prod μ))
    (hJ₂ : MemLp (fun z => ∫ w, K z w ∂μ) 2 μ) :
    let J := fun z => ∫ w, K z w ∂μ
    let m := ∫ z, J z ∂μ
    let q := separatelyCentredKernel μ K
    Measurable (Function.uncurry q) ∧ MemLp (Function.uncurry q) 2 (μ.prod μ) ∧
    (∀ z, ∫ w, q z w ∂μ = 0) ∧ (∀ w, ∫ z, q z w ∂μ = 0) ∧
    eLpNorm (Function.uncurry q) 2 (μ.prod μ) ≤
      eLpNorm (Function.uncurry K) 2 (μ.prod μ) + eLpNorm J 2 μ + eLpNorm J 2 μ +
      ENNReal.ofReal |m| := by
  intro J m q
  have hmJ : Measurable J := hK.stronglyMeasurable.integral_prod_right'.measurable
  have hJi : Integrable J μ := hJ₂.integrable (by norm_num)
  have heq (z w : Phase) : q z w = K z w - J z - J w + m := by
    have he : (∫ y, K y w ∂μ) = J w :=
      integral_congr_ae (ae_of_all _ fun y => hs y w)
    change K z w - J z - (∫ y, K y w ∂μ) + m = _
    rw [he]
  have hqeq : Function.uncurry q = Function.uncurry K - (J ∘ Prod.fst) -
      (J ∘ Prod.snd) + fun _ => m := by
    funext p
    exact heq p.1 p.2
  have hrow (z : Phase) : ∫ w, q z w ∂μ = 0 := by
    simp_rw [heq z]
    have hadd (f g : Phase → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) :
        (∫ w, f w + g w ∂μ) = (∫ w, f w ∂μ) + ∫ w, g w ∂μ := integral_add hf hg
    have hsub (f g : Phase → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) :
        (∫ w, f w - g w ∂μ) = (∫ w, f w ∂μ) - ∫ w, g w ∂μ := integral_sub hf hg
    rw [hadd (fun w => K z w - J z - J w) (fun _ => m)
        (((hi z).sub (integrable_const (J z))).sub hJi) (integrable_const m),
      hsub (fun w => K z w - J z) J ((hi z).sub (integrable_const (J z))) hJi,
      hsub (K z) (fun _ => J z) (hi z) (integrable_const (J z))]
    change J z - _ - m + _ = _
    simp
  have hcol (w : Phase) : ∫ z, q z w ∂μ = 0 := by
    have hswap (z : Phase) : q z w = q w z := by
      rw [heq z w, heq w z, hs z w]
      ring
    simpa only [hswap] using hrow w
  have hf : MemLp (J ∘ Prod.fst : Phase × Phase → ℝ) 2 (μ.prod μ) :=
    hJ₂.comp_measurePreserving measurePreserving_fst
  have hg : MemLp (J ∘ Prod.snd : Phase × Phase → ℝ) 2 (μ.prod μ) :=
    hJ₂.comp_measurePreserving measurePreserving_snd
  refine ⟨?_, ?_, hrow,hcol, ?_⟩
  · rw [hqeq]
    exact (((hK.sub (hmJ.comp measurable_fst)).sub (hmJ.comp measurable_snd)).add measurable_const)
  · rw [hqeq]
    exact (((hK₂.sub hf).sub hg).add (memLp_const m))
  · have hf' := eLpNorm_comp_measurePreserving (p := 2) hJ₂.aestronglyMeasurable
      (measurePreserving_fst (μ := μ) (ν := μ))
    have hg' := eLpNorm_comp_measurePreserving (p := 2) hJ₂.aestronglyMeasurable
      (measurePreserving_snd (μ := μ) (ν := μ))
    rw [hqeq]
    calc
      _ ≤ eLpNorm (Function.uncurry K - (J ∘ Prod.fst) - (J ∘ Prod.snd)) 2 (μ.prod μ) +
            eLpNorm (fun _ : Phase × Phase => m) 2 (μ.prod μ) := eLpNorm_add_le (by norm_num)
      _ ≤ eLpNorm (Function.uncurry K - (J ∘ Prod.fst)) 2 (μ.prod μ) +
            eLpNorm (J ∘ Prod.snd) 2 (μ.prod μ) +
            eLpNorm (fun _ : Phase × Phase => m) 2 (μ.prod μ) :=
        add_le_add (eLpNorm_sub_le (by norm_num)) le_rfl
      _ ≤ eLpNorm (Function.uncurry K) 2 (μ.prod μ) +
            eLpNorm (J ∘ Prod.fst) 2 (μ.prod μ) +
            eLpNorm (J ∘ Prod.snd) 2 (μ.prod μ) + ENNReal.ofReal |m| := by
        rw [eLpNorm_const m (by norm_num) (NeZero.ne (μ.prod μ)), Real.eNorm_eq_ofReal_abs]
        simp only [measure_univ, ENNReal.one_rpow, mul_one]
        exact add_le_add (add_le_add (eLpNorm_sub_le (by norm_num)) le_rfl) le_rfl
      _ = _ := by rw [hf', hg']

end RieszChaos.ProofsB
