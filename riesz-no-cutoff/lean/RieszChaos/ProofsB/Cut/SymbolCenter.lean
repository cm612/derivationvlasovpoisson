module

public import RieszChaos.ProofsB.Cut.CoulBare

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- Centering a symmetric source kernel is justified by Fubini and the
integrability of each kernel row. -/
theorem cut_symbol_center {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → Phase → ℝ} (hs : ∀ z w, K z w = K w z)
    (hK : Measurable (Function.uncurry K))
    (hi : ∀ z, Integrable (K z) μ)
    (hK₁ : Integrable (Function.uncurry K) (μ.prod μ)) :
    let q := separatelyCentredKernel μ K
    Measurable (Function.uncurry q) ∧ Integrable (Function.uncurry q) (μ.prod μ) ∧
      IsSeparatelyCentred μ q := by
  let J := fun z => ∫ w, K z w ∂μ
  let m := ∫ z, J z ∂μ
  intro q
  have hmJ : Measurable J := hK.stronglyMeasurable.integral_prod_right'.measurable
  have hJi : Integrable J μ := hK₁.integral_prod_left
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
  have hf : Integrable (J ∘ Prod.fst : Phase × Phase → ℝ) (μ.prod μ) :=
    hJi.comp_fst μ
  have hg : Integrable (J ∘ Prod.snd : Phase × Phase → ℝ) (μ.prod μ) :=
    hJi.comp_snd μ
  refine ⟨?_, ?_, hrow,hcol⟩
  · rw [hqeq]
    exact (((hK.sub (hmJ.comp measurable_fst)).sub (hmJ.comp measurable_snd)).add measurable_const)
  · rw [hqeq]
    exact (((hK₁.sub hf).sub hg).add (integrable_const m))

open RieszChaos.Proofs

theorem cut_symbol_pair {f : ℝ → Phase → ℝ} {s : ℝ} (N : ℕ)
    [IsProbabilityMeasure (vlasovMeasure f s)] {q : Phase → Phase → ℝ}
    (hb : Measurable (Function.uncurry q))
    (hbi : Integrable (Function.uncurry q) ((vlasovMeasure f s).prod (vlasovMeasure f s))) :
    Integrable (pairKernelAverage (N := N) q) (productLaw f s N) := by
  let μ := vlasovMeasure f s
  have hν : productLaw f s N = Measure.pi (fun _ : Fin N => μ) := productLaw_eq_pi f s N
  change Integrable (pairKernelAverage (N := N) q) (productLaw f s N)
  rw [hν]
  let ν := Measure.pi fun _ : Fin N => μ
  let F := fun (i j : Fin N) (Z : Config N) => if i < j then q (Z i) (Z j) else 0
  have hF (i j : Fin N) : Integrable (F i j) ν := by
    by_cases h : i < j
    · simp only [F,ite_eq_left h]
      exact be_integrable_pair (ne_of_lt h) hb hbi
    · simp only [F,ite_eq_right h]
      exact integrable_const 0
  have hS : Integrable (fun Z => ∑ i : Fin N, ∑ j : Fin N, F i j Z) ν :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hF i j
  exact hS.const_mul _

end RieszChaos.ProofsB
