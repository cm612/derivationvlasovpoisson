module
public import RieszChaos.ProofsB.InfoData.VariantOperatorCentring
public import RieszChaos.ProofsB.InfoData.VariantEncounterAggregate
public import RieszChaos.ProofsB.InfoGram.CenteredGap
public import RieszChaos.ProofsB.Dense.ShortCenteredCompression

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Matrix
open scoped RealInnerProductSpace InnerProduct

/-- The exact genuine Gram difference retains the logarithmic information
gain once the dimension-free quadratic Hilbert--Schmidt correction is
small compared to the crossing matrix. All operators are those of the
actual variant kernel. -/
theorem w1_variant_fisher_gap {T t : ℝ} {f : ℝ → Phase → ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)] (D : W1VariantOperatorData T (vlasovMeasure f 0))
    (ht : t ∈ fixedTimeInterval T)
    (hcent : ∀ s ∈ fixedTimeInterval T,IsSeparatelyCentredKernel (vlasovMeasure f 0) (D.K s))
    (hS : ∀ s ∈ fixedTimeInterval T,IsSchurKernel (vlasovMeasure f 0) (D.K s))
    (R : ℝ) {m : ℕ} (hm : 0 < m) {B G : ℝ} (hB : 0 ≤ B)
    (hpos : ∀ a ∈ tbCentres R m,0 < tbDen (vlasovMeasure f 0) m a)
    (hden : ∀ a ∈ tbCentres R m,tbDen (vlasovMeasure f 0) m a ≤ B)
    (hJ : ∀ a b,inner ℝ (infoGram_bumpLp (vlasovMeasure f 0) m a)
      (J_t D.Tfam t (infoGram_bumpLp (vlasovMeasure f 0) m b))=
      w1_variantEntry f (J_kernel D.K t) m a b)
    (hR : IsHilbertSchmidt (w1VariantAdjointRemainder D t))
    (hsmall : B^2*hsNormSq (w1VariantAdjointRemainder D t) hR ≤ G/4)
    (hEntry : G ≤ ∑ a ∈ tbCentres R m,∑ b ∈ tbCentres R m,(w1_variantEntry f (J_kernel D.K t) m a b)^2) :
    let b := fun i=>infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m i)
    G/4 ≤ matrixHSSq (fun i j=>inner ℝ (D.Ufam t 0 (b i)) (D.Ufam t 0 (b j))-inner ℝ (b i) (b j)) := by
  intro b
  let μ := vlasovMeasure f 0
  let J : Matrix (Fin (Fintype.card {x // x ∈ tbCentres R m})) (Fin (Fintype.card {x // x ∈ tbCentres R m})) ℝ :=
    fun i j=>-w1_variantEntry f (J_kernel D.K t) m (tbCen R m i) (tbCen R m j)
  let H : Matrix (Fin (Fintype.card {x // x ∈ tbCentres R m})) (Fin (Fintype.card {x // x ∈ tbCentres R m})) ℝ :=
    fun i j=>inner ℝ (D.Ufam t 0 (b i)) (D.Ufam t 0 (b j))-inner ℝ (b i) (b j)
  let Q := infoGram_bumpMatrix μ R m (w1VariantAdjointRemainder D t)
  have hJ' : G ≤ matrixHSSq J := by
    apply hEntry.trans_eq
    rw [sum_tbCen R m (fun a=>∑ b∈tbCentres R m,(w1_variantEntry f (J_kernel D.K t) m a b)^2)]
    unfold matrixHSSq J
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_tbCen R m (fun b=>(w1_variantEntry f (J_kernel D.K t) m (tbCen R m i) b)^2)]
    simp only [neg_sq]
  obtain ⟨_,_,hR0,hR0'⟩ := w1_variant_operator_centring D ht hcent hS
  have hQ : matrixHSSq Q ≤ B^2*hsNormSq (w1VariantAdjointRemainder D t) hR :=
    dense_short_centered_hs_compression μ hm R hB hpos hden _ hR hR0 hR0'
  have he : H-J=Q := by
    ext i j
    have heq : w1VariantAdjointRemainder D t =
      (D.Ufam t 0)† ∘L (D.Ufam t 0)-1+J_t D.Tfam t := by
      unfold w1VariantAdjointRemainder
      rw [w1_variant_J_eq_Kop D ht]
    change H i j-J i j=inner ℝ (b i) (w1VariantAdjointRemainder D t (b j))
    rw [heq]
    change H i j-J i j=inner ℝ (b i) ((((D.Ufam t 0)†) (D.Ufam t 0 (b j)) - b j)+J_t D.Tfam t (b j))
    rw [inner_add_right,inner_sub_right,←ContinuousLinearMap.adjoint_inner_left]
    have hJij : inner ℝ (b i) (J_t D.Tfam t (b j)) =
      w1_variantEntry f (J_kernel D.K t) m (tbCen R m i) (tbCen R m j) := hJ _ _
    rw [hJij,ContinuousLinearMap.adjoint_adjoint]
    unfold H J
    ring
  exact infoGram_gap_stable H J G hJ' (by rw [he]; exact hQ.trans hsmall)

end RieszChaos.ProofsB
