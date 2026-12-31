module

public import RieszChaos.ProofsB.Cut.DiscardMean
public import RieszChaos.ProofsB.Cut.SymbolTailPair
public import RieszChaos.ProofsB.PolySymbol.PseCenter
public import RieszChaos.ProofsB.PolySymbol.PseRows
public import RieszChaos.ProofsB.PolySymbol.PseGrowth
public import RieszChaos.ProofsB.IndDResid

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set RieszChaos.Proofs
open scoped InnerProductSpace

/-- Error made by truncating the symbol before centring the full Coulomb kernel. -/
noncomputable def pse_full_error (f : ℝ → Phase → ℝ) (a : ℝ → Phase → Pos)
    (χ : ℝ → ℝ) (R s : ℝ) {N : ℕ} (Z : Config N) : ℝ :=
  let μ := vlasovMeasure f s
  let b := mthree_truncated_symbol χ R a
  pairKernelAverage (separatelyCentredKernel μ (symbolKernel 2 a s)) Z -
    pairKernelAverage (separatelyCentredKernel μ (symbolKernel 2 b s)) Z

set_option maxHeartbeats 640000 in
/-- A power cutoff makes the first norm of the full error arbitrarily small.
The crude pair bound costs one factor N, absorbed by the tail exponent. -/
theorem pse_full_tail (D : CutTrial) (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ : ℝ} (hτ : 0 < τ) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T,
      let L := pse_full_error (N := N) (D.F N) a χ ((N:ℝ)^τ) s
      Integrable L (productLaw (D.F N) s N) ∧ configL1Norm (D.F N) s L ≤ C*(N:ℝ)^(-A) := by
  obtain ⟨k,M,hM,h⟩ := cut_symbol_tail_point ha hχ hτ (A+1)
  obtain ⟨C,hC,H⟩ := pse_symbol_first D hmix k
  obtain ⟨l,B,_,hB,_,hb⟩ := cut_discard_symbol_weight ha
  obtain ⟨j,G,hG,hg⟩ := pse_truncated_growth ha hχ
  refine ⟨8*M*C,by positivity,?_⟩
  intro N hn s hs L
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hn s hs
  let R := (N:ℝ)^τ
  let b := mthree_truncated_symbol χ R a
  let d := fun t z => a t z - b t z
  have hma : ∀ t ∈ profileTimeInterval D.T, Measurable (a t) :=
    fun t ht => (ha.smooth t ht).continuous.measurable
  have hmb : ∀ t ∈ profileTimeInterval D.T, Measurable (b t) :=
    fun t ht => (mthree_truncated_symbol_smooth ha hχ R t ht).continuous.measurable
  have hmd : ∀ t ∈ profileTimeInterval D.T, Measurable (d t) :=
    fun t ht => (hma t ht).sub (hmb t ht)
  have hi := pse_symbol_rows D hmix hn (k := l) (show 0 ≤ 2*B by positivity)
    hma (fun t ht z w => (hb t ht z w).2.1) hs
  have hj := pse_symbol_rows D hmix hn hG hmb (hg R) hs
  obtain ⟨hrow,hpair,hfirst⟩ := H N hn d (2*(M*(N:ℝ)^(-(A+1)))) (by positivity)
    hmd (fun t ht => pse_difference_bound (b := d t) (by positivity) (h N hn t ht)) s hs
  let K := symbolKernel 2 d s
  have hK : Measurable (Function.uncurry K) := pse_symbol_meas (hmd s hs)
  have hsym : ∀ z w, K z w = K w z := cut_symbol_symm d s
  obtain ⟨hm,hiK,_⟩ := cut_symbol_center hsym hK hrow hpair
  have hc := pse_center_first hsym hK hrow hpair
  have he : L = pairKernelAverage (N := N) (separatelyCentredKernel μ K) := by
    have heK : K = fun z w => symbolKernel 2 a s z w - symbolKernel 2 b s z w := by
      funext z w
      simp only [K,d,symbolKernel,inner_sub_left]
      ring
    have heq : separatelyCentredKernel μ K = fun z w =>
        separatelyCentredKernel μ (symbolKernel 2 a s) z w -
        separatelyCentredKernel μ (symbolKernel 2 b s) z w := by
      rw [heK]
      exact funext fun z => funext fun w =>
        cut_symbol_center_sub (cut_symbol_symm a s) (cut_symbol_symm b s) hi hj z w
    rw [heq]
    exact funext fun Z => (indd_pairAvg_sub _ _ Z).symm
  rw [he]
  obtain ⟨hint,hbound⟩ := cut_discard_pair_first hn hm hiK
  refine ⟨hint,hbound.trans ((mul_le_mul_of_nonneg_left
    (hc.trans (mul_le_mul_of_nonneg_left hfirst (by norm_num))) hp.le).trans_eq ?_)⟩
  rw [show -(A+1) = -A + (-1) by ring, Real.rpow_add hp, Real.rpow_neg_one]
  field_simp
  <;> ring

#print axioms pse_full_tail

end RieszChaos.ProofsB
