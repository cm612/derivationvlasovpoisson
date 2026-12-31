module

public import RieszChaos.ProofsB.Cut.SymbolTailPair
public import RieszChaos.ProofsB.PolySymbol.PseProduct

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set MeasureTheory RieszChaos.Proofs
open scoped ENNReal InnerProductSpace

set_option maxHeartbeats 670000 in
theorem pse_symbol_tail_pair (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ : ℝ} (hτ : 0 < τ) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T,
    [IsProbabilityMeasure (vlasovMeasure (D.F N) s)] → ∀ q ∈ cut_coul_midpoint_window,
      let R := (expScalesCoulomb q).r N
      let b := mthree_truncated_symbol χ ((N:ℝ)^τ) a
      let L := fun Z : Config N => pairKernelAverage (cut_mid_Q D.T (D.F N) a χ R s) Z -
        pairKernelAverage (cut_mid_Q D.T (D.F N) b χ R s) Z
      Integrable L (productLaw (D.F N) s N) ∧ configL1Norm (D.F N) s L ≤ C*(N:ℝ)^(-A) := by
  obtain ⟨k,M,hM,h⟩ := cut_symbol_tail_point ha hχ hτ (A+2)
  obtain ⟨C,hC,H⟩ := pse_symbol_product D hmix k
  obtain ⟨l,B,hB,hb⟩ := ha.bound 0
  obtain ⟨_,_,H₀⟩ := pse_symbol_product D hmix l
  refine ⟨C*(10*M),by positivity,?_⟩
  intro N hn s hs hμ q hq R b L
  let _ := hμ
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hR : 0 < R := by change 0 < (N:ℝ)^(-q); positivity
  let μ := vlasovMeasure (D.F N) s
  let d := fun z => a s z - b s z
  let K := mthree_raw_symbol_shell 2 χ R (a s)
  let J := mthree_raw_symbol_shell 2 χ R d
  have hm := (ha.smooth s hs).continuous.measurable
  have hd : Measurable d := hm.sub
    (mthree_truncated_symbol_smooth ha hχ ((N:ℝ)^τ) s hs).continuous.measurable
  have hL (z : Phase) : ‖a s z‖ ≤ B*japaneseBracket z^l := by
    have ht := hb s hs z
    rwa [norm_iteratedFDeriv_zero] at ht
  have hK := (H₀ s hs N hn K (mthree_raw_symbol_shell_comm _ _ _ _)
    (cut_symbol_shell_meas hχ hR hm) _ (by positivity)
    (cut_symbol_shell_weight hχ hq hn hB hL)).1
  obtain ⟨hj,hi,hnorm⟩ := H s hs N hn J (mthree_raw_symbol_shell_comm _ _ _ _)
    (cut_symbol_shell_meas hχ hR hd) (10*(M*(N:ℝ)^(-(A+2)))*(N:ℝ)^2) (by positivity)
    (cut_symbol_shell_weight hχ hq hn (by positivity) (h N hn s hs))
  have he : cut_mid_Q D.T (D.F N) b χ R s = fun z w =>
      cut_mid_Q D.T (D.F N) a χ R s z w - separatelyCentredKernel μ J z w := by
    have heq : mthree_raw_symbol_shell 2 χ R (b s) = fun z w => K z w - J z w := by
      funext z w
      simp only [K,J,d,mthree_raw_symbol_shell,inner_sub_left]
      ring
    change separatelyCentredKernel μ (mthree_raw_symbol_shell 2 χ R (b s)) = _
    rw [heq]
    exact funext fun z => funext fun w => cut_symbol_center_sub
      (mthree_raw_symbol_shell_comm _ _ _ _) (mthree_raw_symbol_shell_comm _ _ _ _) hK hj z w
  have heL : L = pairKernelAverage (N := N) (separatelyCentredKernel μ J) := by
    funext Z
    have he' : cut_mid_Q D.T (D.F N) a χ R s = fun z w =>
        cut_mid_Q D.T (D.F N) b χ R s z w + separatelyCentredKernel μ J z w := by
      rw [he]
      ext z w
      exact (sub_add_cancel _ _).symm
    unfold L
    rw [he',indg_pairAvg_add]
    ring
  rw [heL]
  refine ⟨hi,hnorm.trans_eq ?_⟩
  have hpow : (N:ℝ)^(-(A+2)) * (N:ℝ)^2 = (N:ℝ)^(-A) := by
    rw [← Real.rpow_two,← Real.rpow_add hp,show -(A+2)+2 = -A by ring]
  rw [← hpow]
  ring

#print axioms pse_symbol_tail_pair

end RieszChaos.ProofsB
