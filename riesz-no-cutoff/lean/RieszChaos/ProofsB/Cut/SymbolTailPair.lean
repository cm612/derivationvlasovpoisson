module

public import RieszChaos.ProofsB.Cut.SymbolTail
public import RieszChaos.ProofsB.Cut.SymbolProduct

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set RieszChaos.Proofs
open scoped InnerProductSpace

theorem cut_symbol_shell_meas {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 < r)
    {a : Phase → Pos} (ha : Measurable a) :
    Measurable (Function.uncurry (mthree_raw_symbol_shell 2 χ r a)) := by
  have hm : Measurable (shellRieszKernel 2 χ r) := by
    have he : shellRieszKernel 2 χ r = fun x =>
        regularisedKernel 2 χ (r/2) x - regularisedKernel 2 χ r x :=
      funext (msh_shellRieszKernel_eq_sub 2 χ r)
    rw [he]
    exact (pr_regKernel_measurable hχ (by positivity)).sub (pr_regKernel_measurable hχ hr)
  exact ((ha.comp measurable_fst).sub (ha.comp measurable_snd)).inner
    (hm.comp ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))

theorem cut_symbol_shell_weight {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {q : ℝ} (hq : q ∈ cut_coul_midpoint_window) {N : ℕ} (hn : 1 ≤ N)
    {b : Phase → Pos} {M : ℝ} (hM : 0 ≤ M) {k : ℕ}
    (h : ∀ z, ‖b z‖ ≤ M * japaneseBracket z ^ k) (z w : Phase) :
    |mthree_raw_symbol_shell 2 χ ((expScalesCoulomb q).r N) b z w| ≤
      10*M*(N:ℝ)^2 * japaneseBracket z ^ k * japaneseBracket w ^ k := by
  let g := fun x => japaneseBracket x ^ k
  have hg (x : Phase) : 1 ≤ g x := one_le_pow₀ (pr_jb_one_le x)
  have hz := le_mul_of_one_le_right (zero_le_one.trans (hg z)) (hg w)
  have hw := le_mul_of_one_le_left (zero_le_one.trans (hg w)) (hg z)
  have hd : ‖b z - b w‖ ≤ 2*M*g z*g w := by
    refine (norm_sub_le _ _).trans ((add_le_add (h z) (h w)).trans ?_)
    exact (add_le_add (mul_le_mul_of_nonneg_left hz hM)
      (mul_le_mul_of_nonneg_left hw hM)).trans_eq (by ring)
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul hd (cut_symbol_shell_supremum hχ hq hn _)
    (norm_nonneg _) ((norm_nonneg _).trans hd)).trans_eq ?_)
  unfold g
  ring

set_option maxHeartbeats 670000 in
theorem cut_symbol_tail_pair {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ : ℝ} (hτ : 0 < τ) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ profileTimeInterval T,
    [IsProbabilityMeasure (vlasovMeasure f s)] → ∀ q ∈ cut_coul_midpoint_window,
      let R := (expScalesCoulomb q).r N
      let b := mthree_truncated_symbol χ ((N:ℝ)^τ) a
      let L := fun Z : Config N => pairKernelAverage (cut_mid_Q T f a χ R s) Z -
        pairKernelAverage (cut_mid_Q T f b χ R s) Z
      Integrable L (productLaw f s N) ∧ configL1Norm f s L ≤ C*(N:ℝ)^(-A) := by
  obtain ⟨k,M,hM,h⟩ := cut_symbol_tail_point ha hχ hτ (A+2)
  obtain ⟨C,hC,H⟩ := cut_symbol_product hf k
  obtain ⟨l,B,hB,hb⟩ := ha.bound 0
  obtain ⟨_,_,H₀⟩ := cut_symbol_product hf l
  refine ⟨C*(10*M),by positivity,?_⟩
  intro N hn s hs hμ q hq R b L
  let _ := hμ
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hR : 0 < R := by change 0 < (N:ℝ)^(-q); positivity
  let μ := vlasovMeasure f s
  let d := fun z => a s z - b s z
  let K := mthree_raw_symbol_shell 2 χ R (a s)
  let J := mthree_raw_symbol_shell 2 χ R d
  have hm := (ha.smooth s hs).continuous.measurable
  have hd : Measurable d := hm.sub
    (mthree_truncated_symbol_smooth ha hχ ((N:ℝ)^τ) s hs).continuous.measurable
  have hL (z : Phase) : ‖a s z‖ ≤ B*japaneseBracket z^l := by
    have ht := hb s hs z
    rwa [norm_iteratedFDeriv_zero] at ht
  have hK := (H₀ s hs N K (mthree_raw_symbol_shell_comm _ _ _ _)
    (cut_symbol_shell_meas hχ hR hm) _ (by positivity)
    (cut_symbol_shell_weight hχ hq hn hB hL)).1
  obtain ⟨hj,hi,hnorm⟩ := H s hs N J (mthree_raw_symbol_shell_comm _ _ _ _)
    (cut_symbol_shell_meas hχ hR hd) (10*(M*(N:ℝ)^(-(A+2)))*(N:ℝ)^2) (by positivity)
    (cut_symbol_shell_weight hχ hq hn (by positivity) (h N hn s hs))
  have he : cut_mid_Q T f b χ R s = fun z w =>
      cut_mid_Q T f a χ R s z w - separatelyCentredKernel μ J z w := by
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
    have he' : cut_mid_Q T f a χ R s = fun z w =>
        cut_mid_Q T f b χ R s z w + separatelyCentredKernel μ J z w := by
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

end RieszChaos.ProofsB
