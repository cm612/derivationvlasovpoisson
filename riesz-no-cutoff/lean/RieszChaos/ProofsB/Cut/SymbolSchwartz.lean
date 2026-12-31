module

public import RieszChaos.ProofsB.Cut.SymbolTail

@[expose] public section
namespace RieszChaos.ProofsB

open Set RieszChaos.Proofs

set_option maxHeartbeats 420000 in
/-- The order of the polynomial envelope can be chosen after fixing the
number of jets. This gives arbitrarily many powers of decay for the product. -/
theorem cut_symbol_schwartz {T : ℝ} {f : ℝ → Phase → ℝ} (hf : UniformSchwartz T f)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a) (n l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase, ∀ j ≤ n,
      japaneseBracket z ^ l * ‖iteratedFDeriv ℝ j (f s • a s) z‖ ≤ C := by
  obtain ⟨k,B,hB,H⟩ := mthree_symbol_ball_jets ha n
  choose D hD hd using fun i => hf.bound i (l+k)
  let M := ∑ i ∈ Finset.range (n+1), D i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hD i
  refine ⟨2^n*(M*B),by positivity,?_⟩
  intro s hs z j hj
  have hz := pr_jb_one_le z
  have hp := zero_lt_one.trans_le hz
  have hq : phaseNorm z ≤ 2 * japaneseBracket z := by
    have h : phaseNorm z ≤ japaneseBracket z := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hb := H _ hz s hs z hq
  have he := norm_iteratedFDeriv_smul_le (hf.contDiff s hs) (ha.smooth s hs) z (n := j) (by simp)
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg hp.le l)).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)*(M*B) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hij := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hM' : D i ≤ M := Finset.single_le_sum (f := D) (fun t _ => hD t)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hij.trans hj)))
      have h₁ := (hd i s hs z).trans hM'
      have h₂ := hb (j-i) ((Nat.sub_le _ _).trans hj)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity))
        (by positivity)).trans ?_
      rw [pow_add] at h₁
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h₁ hB) (Nat.cast_nonneg (j.choose i)))
    _ = (2:ℝ)^j*(M*B) := by
      rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow]
      norm_num
    _ ≤ _ := by gcongr; norm_num

theorem cut_symbol_truncated_schwartz {T : ℝ} {f : ℝ → Phase → ℝ} (hf : UniformSchwartz T f)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (n l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ s ∈ profileTimeInterval T, ∀ z : Phase, ∀ j ≤ n,
      japaneseBracket z ^ l *
        ‖iteratedFDeriv ℝ j (f s • mthree_truncated_symbol χ R a s) z‖ ≤ C := by
  obtain ⟨A,hA,hcut⟩ := mthree_symbol_cutoff_jets hχ n
  obtain ⟨B,hB,hb⟩ := cut_symbol_schwartz hf ha n l
  refine ⟨2^n*(A*B),by positivity,?_⟩
  intro R hR s hs z j hj
  have hR₀ := zero_lt_one.trans_le hR
  have heq : f s • mthree_truncated_symbol χ R a s =
      mthree_symbol_cutoff χ R • (f s • a s) := by
    funext w
    exact smul_comm (f s w) (mthree_symbol_cutoff χ R w) (a s w)
  rw [heq]
  have hp := japaneseBracket_pos z
  have hd : ContDiff ℝ (⊤ : ℕ∞) (f s • a s) := (hf.contDiff s hs).smul (ha.smooth s hs)
  have he := norm_iteratedFDeriv_smul_le (mthree_symbol_cutoff_smooth hχ R) hd z (n := j) (by simp)
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg hp.le l)).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)*(A*B) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hij := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h₁ := (hcut R hR₀ i (hij.trans hj) z).trans (mul_le_of_le_one_right hA
        (pow_le_one₀ (inv_nonneg.mpr hR₀.le) (inv_le_one_of_one_le₀ hR)))
      have h₂ := hb s hs z (j-i) ((Nat.sub_le _ _).trans hj)
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
        (mul_le_mul h₁ h₂ (by positivity) hA) (Nat.cast_nonneg (j.choose i)))
    _ = (2:ℝ)^j*(A*B) := by
      rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow]
      norm_num
    _ ≤ _ := by gcongr; norm_num

end RieszChaos.ProofsB
