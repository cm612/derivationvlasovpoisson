module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.Cut.SymbolAdaptive

/-! # The slowly truncated polynomial symbol has the bounds of the score of a mixture -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter
open scoped Topology

/-- The bracket is at least one. -/
private lemma psj_one_le_bracket (z : Phase) : 1 ≤ japaneseBracket z := by
  unfold japaneseBracket
  have h : Real.sqrt 1 ≤ Real.sqrt (1 + phaseNormSq z) :=
    Real.sqrt_le_sqrt (by linarith [phaseNormSq_nonneg z])
  rwa [Real.sqrt_one] at h

/-- The bracket is at most `1 + 2R` on the ball of radius `2R`. -/
private lemma psj_bracket_le {R : ℝ} (hR : 1 ≤ R) {z : Phase} (hz : phaseNorm z ≤ 2 * R) :
    japaneseBracket z ≤ 1 + 2 * R := by
  unfold japaneseBracket
  have h0 : 0 ≤ phaseNorm z := Real.sqrt_nonneg _
  have hsq : phaseNormSq z = phaseNorm z ^ 2 := (Real.sq_sqrt (phaseNormSq_nonneg z)).symm
  rw [show 1 + 2 * R = Real.sqrt ((1 + 2 * R) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Uniform in the radius `R ≥ 1`: all jets up to order `m` of the truncated symbol are bounded
by a fixed power of the bracket. -/
private lemma psj_bracket_jets {T : ℝ} {a : ℝ → Phase → Pos}
    (ha : UniformPolynomialSymbolBounds T a) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (m : ℕ) :
    ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ∀ j ≤ m, ‖iteratedFDeriv ℝ j (mthree_truncated_symbol χ R a s) z‖ ≤
        C * japaneseBracket z ^ k := by
  obtain ⟨A, hA0, hcut⟩ := mthree_symbol_cutoff_jets hχ m
  choose K B hB hbound using ha.bound
  obtain ⟨k, hKk⟩ : ∃ k : ℕ, ∀ i ≤ m, K i ≤ k :=
    ⟨∑ i ∈ Finset.range (m + 1), K i, fun i hi =>
      Finset.single_le_sum (f := K) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))⟩
  obtain ⟨S, hS0, hSB⟩ : ∃ S : ℝ, 0 ≤ S ∧ ∀ i ≤ m, B i ≤ S :=
    ⟨∑ i ∈ Finset.range (m + 1), B i, Finset.sum_nonneg (fun i _ => hB i), fun i hi =>
      Finset.single_le_sum (f := B) (fun i _ => hB i) (Finset.mem_range.mpr (by omega))⟩
  refine ⟨k, 2 ^ m * A * S, by positivity, ?_⟩
  intro R hR s hs z j hj
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hbr1 := psj_one_le_bracket z
  have hbr0 : 0 ≤ japaneseBracket z := zero_le_one.trans hbr1
  have hprod := norm_iteratedFDeriv_smul_le (mthree_symbol_cutoff_smooth hχ R)
    (ha.smooth s hs) z (n := j) (by simp)
  refine hprod.trans ?_
  have hterms : ∀ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (mthree_symbol_cutoff χ R) z‖ *
          ‖iteratedFDeriv ℝ (j - i) (a s) z‖ ≤
        (j.choose i : ℝ) * (A * (S * japaneseBracket z ^ k)) := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hc' : ‖iteratedFDeriv ℝ i (mthree_symbol_cutoff χ R) z‖ ≤ A :=
      (hcut R hR0 i (hij.trans hj) z).trans (mul_le_of_le_one_right hA0
        (pow_le_one₀ (inv_nonneg.mpr hR0.le) (inv_le_one_of_one_le₀ hR)))
    have ha' : ‖iteratedFDeriv ℝ (j - i) (a s) z‖ ≤ S * japaneseBracket z ^ k :=
      (hbound (j - i) s hs z).trans (mul_le_mul (hSB (j - i) (by omega))
        (pow_le_pow_right₀ hbr1 (hKk (j - i) (by omega))) (pow_nonneg hbr0 _) hS0)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hc' ha' (norm_nonneg _) hA0) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (A * (S * japaneseBracket z ^ k)) :=
      Finset.sum_le_sum hterms
    _ = (2 : ℝ) ^ j * (A * (S * japaneseBracket z ^ k)) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      norm_num
    _ ≤ (2 : ℝ) ^ m * (A * (S * japaneseBracket z ^ k)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
        (mul_nonneg hA0 (mul_nonneg hS0 (pow_nonneg hbr0 _)))
    _ = _ := by ring

/-- For each radius `R ≥ 1`, every jet of order at most `m` of the truncated symbol is bounded,
uniformly in time and phase. -/
private lemma psj_fin {T : ℝ} {a : ℝ → Phase → Pos}
    (ha : UniformPolynomialSymbolBounds T a) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (m : ℕ)
    {R : ℝ} (hR : 1 ≤ R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (mthree_truncated_symbol χ R a s) z‖ ≤ D := by
  obtain ⟨k, C, hC, hbd⟩ := psj_bracket_jets ha hχ m
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  refine ⟨C * (1 + 2 * R) ^ k, mul_nonneg hC (by positivity), ?_⟩
  intro s hs z j hj
  by_cases hz : phaseNorm z ≤ 2 * R
  · calc
      _ ≤ C * japaneseBracket z ^ k := hbd R hR s hs z j hj
      _ ≤ C * (1 + 2 * R) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (psj_one_le_bracket z))
          (psj_bracket_le hR hz) k) hC
  · have hzero : mthree_truncated_symbol χ R a s =ᶠ[𝓝 z] (0 : Phase → Pos) := by
      filter_upwards [mthree_symbol_cutoff_exterior hχ hR0 (lt_of_not_ge hz)] with y hy
      change mthree_symbol_cutoff χ R y = 0 at hy
      simp [mthree_truncated_symbol, hy]
    rw [(hzero.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg hC (by positivity)

/-- The clamped truncated symbol is jointly continuous. -/
private lemma psj_clamp_cont {T : ℝ} (hT : 0 < T) {a : ℝ → Phase → Pos}
    (ha : UniformPolynomialSymbolBounds T a) :
    Continuous fun p : ℝ × Phase => a (flowClamp T p.1) p.2 := by
  have hC : Continuous fun p : ℝ × Phase => (flowClamp T p.1, p.2) :=
    ((continuous_flowClamp _).comp continuous_fst).prodMk continuous_snd
  exact continuousOn_univ.mp (ha.continuous.comp hC.continuousOn
    (fun p _ => ⟨flowClamp_mem hT p.1, mem_univ _⟩))

/-- The first derivative of the symbol is jointly continuous. -/
private lemma psj_fderiv_joint {T : ℝ} {a : ℝ → Phase → Pos}
    (ha : UniformPolynomialSymbolBounds T a) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (a p.1) p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
  have h := ha.continuous_iteratedFDeriv 1 one_pos
  refine ((continuousMultilinearCurryFin1 ℝ Phase Pos).continuous.comp_continuousOn h).congr ?_
  intro p _
  refine ContinuousLinearMap.ext fun v => ?_
  simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]

/-- The clamped first derivative of the symbol is jointly continuous. -/
private lemma psj_clamp_fderiv {T : ℝ} (hT : 0 < T) {a : ℝ → Phase → Pos}
    (ha : UniformPolynomialSymbolBounds T a) :
    Continuous fun p : ℝ × Phase => fderiv ℝ (a (flowClamp T p.1)) p.2 := by
  have hC : Continuous fun p : ℝ × Phase => (flowClamp T p.1, p.2) :=
    ((continuous_flowClamp _).comp continuous_fst).prodMk continuous_snd
  exact continuousOn_univ.mp ((psj_fderiv_joint ha).comp hC.continuousOn
    (fun p _ => ⟨flowClamp_mem hT p.1, mem_univ _⟩))

/-- The slowly truncated polynomial symbol has the bounds of the score of a mixture. -/
theorem psj_small {T : ℝ} (hT : 0 < T) {a : ℝ → Phase → Pos}
    (ha : UniformPolynomialSymbolBounds T a) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℕ → ℝ}
    (hR : cut_symbol_slow T a χ R) :
    CutSmallSymbol T (fun N => mthree_truncated_symbol χ (R N) a) := by
  unfold cut_symbol_slow at hR
  obtain ⟨hR1, hslow⟩ := hR
  have hA := psj_clamp_cont hT ha
  have hD := psj_clamp_fderiv hT ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hslow m ε hε)
    have hfin : ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (mthree_truncated_symbol χ (R N) a s) z‖ ≤ D :=
      fun N => psj_fin ha hχ m (hR1 N)
    choose D hD0 hDb using hfin
    have hS0 : 0 ≤ ∑ N ∈ Finset.range N₀, D N := Finset.sum_nonneg fun N _ => hD0 N
    refine ⟨1 + ∑ N ∈ Finset.range N₀, D N, by linarith, ?_⟩
    intro N hN t ht
    refine ⟨(mthree_truncated_symbol_smooth ha hχ (R N) t ht).of_le (by simp), fun i hi z => ?_⟩
    have hpow : 0 ≤ (N : ℝ) ^ ε := by positivity
    by_cases hlt : N < N₀
    · have hsum : D N ≤ ∑ N ∈ Finset.range N₀, D N :=
        Finset.single_le_sum (f := D) (fun N _ => hD0 N) (Finset.mem_range.mpr hlt)
      have hpow1 : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hN) hε.le
      calc
        _ ≤ D N := hDb N t ht z i hi
        _ ≤ (1 + ∑ N ∈ Finset.range N₀, D N) * (N : ℝ) ^ ε := by nlinarith
    · exact (hN₀ N (not_lt.mp hlt) t ht z i hi).trans
        (le_mul_of_one_le_left hpow (by linarith))
  · intro m
    obtain ⟨k, C, hC, hbd⟩ := psj_bracket_jets ha hχ m
    exact ⟨k, C, hC, fun N hN t ht z => hbd (R N) (hR1 N) t ht z m le_rfl⟩
  · intro N hN
    have hcc : Continuous (mthree_symbol_cutoff χ (R N)) :=
      (mthree_symbol_cutoff_smooth hχ (R N)).continuous
    exact (hcc.comp continuous_snd).smul hA
  · intro N hN
    have hcs := mthree_symbol_cutoff_smooth hχ (R N)
    have hcd : Differentiable ℝ (mthree_symbol_cutoff χ (R N)) := hcs.differentiable (by simp)
    have hfd : Continuous (fderiv ℝ (mthree_symbol_cutoff χ (R N))) :=
      hcs.continuous_fderiv (by simp)
    have key : ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
        fderiv ℝ (mthree_truncated_symbol χ (R N) a s) z =
          mthree_symbol_cutoff χ (R N) z • fderiv ℝ (a s) z +
            (fderiv ℝ (mthree_symbol_cutoff χ (R N)) z).smulRight (a s z) :=
      fun s hs z => fderiv_smul (hcd z) ((ha.smooth s hs).differentiable (by simp) z)
    have hG1 : Continuous fun p : ℝ × Phase =>
        mthree_symbol_cutoff χ (R N) p.2 • fderiv ℝ (a (flowClamp T p.1)) p.2 :=
      (hcs.continuous.comp continuous_snd).smul hD
    have hG2 : Continuous fun p : ℝ × Phase =>
        (fderiv ℝ (mthree_symbol_cutoff χ (R N)) p.2).smulRight (a (flowClamp T p.1) p.2) := by
      have hpair : Continuous fun p : ℝ × Phase =>
          (fderiv ℝ (mthree_symbol_cutoff χ (R N)) p.2, a (flowClamp T p.1) p.2) :=
        (hfd.comp continuous_snd).prodMk hA
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Phase Pos).continuous₂.comp hpair
    exact (hG1.add hG2).congr fun p => (key _ (flowClamp_mem hT p.1) p.2).symm

end RieszChaos.ProofsB
