module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S11Migrate.M7.M7VariationCore
public import RieszChaos.ProofsB.TwoLaw.S5LocalS5IndependentDerivExplicit

/-! Version for two laws of
`RieszChaos.ProofsB.S11Migrate.M7.M7VariationCore`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

noncomputable def m7InitC_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : GPath α T f) : ℝ :=
  let K := vlasovFieldLipConst_gen (α := α) (T := T) (f := f) hbase
  1 + 2 * (K * Real.exp K)

lemma m7InitC_nonneg_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : GPath α T f) : 0 ≤ m7InitC_gen hbase := by
  have hK1 := vlasovFieldLipConst_one_le_gen (α := α) (T := T) (f := f) hbase
  have hK0 : 0 ≤ vlasovFieldLipConst_gen (α := α) (T := T) (f := f) hbase :=
    le_trans zero_le_one hK1
  dsimp [m7InitC_gen]
  positivity

lemma one_le_m7InitC_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : GPath α T f) : 1 ≤ m7InitC_gen hbase := by
  have hK1 := vlasovFieldLipConst_one_le_gen (α := α) (T := T) (f := f) hbase
  have hK0 : 0 ≤ vlasovFieldLipConst_gen (α := α) (T := T) (f := f) hbase :=
    le_trans zero_le_one hK1
  have hexp : 0 < Real.exp (vlasovFieldLipConst_gen (α := α) (T := T) (f := f) hbase) :=
    Real.exp_pos _
  dsimp [m7InitC_gen]
  nlinarith [mul_nonneg hK0 hexp.le]

theorem m7_variationSize_independentPathTs_le_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : GPath α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {Z : Config N} {k : Fin N}
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hzero : s = 0 →
      HasDerivAt (fun r : ℝ => Φ r 0 (Z k)) (vlasovField α f 0 (Z k)) 0) :
    variationSize (mathcalTs α T N s u Z
      (fun σ r Z' => independentPath Φ σ r (Z' k))) u ≤
      m7InitC_gen hbase * ‖predictionDelta α f s N Z k‖ := by
  have hT : 0 ≤ T := le_trans hs.1 hs.2
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hC0 := m7InitC_nonneg_gen hbase
  have hC1 := one_le_m7InitC_gen hbase
  rcases eq_or_lt_of_le hu0 with h0 | hpos
  · 
    have hu_eq : u = 0 := h0.symm
    subst hu_eq
    have hder : HasDerivAt (fun r : ℝ => independentPath Φ s r (Z k))
        (vlasovField α f s (Z k)) 0 := by
      rcases eq_or_lt_of_le hs.1 with hs0 | hspos
      · subst hs0
        simpa [independentPath] using hzero rfl
      · exact hasDerivAt_independentPath_zero_of_pos α f hΦ hs hT hspos (Z k)
    have hval := mathcalTs_independentPath_zero_of_hasDerivAt hΦ hs hder
    rw [hval]
    have hfid : fderiv ℝ (fun z : Phase => Φ s s z) (Z k) =
        ContinuousLinearMap.id ℝ Phase := by
      have hfun : (fun z : Phase => Φ s s z) = fun z : Phase => z := by
        funext z
        exact hΦ.identity s hsP z
      rw [hfun]
      simp
    rw [hfid]
    have hvar : variationSize ((0 : Pos), predictionDelta α f s N Z k) 0 =
        ‖predictionDelta α f s N Z k‖ := by
      simp [variationSize, position, velocity, div_zero]
    rw [ContinuousLinearMap.id_apply, hvar]
    calc ‖predictionDelta α f s N Z k‖
        = 1 * ‖predictionDelta α f s N Z k‖ := (one_mul _).symm
      _ ≤ m7InitC_gen hbase * ‖predictionDelta α f s N Z k‖ :=
          mul_le_mul_of_nonneg_right hC1 (norm_nonneg _)
  · 
    have ht0 : 0 < s + u := by linarith [hs.1, hpos]
    have ht1 : s + u < T + 1 := by linarith [hs.2, hu1]
    have hval := mathcalTs_independentPath (N := N) (Z := Z) (k := k)
      hΦ hs ht0 ht1
    rw [hval]
    have hK1 := vlasovFieldLipConst_one_le_gen (α := α) (T := T) (f := f) hbase
    have hK0 : 0 ≤ vlasovFieldLipConst_gen (α := α) (T := T) (f := f) hbase :=
      le_trans zero_le_one hK1
    have hexp : 0 ≤ Real.exp (vlasovFieldLipConst_gen (α := α) (T := T) (f := f) hbase) :=
      (Real.exp_pos _).le
    have hL : ‖fderiv ℝ (fun w : Phase => Φ (s + u) s w) (Z k) -
        ContinuousLinearMap.id ℝ Phase‖ ≤
        (vlasovFieldLipConst_gen (α := α) (T := T) (f := f) hbase *
          Real.exp (vlasovFieldLipConst_gen (α := α) (T := T) (f := f) hbase)) * u := by
      have h := norm_fderiv_independentPath_sub_id_le_explicit_gen (α := α) (T := T)
        (f := f) (Φ := Φ) hbase hΦ hs hT hu0 hu1.le u ⟨hu0, le_rfl⟩ (Z k)
      simpa [independentPath, mul_assoc] using h
    have hvar := variationSize_fderiv_zero_delta_le α Φ (N := N) s u Z k
      (predictionDelta α f s N Z k) (mul_nonneg hK0 hexp) hu0 hu1.le hL
    simpa [m7InitC_gen, predictionDelta, mul_assoc] using hvar

theorem m7_backgroundVariationTs_zero_le_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {k : Fin N} {u : ℝ} {Z : Config N}
    (hbase : GPath α T f) (hrow : IsSignScaleRow row) (hN : 2 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hu0 : 0 ≤ u) (huH : u ≤ signH row N)
    (hzero : s = 0 →
      HasDerivAt (fun r : ℝ => flow.Φ r 0 (Z k))
        (vlasovField α f 0 (Z k)) 0) :
    variationSize
        (backgroundVariationTs α T χ row flow.Φ n s N i j 0 k u Z) u ≤
      m7InitC_gen hbase * ‖predictionDelta α f s N Z k‖ := by
  have hu1 : u < 1 := lt_of_le_of_lt huH (signH_lt_one_of_two_le row hrow hN)
  have h := m7_variationSize_independentPathTs_le_gen (Φ := flow.Φ) hbase
    flow.characteristic hs hu0 hu1 (Z := Z) (k := k) hzero
  simpa [backgroundVariationTs, backgroundPath, independentPath] using h

theorem m7_testedVariationTs_zero_le_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j start : Fin N} {u : ℝ} {Z : Config N}
    (hbase : GPath α T f) (hrow : IsSignScaleRow row) (hN : 2 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hu0 : 0 ≤ u) (huH : u ≤ signH row N)
    (hzero : s = 0 →
      HasDerivAt (fun r : ℝ => flow.Φ r 0 (Z start))
        (vlasovField α f 0 (Z start)) 0) :
    variationSize
        (testedVariationTs α T χ row flow.Φ n s N i j start 0 u Z) u ≤
      m7InitC_gen hbase * ‖predictionDelta α f s N Z start‖ := by
  have hu1 : u < 1 := lt_of_le_of_lt huH (signH_lt_one_of_two_le row hrow hN)
  have h := m7_variationSize_independentPathTs_le_gen (Φ := flow.Φ) hbase
    flow.characteristic hs hu0 hu1 (Z := Z) (k := start) hzero
  simpa [testedVariationTs, testedPath, independentPath] using h

end RieszChaos.ProofsB.S11Migrate.M7
