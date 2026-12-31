module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.R1.R1SumB
public import RieszChaos.ProofsB.TwoLaw.S10R1R1NodA3

/-! Version for two laws of
`RieszChaos.ProofsB.S10.R1.R1SumB`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

lemma lintegral_nA3_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N)
    {A0 Kr : ℝ} (hA0 : 0 ≤ A0) (hKr : 0 ≤ Kr)
    (hfst1 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c)
          ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal A0)
    (hsnd0 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z)
          ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal A0)
    (hK : ∀ c : Phase,
      ∫⁻ z : Phase, KforceE α c z ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal Kr) :
    ∫⁻ Z : Config N, ENNReal.ofReal (nA3 α χ row N flow.Φ s i j Z)
        ∂(productLaw (lawN N) s N) ≤
      ENNReal.ofReal (2 * (N : ℝ) * (A0 * A0 * Kr)) := by
  classical
  let I := predictionIndexSet i j
  let μ := productLaw (lawN N) s N
  let cst : ℝ := 2 / (N : ℝ) ^ 2
  let C : ℝ := A0 * A0 * Kr
  have hc0 : 0 ≤ cst := by positivity
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hC0 : 0 ≤ C := by positivity
  have htermNonneg : ∀ k v b Z, 0 ≤ tA3 α row N flow.Φ s k v b i Z := fun k v b Z => by
    unfold tA3
    exact mul_nonneg (mul_nonneg
      (Jker_nonneg hrow hN (Or.inr rfl) flow.Φ s _ _)
      (Jker_nonneg hrow hN (Or.inl rfl) flow.Φ s _ _))
      (Kforce_nonneg α _ _)
  have hExpand : ∀ Z : Config N, ENNReal.ofReal (nA3 α χ row N flow.Φ s i j Z) =
      ENNReal.ofReal cst *
        ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
          ENNReal.ofReal (tA3 α row N flow.Φ s k v b i Z) := by
    intro Z
    unfold nA3
    dsimp only
    rw [ENNReal.ofReal_mul hc0]
    congr 1
    refine ofReal_sum3_dep (predictionIndexSet i j) _ ?_
    intro k hk v hv b hb
    exact htermNonneg k v b Z
  have hsum_meas : Measurable (fun Z : Config N =>
      ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
        ENNReal.ofReal (tA3 α row N flow.Φ s k v b i Z)) := by
    refine Finset.measurable_sum I fun k hk => Finset.measurable_sum I fun v hv =>
      Finset.measurable_sum (I.erase k) fun b hb =>
        measurable_config_tA3E (flow := flow) s hrow hN k v b i
  have hterm : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k,
      ∫⁻ Z : Config N, ENNReal.ofReal (tA3 α row N flow.Φ s k v b i Z) ∂μ ≤
        ENNReal.ofReal C := by
    intro k hk v hv b hb
    have hkb : k ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
    have hki : k ≠ i := (mem_predictionIndexSet.mp hk).1
    have hvi : v ≠ i := (mem_predictionIndexSet.mp hv).1
    have hbi : b ≠ i := (mem_predictionIndexSet.mp (Finset.mem_erase.mp hb).2).1
    exact tA3_lintegral_le_gen hbase hframe hrow hs hN k v b i hkb hki hvi hbi
      hA0 hKr hfst1 hsnd0 hK
  have hsumle : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
        ∫⁻ Z : Config N, ENNReal.ofReal (tA3 α row N flow.Φ s k v b i Z) ∂μ) ≤
      ENNReal.ofReal ((N : ℝ) ^ 3 * C) := by
    have hstep : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
          ∫⁻ Z : Config N, ENNReal.ofReal (tA3 α row N flow.Φ s k v b i Z) ∂μ) ≤
        ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ENNReal.ofReal C :=
      Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun v hv =>
        Finset.sum_le_sum fun b hb => hterm k hk v hv b hb
    refine hstep.trans ?_
    have hEq : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ENNReal.ofReal C) =
        ENNReal.ofReal (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, C) :=
      (ofReal_sum3_dep I (fun _ _ _ => C) (fun _ _ _ _ _ _ => hC0)).symm
    rw [hEq]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (sum3_erase_le_full I (fun _ _ _ => C) (fun _ _ _ => hC0)).trans
      (sum3_const_le I hC0)
  calc ∫⁻ Z : Config N, ENNReal.ofReal (nA3 α χ row N flow.Φ s i j Z) ∂μ
      = ENNReal.ofReal cst *
          (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
            ∫⁻ Z : Config N, ENNReal.ofReal (tA3 α row N flow.Φ s k v b i Z) ∂μ) := by
        rw [lintegral_congr hExpand, lintegral_const_mul _ hsum_meas,
          lintegral_finset_sum3_dep I
            (fun k v b Z => ENNReal.ofReal (tA3 α row N flow.Φ s k v b i Z))
            (fun k hk v hv b hb => measurable_config_tA3E (flow := flow) s hrow hN k v b i)]
    _ ≤ ENNReal.ofReal cst * ENNReal.ofReal ((N : ℝ) ^ 3 * C) :=
        mul_le_mul_of_nonneg_left hsumle zero_le
    _ = ENNReal.ofReal (cst * ((N : ℝ) ^ 3 * C)) := by
        rw [← ENNReal.ofReal_mul hc0]
    _ = ENNReal.ofReal (2 * (N : ℝ) * C) := by
        congr 1
        dsimp only [cst]
        field_simp [hNne]
    _ = ENNReal.ofReal (2 * (N : ℝ) * (A0 * A0 * Kr)) := by
        dsimp only [C]

lemma lintegral_nA4_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N)
    {A0 Kr : ℝ} (hA0 : 0 ≤ A0) (hKr : 0 ≤ Kr)
    (hsnd1 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s c z)
          ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal A0)
    (hsnd0 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z)
          ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal A0)
    (hK : ∀ c : Phase,
      ∫⁻ z : Phase, KforceE α c z ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal Kr) :
    ∫⁻ Z : Config N, ENNReal.ofReal (nA4 α χ row N flow.Φ s i j Z)
        ∂(productLaw (lawN N) s N) ≤
      ENNReal.ofReal (2 * (N : ℝ) * (A0 * A0 * Kr)) := by
  classical
  let I := predictionIndexSet i j
  let μ := productLaw (lawN N) s N
  let cst : ℝ := 2 / (N : ℝ) ^ 2
  let C : ℝ := A0 * A0 * Kr
  have hc0 : 0 ≤ cst := by positivity
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hC0 : 0 ≤ C := by positivity
  have htermNonneg : ∀ k v b Z, 0 ≤ tA4 α row N flow.Φ s k v b i Z := fun k v b Z => by
    unfold tA4
    exact mul_nonneg (mul_nonneg
      (Jker_nonneg hrow hN (Or.inr rfl) flow.Φ s _ _)
      (Jker_nonneg hrow hN (Or.inl rfl) flow.Φ s _ _))
      (Kforce_nonneg α _ _)
  have hExpand : ∀ Z : Config N, ENNReal.ofReal (nA4 α χ row N flow.Φ s i j Z) =
      ENNReal.ofReal cst *
        ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
          ENNReal.ofReal (tA4 α row N flow.Φ s k v b i Z) := by
    intro Z
    unfold nA4
    dsimp only
    rw [ENNReal.ofReal_mul hc0]
    congr 1
    refine ofReal_sum3_dep (predictionIndexSet i j) _ ?_
    intro k hk v hv b hb
    exact htermNonneg k v b Z
  have hsum_meas : Measurable (fun Z : Config N =>
      ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
        ENNReal.ofReal (tA4 α row N flow.Φ s k v b i Z)) := by
    refine Finset.measurable_sum I fun k hk => Finset.measurable_sum I fun v hv =>
      Finset.measurable_sum (I.erase k) fun b hb =>
        measurable_config_tA4E (flow := flow) s hrow hN k v b i
  have hterm : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k,
      ∫⁻ Z : Config N, ENNReal.ofReal (tA4 α row N flow.Φ s k v b i Z) ∂μ ≤
        ENNReal.ofReal C := by
    intro k hk v hv b hb
    have hkb : k ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
    have hki : k ≠ i := (mem_predictionIndexSet.mp hk).1
    have hvi : v ≠ i := (mem_predictionIndexSet.mp hv).1
    have hbi : b ≠ i := (mem_predictionIndexSet.mp (Finset.mem_erase.mp hb).2).1
    exact tA4_lintegral_le_gen hbase hframe hrow hs hN k v b i hkb hki hvi hbi
      hA0 hKr hsnd1 hsnd0 hK
  have hsumle : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
        ∫⁻ Z : Config N, ENNReal.ofReal (tA4 α row N flow.Φ s k v b i Z) ∂μ) ≤
      ENNReal.ofReal ((N : ℝ) ^ 3 * C) := by
    have hstep : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
          ∫⁻ Z : Config N, ENNReal.ofReal (tA4 α row N flow.Φ s k v b i Z) ∂μ) ≤
        ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ENNReal.ofReal C :=
      Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun v hv =>
        Finset.sum_le_sum fun b hb => hterm k hk v hv b hb
    refine hstep.trans ?_
    have hEq : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ENNReal.ofReal C) =
        ENNReal.ofReal (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, C) :=
      (ofReal_sum3_dep I (fun _ _ _ => C) (fun _ _ _ _ _ _ => hC0)).symm
    rw [hEq]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (sum3_erase_le_full I (fun _ _ _ => C) (fun _ _ _ => hC0)).trans
      (sum3_const_le I hC0)
  calc ∫⁻ Z : Config N, ENNReal.ofReal (nA4 α χ row N flow.Φ s i j Z) ∂μ
      = ENNReal.ofReal cst *
          (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
            ∫⁻ Z : Config N, ENNReal.ofReal (tA4 α row N flow.Φ s k v b i Z) ∂μ) := by
        rw [lintegral_congr hExpand, lintegral_const_mul _ hsum_meas,
          lintegral_finset_sum3_dep I
            (fun k v b Z => ENNReal.ofReal (tA4 α row N flow.Φ s k v b i Z))
            (fun k hk v hv b hb => measurable_config_tA4E (flow := flow) s hrow hN k v b i)]
    _ ≤ ENNReal.ofReal cst * ENNReal.ofReal ((N : ℝ) ^ 3 * C) :=
        mul_le_mul_of_nonneg_left hsumle zero_le
    _ = ENNReal.ofReal (cst * ((N : ℝ) ^ 3 * C)) := by
        rw [← ENNReal.ofReal_mul hc0]
    _ = ENNReal.ofReal (2 * (N : ℝ) * C) := by
        congr 1
        dsimp only [cst]
        field_simp [hNne]
    _ = ENNReal.ofReal (2 * (N : ℝ) * (A0 * A0 * Kr)) := by
        dsimp only [C]

end RieszChaos.ProofsB.S10.R1
