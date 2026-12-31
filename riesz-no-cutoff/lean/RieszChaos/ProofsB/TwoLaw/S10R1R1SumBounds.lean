module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.R1.R1SumBounds
public import RieszChaos.ProofsB.TwoLaw.S10R1R1NodA1
public import RieszChaos.ProofsB.TwoLaw.S10R1R1NodA2

/-! Version for two laws of
`RieszChaos.ProofsB.S10.R1.R1SumBounds`:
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

lemma lintegral_nA1_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N)
    {Cqk : ℝ} (hCqk : 0 ≤ Cqk)
    (hQKp : ∀ z z' : Phase,
      Qdiff α χ row N (signB row N) z z' ≤ Cqk * Kforce α z z')
    {A0 Aws Aq : ℝ} (hA0 : 0 ≤ A0) (hAws : 0 ≤ Aws) (hAq : 0 ≤ Aq)
    (hfst1 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c)
          ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal A0)
    (hsnd0 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z)
          ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal A0)
    (hw1 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
          (Cqk * Kforce α c z)) ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal Aws)
    (hw0 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z *
          (Cqk * Kforce α c z)) ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal Aws)
    (hq : ∀ c : Phase,
      ∫⁻ z : Phase, QdiffE α χ row N (signB row N) c z ∂(vlasovMeasure (lawN N) s) ≤
        ENNReal.ofReal Aq) :
    ∫⁻ Z : Config N, ENNReal.ofReal (nA1 α χ row N flow.Φ s i j Z)
        ∂(productLaw (lawN N) s N) ≤
      ENNReal.ofReal (2 * (N : ℝ) ^ 2 * (A0 * A0 * Aq) + 4 * (N : ℝ) * (Aws * A0)) := by
  classical
  let I := predictionIndexSet i j
  let μ := productLaw (lawN N) s N
  let cst : ℝ := 2 / (N : ℝ) ^ 2
  have hc0 : 0 ≤ cst := by positivity
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hAprod : 0 ≤ A0 * A0 * Aq := by positivity
  have hB0 : 0 ≤ Aws * A0 := mul_nonneg hAws hA0
  have htermNonneg : ∀ k v b p Z, 0 ≤ tA1 α χ row N flow.Φ s k v b p Z := fun k v b p Z => by
    unfold tA1
    exact mul_nonneg (mul_nonneg
      (Jker_nonneg hrow hN (Or.inr rfl) flow.Φ s _ _)
      (Jker_nonneg hrow hN (Or.inl rfl) flow.Φ s _ _))
      (Qdiff_nonneg α χ row N (signB row N) _ _)
  have hExpand : ∀ Z : Config N, ENNReal.ofReal (nA1 α χ row N flow.Φ s i j Z) =
      ENNReal.ofReal cst *
        ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase v,
          ENNReal.ofReal (tA1 α χ row N flow.Φ s k v b p Z) := by
    intro Z
    unfold nA1
    dsimp only
    rw [ENNReal.ofReal_mul hc0]
    congr 1
    refine ofReal_sum4_dep (predictionIndexSet i j) (fun v _ => I.erase v) _ ?_
    intro k hk v hv b hb p hp
    exact htermNonneg k v b p Z
  have hsum_meas : Measurable (fun Z : Config N =>
      ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase v,
        ENNReal.ofReal (tA1 α χ row N flow.Φ s k v b p Z)) := by
    refine Finset.measurable_sum I fun k hk => Finset.measurable_sum I fun v hv =>
      Finset.measurable_sum (I.erase k) fun b hb =>
        Finset.measurable_sum (I.erase v) fun p hp =>
          measurable_config_tA1E (flow := flow) s hχ hrow hN k v b p
  have hterm : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k, ∀ p ∈ I.erase v,
      ∫⁻ Z : Config N, ENNReal.ofReal (tA1 α χ row N flow.Φ s k v b p Z) ∂μ ≤
        ENNReal.ofReal (A0 * A0 * Aq) +
          (if k = p then ENNReal.ofReal (Aws * A0) else 0) +
          (if b = p then ENNReal.ofReal (Aws * A0) else 0) := by
    intro k hk v hv b hb p hp
    have hkb : k ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
    have hpv : p ≠ v := (Finset.mem_erase.mp hp).1
    exact tA1_lintegral_le_gen hbase hframe hχ hrow hs hN k v b p hkb hpv
      hCqk hQKp hA0 hAws hAq hfst1 hsnd0 hw1 hw0 hq
  have hsumle : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase v,
        ∫⁻ Z : Config N, ENNReal.ofReal (tA1 α χ row N flow.Φ s k v b p Z) ∂μ) ≤
      ENNReal.ofReal ((N : ℝ) ^ 4 * (A0 * A0 * Aq) + 2 * (N : ℝ) ^ 3 * (Aws * A0)) := by
    have hstep : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase v,
          ∫⁻ Z : Config N, ENNReal.ofReal (tA1 α χ row N flow.Φ s k v b p Z) ∂μ) ≤
        ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase v,
          ENNReal.ofReal (A0 * A0 * Aq + (if k = p then Aws * A0 else 0) +
            (if b = p then Aws * A0 else 0)) := by
      refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun v hv =>
        Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun p hp => ?_
      exact (hterm k hk v hv b hb p hp).trans
        (le_of_eq (ofReal_row_bound_eq hA0 hAws hAq (k = p) (b = p)).symm)
    refine hstep.trans ?_
    have hnonneg : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k, ∀ p ∈ I.erase v,
        0 ≤ A0 * A0 * Aq + (if k = p then Aws * A0 else 0) +
          (if b = p then Aws * A0 else 0) := by
      intro k hk v hv b hb p hp
      have h1 : 0 ≤ (if k = p then Aws * A0 else 0) := by split_ifs <;> positivity
      have h2 : 0 ≤ (if b = p then Aws * A0 else 0) := by split_ifs <;> positivity
      positivity
    rw [← ofReal_sum4_dep I (fun v _ => I.erase v) _ hnonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsplit : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase v,
          (A0 * A0 * Aq + (if k = p then Aws * A0 else 0) +
            (if b = p then Aws * A0 else 0))) =
        (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase v, A0 * A0 * Aq) +
        (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase v,
          (if k = p then Aws * A0 else 0)) +
        (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase v,
          (if b = p then Aws * A0 else 0)) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hsplit]
    have h1 : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase v, A0 * A0 * Aq) ≤
        (N : ℝ) ^ 4 * (A0 * A0 * Aq) :=
      (sum4_erase_le_full I (fun _ _ _ _ => A0 * A0 * Aq) (fun _ _ _ _ => hAprod)).trans
        (sum4_const_le I hAprod)
    have h2 : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase v,
          (if k = p then Aws * A0 else 0)) ≤ (N : ℝ) ^ 3 * (Aws * A0) :=
      (sum4_erase_le_full I (fun k v b p => if k = p then Aws * A0 else 0)
        (fun k v b p => by split_ifs <;> positivity)).trans
        (sum4_if_eq_left_le I hB0)
    have h3 : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase v,
          (if b = p then Aws * A0 else 0)) ≤ (N : ℝ) ^ 3 * (Aws * A0) :=
      (sum4_erase_le_full I (fun k v b p => if b = p then Aws * A0 else 0)
        (fun k v b p => by split_ifs <;> positivity)).trans
        (sum4_if_eq_right_le I hB0)
    linarith
  calc ∫⁻ Z : Config N, ENNReal.ofReal (nA1 α χ row N flow.Φ s i j Z) ∂μ
      = ENNReal.ofReal cst *
          (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase v,
            ∫⁻ Z : Config N, ENNReal.ofReal (tA1 α χ row N flow.Φ s k v b p Z) ∂μ) := by
        rw [lintegral_congr hExpand, lintegral_const_mul _ hsum_meas,
          lintegral_finset_sum4_dep I (fun v _ => I.erase v)
            (fun k v b p Z => ENNReal.ofReal (tA1 α χ row N flow.Φ s k v b p Z))
            (fun k hk v hv b hb p hp => measurable_config_tA1E (flow := flow) s hχ hrow hN k v b p)]
    _ ≤ ENNReal.ofReal cst *
          ENNReal.ofReal ((N : ℝ) ^ 4 * (A0 * A0 * Aq) +
            2 * (N : ℝ) ^ 3 * (Aws * A0)) :=
        mul_le_mul_of_nonneg_left hsumle zero_le
    _ = ENNReal.ofReal (cst * ((N : ℝ) ^ 4 * (A0 * A0 * Aq) +
          2 * (N : ℝ) ^ 3 * (Aws * A0))) := by
        rw [← ENNReal.ofReal_mul hc0]
    _ = ENNReal.ofReal (2 * (N : ℝ) ^ 2 * (A0 * A0 * Aq) +
          4 * (N : ℝ) * (Aws * A0)) := by
        congr 1
        dsimp only [cst]
        field_simp [hNne]
        ring

lemma lintegral_nA2_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N)
    {Cqk : ℝ} (hCqk : 0 ≤ Cqk)
    (hQKp : ∀ z z' : Phase,
      Qdiff α χ row N (signB row N) z z' ≤ Cqk * Kforce α z z')
    {A0 Aws Aq : ℝ} (hA0 : 0 ≤ A0) (hAws : 0 ≤ Aws) (hAq : 0 ≤ Aq)
    (hfst1 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c)
          ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal A0)
    (hsnd1 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s c z)
          ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal A0)
    (hfst0 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c)
          ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal A0)
    (hsnd0 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z)
          ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal A0)
    (hw1 : ∀ c z0 : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
          (Cqk * Kforce α z z0)) ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal Aws)
    (hw0 : ∀ c z0 : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c *
          (Cqk * Kforce α z z0)) ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal Aws)
    (hq : ∀ c : Phase,
      ∫⁻ z : Phase, QdiffE α χ row N (signB row N) c z ∂(vlasovMeasure (lawN N) s) ≤
        ENNReal.ofReal Aq) :
    ∫⁻ Z : Config N, ENNReal.ofReal (nA2 α χ row N flow.Φ s i j Z)
        ∂(productLaw (lawN N) s N) ≤
      ENNReal.ofReal (2 * (N : ℝ) ^ 2 * (A0 * A0 * Aq) + 4 * (N : ℝ) * (Aws * A0)) := by
  classical
  let I := predictionIndexSet i j
  let μ := productLaw (lawN N) s N
  let cst : ℝ := 2 / (N : ℝ) ^ 2
  have hc0 : 0 ≤ cst := by positivity
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hAprod : 0 ≤ A0 * A0 * Aq := by positivity
  have hB0 : 0 ≤ Aws * A0 := mul_nonneg hAws hA0
  have htermNonneg : ∀ k v b p Z, 0 ≤ tA2 α χ row N flow.Φ s k v b p Z := fun k v b p Z => by
    unfold tA2
    exact mul_nonneg (mul_nonneg
      (Jker_nonneg hrow hN (Or.inr rfl) flow.Φ s _ _)
      (Jker_nonneg hrow hN (Or.inl rfl) flow.Φ s _ _))
      (Qdiff_nonneg α χ row N (signB row N) _ _)
  have hExpand : ∀ Z : Config N, ENNReal.ofReal (nA2 α χ row N flow.Φ s i j Z) =
      ENNReal.ofReal cst *
        ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase b,
          ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z) := by
    intro Z
    unfold nA2
    dsimp only
    rw [ENNReal.ofReal_mul hc0]
    congr 1
    refine ofReal_sum4_dep (predictionIndexSet i j) (fun _ b => I.erase b) _ ?_
    intro k hk v hv b hb p hp
    exact htermNonneg k v b p Z
  have hsum_meas : Measurable (fun Z : Config N =>
      ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase b,
        ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z)) := by
    refine Finset.measurable_sum I fun k hk => Finset.measurable_sum I fun v hv =>
      Finset.measurable_sum (I.erase k) fun b hb =>
        Finset.measurable_sum (I.erase b) fun p hp =>
          measurable_config_tA2E (flow := flow) s hχ hrow hN k v b p
  have hterm : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k, ∀ p ∈ I.erase b,
      ∫⁻ Z : Config N, ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z) ∂μ ≤
        ENNReal.ofReal (A0 * A0 * Aq) +
          (if v = p then ENNReal.ofReal (Aws * A0) else 0) +
          (if k = p then ENNReal.ofReal (Aws * A0) else 0) := by
    intro k hk v hv b hb p hp
    have hkb : k ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
    have hpb : p ≠ b := (Finset.mem_erase.mp hp).1
    exact tA2_lintegral_le_gen hbase hframe hχ hrow hs hN k v b p hkb hpb
      hCqk hQKp hA0 hAws hAq hfst1 hsnd1 hfst0 hsnd0 hw1 hw0 hq
  have hsumle : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase b,
        ∫⁻ Z : Config N, ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z) ∂μ) ≤
      ENNReal.ofReal ((N : ℝ) ^ 4 * (A0 * A0 * Aq) + 2 * (N : ℝ) ^ 3 * (Aws * A0)) := by
    have hstep : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase b,
          ∫⁻ Z : Config N, ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z) ∂μ) ≤
        ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase b,
          ENNReal.ofReal (A0 * A0 * Aq + (if v = p then Aws * A0 else 0) +
            (if k = p then Aws * A0 else 0)) := by
      refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun v hv =>
        Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun p hp => ?_
      exact (hterm k hk v hv b hb p hp).trans
        (le_of_eq (ofReal_row_bound_eq hA0 hAws hAq (v = p) (k = p)).symm)
    refine hstep.trans ?_
    have hnonneg : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k, ∀ p ∈ I.erase b,
        0 ≤ A0 * A0 * Aq + (if v = p then Aws * A0 else 0) +
          (if k = p then Aws * A0 else 0) := by
      intro k hk v hv b hb p hp
      have h1 : 0 ≤ (if v = p then Aws * A0 else 0) := by split_ifs <;> positivity
      have h2 : 0 ≤ (if k = p then Aws * A0 else 0) := by split_ifs <;> positivity
      positivity
    rw [← ofReal_sum4_dep I (fun _ b => I.erase b) _ hnonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsplit : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase b,
          (A0 * A0 * Aq + (if v = p then Aws * A0 else 0) +
            (if k = p then Aws * A0 else 0))) =
        (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase b, A0 * A0 * Aq) +
        (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase b,
          (if v = p then Aws * A0 else 0)) +
        (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase b,
          (if k = p then Aws * A0 else 0)) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hsplit]
    have h1 : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase b, A0 * A0 * Aq) ≤
        (N : ℝ) ^ 4 * (A0 * A0 * Aq) :=
      (sum4_erase_b_le_full I (fun _ _ _ _ => A0 * A0 * Aq) (fun _ _ _ _ => hAprod)).trans
        (sum4_const_le I hAprod)
    have h2 : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase b,
          (if v = p then Aws * A0 else 0)) ≤ (N : ℝ) ^ 3 * (Aws * A0) :=
      (sum4_erase_b_le_full I (fun k v b p => if v = p then Aws * A0 else 0)
        (fun k v b p => by split_ifs <;> positivity)).trans
        (sum4_if_eq_snd_le I hB0)
    have h3 : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase b,
          (if k = p then Aws * A0 else 0)) ≤ (N : ℝ) ^ 3 * (Aws * A0) :=
      (sum4_erase_b_le_full I (fun k v b p => if k = p then Aws * A0 else 0)
        (fun k v b p => by split_ifs <;> positivity)).trans
        (sum4_if_eq_left_le I hB0)
    linarith
  calc ∫⁻ Z : Config N, ENNReal.ofReal (nA2 α χ row N flow.Φ s i j Z) ∂μ
      = ENNReal.ofReal cst *
          (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase b,
            ∫⁻ Z : Config N, ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z) ∂μ) := by
        rw [lintegral_congr hExpand, lintegral_const_mul _ hsum_meas,
          lintegral_finset_sum4_dep I (fun _ b => I.erase b)
            (fun k v b p Z => ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z))
            (fun k hk v hv b hb p hp => measurable_config_tA2E (flow := flow) s hχ hrow hN k v b p)]
    _ ≤ ENNReal.ofReal cst *
          ENNReal.ofReal ((N : ℝ) ^ 4 * (A0 * A0 * Aq) +
            2 * (N : ℝ) ^ 3 * (Aws * A0)) :=
        mul_le_mul_of_nonneg_left hsumle zero_le
    _ = ENNReal.ofReal (cst * ((N : ℝ) ^ 4 * (A0 * A0 * Aq) +
          2 * (N : ℝ) ^ 3 * (Aws * A0))) := by
        rw [← ENNReal.ofReal_mul hc0]
    _ = ENNReal.ofReal (2 * (N : ℝ) ^ 2 * (A0 * A0 * Aq) +
          4 * (N : ℝ) * (Aws * A0)) := by
        congr 1
        dsimp only [cst]
        field_simp [hNne]
        ring

end RieszChaos.ProofsB.S10.R1
