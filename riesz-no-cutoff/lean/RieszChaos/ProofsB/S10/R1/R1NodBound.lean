module

public import RieszChaos.ProofsB.S10.R1.R1Nod

@[expose] public section
/-!
# Bounds for the non-diagonal sums `nA1`, `nA2`, `nA3`, `nA4`

These rely only on the S9 moment bounds, the S2 closeness and the
integrability of the bare kernel; no good-event input is used.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

lemma lintegral_finset_sum4 {ι1 ι2 ι3 ι4 Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s1 : Finset ι1) (s2 : Finset ι2) (s3 : Finset ι3) (s4 : Finset ι4)
    (g : ι1 → ι2 → ι3 → ι4 → Ω → ℝ≥0∞)
    (hg : ∀ a ∈ s1, ∀ b ∈ s2, ∀ c ∈ s3, ∀ d ∈ s4, Measurable (g a b c d)) :
    ∫⁻ ω, (∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, g a b c d ω) ∂μ =
      ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, ∫⁻ ω, g a b c d ω ∂μ := by
  classical
  refine (lintegral_finsetSum s1 (fun a ha => ?_)).trans ?_
  · exact Finset.measurable_sum _ fun b hb =>
      Finset.measurable_sum _ fun c hc =>
        Finset.measurable_sum _ fun d hd => hg a ha b hb c hc d hd
  · refine Finset.sum_congr rfl fun a ha => ?_
    refine (lintegral_finsetSum s2 (fun b hb => ?_)).trans ?_
    · exact Finset.measurable_sum _ fun c hc =>
        Finset.measurable_sum _ fun d hd => hg a ha b hb c hc d hd
    · refine Finset.sum_congr rfl fun b hb => ?_
      refine (lintegral_finsetSum s3 (fun c hc => ?_)).trans ?_
      · exact Finset.measurable_sum _ fun d hd => hg a ha b hb c hc d hd
      · refine Finset.sum_congr rfl fun c hc => ?_
        exact lintegral_finsetSum s4 (fun d hd => hg a ha b hb c hc d hd)

lemma lintegral_finset_sum3 {ι1 ι2 ι3 Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s1 : Finset ι1) (s2 : Finset ι2) (s3 : Finset ι3)
    (g : ι1 → ι2 → ι3 → Ω → ℝ≥0∞)
    (hg : ∀ a ∈ s1, ∀ b ∈ s2, ∀ c ∈ s3, Measurable (g a b c)) :
    ∫⁻ ω, (∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, g a b c ω) ∂μ =
      ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∫⁻ ω, g a b c ω ∂μ := by
  classical
  refine (lintegral_finsetSum s1 (fun a ha => ?_)).trans ?_
  · exact Finset.measurable_sum _ fun b hb =>
      Finset.measurable_sum _ fun c hc => hg a ha b hb c hc
  · refine Finset.sum_congr rfl fun a ha => ?_
    refine (lintegral_finsetSum s2 (fun b hb => ?_)).trans ?_
    · exact Finset.measurable_sum _ fun c hc => hg a ha b hb c hc
    · exact Finset.sum_congr rfl fun b hb => lintegral_finsetSum s3
        (fun c hc => hg a ha b hb c hc)

lemma ofReal_sum4 {ι1 ι2 ι3 ι4 : Type*} (s1 : Finset ι1) (s2 : Finset ι2)
    (s3 : Finset ι3) (s4 : Finset ι4) (f : ι1 → ι2 → ι3 → ι4 → ℝ)
    (hf : ∀ a ∈ s1, ∀ b ∈ s2, ∀ c ∈ s3, ∀ d ∈ s4, 0 ≤ f a b c d) :
    ENNReal.ofReal (∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, f a b c d) =
      ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, ENNReal.ofReal (f a b c d) := by
  rw [ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun c hc => ?_
        exact ENNReal.ofReal_sum_of_nonneg (fun d hd => hf a ha b hb c hc d hd)
      · exact fun c hc => Finset.sum_nonneg fun d hd => hf a ha b hb c hc d hd
    · exact fun b hb => Finset.sum_nonneg fun c hc =>
        Finset.sum_nonneg fun d hd => hf a ha b hb c hc d hd
  · exact fun a ha => Finset.sum_nonneg fun b hb =>
      Finset.sum_nonneg fun c hc => Finset.sum_nonneg fun d hd => hf a ha b hb c hc d hd

lemma ofReal_sum3 {ι1 ι2 ι3 : Type*} (s1 : Finset ι1) (s2 : Finset ι2)
    (s3 : Finset ι3) (f : ι1 → ι2 → ι3 → ℝ)
    (hf : ∀ a ∈ s1, ∀ b ∈ s2, ∀ c ∈ s3, 0 ≤ f a b c) :
    ENNReal.ofReal (∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, f a b c) =
      ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ENNReal.ofReal (f a b c) := by
  rw [ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun b hb => ?_
      exact ENNReal.ofReal_sum_of_nonneg (fun c hc => hf a ha b hb c hc)
    · exact fun b hb => Finset.sum_nonneg fun c hc => hf a ha b hb c hc
  · exact fun a ha => Finset.sum_nonneg fun b hb =>
      Finset.sum_nonneg fun c hc => hf a ha b hb c hc

lemma card_predictionIndexSet_le {N : ℕ} (i j : Fin N) :
    (predictionIndexSet i j).card ≤ N := by
  calc (predictionIndexSet i j).card ≤ (Finset.univ : Finset (Fin N)).card :=
        Finset.card_le_univ _
    _ = N := by simp

lemma sum4_const_le {N : ℕ} (I : Finset (Fin N)) {B : ℝ} (hB : 0 ≤ B) :
    ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I, ∑ p ∈ I, B ≤ (N : ℝ) ^ 4 * B := by
  have hcard_nat : I.card ≤ N := by
    calc I.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ I
      _ = N := by simp
  have hcard : (I.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard_nat
  have hEq : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I, ∑ p ∈ I, B) = ((I.card : ℝ) ^ 4) * B := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hEq]
  gcongr

lemma sum3_const_le {N : ℕ} (I : Finset (Fin N)) {B : ℝ} (hB : 0 ≤ B) :
    ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I, B ≤ (N : ℝ) ^ 3 * B := by
  have hcard_nat : I.card ≤ N := by
    calc I.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ I
      _ = N := by simp
  have hcard : (I.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard_nat
  have hEq : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I, B) = ((I.card : ℝ) ^ 3) * B := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hEq]
  gcongr

lemma sum4_if_eq_left_le {N : ℕ} (I : Finset (Fin N)) {B : ℝ} (hB : 0 ≤ B) :
    ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I, ∑ p ∈ I, (if k = p then B else 0) ≤
      (N : ℝ) ^ 3 * B := by
  have hinner : ∀ k v b : Fin N, ∑ p ∈ I, (if k = p then B else 0) =
      if k ∈ I then B else 0 := by
    intro k v b
    simpa using (Finset.sum_ite_eq I k (fun _ => B))
  have hstep : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I, ∑ p ∈ I, (if k = p then B else 0)) =
      ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I, B := by
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun v hv =>
      Finset.sum_congr rfl fun b hb => ?_
    rw [hinner k v b, if_pos hk]
  rw [hstep]
  exact sum3_const_le I hB

lemma sum4_if_eq_right_le {N : ℕ} (I : Finset (Fin N)) {B : ℝ} (hB : 0 ≤ B) :
    ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I, ∑ p ∈ I, (if b = p then B else 0) ≤
      (N : ℝ) ^ 3 * B := by
  have hinner : ∀ k v b : Fin N, ∑ p ∈ I, (if b = p then B else 0) =
      if b ∈ I then B else 0 := by
    intro k v b
    simpa using (Finset.sum_ite_eq I b (fun _ => B))
  have hstep : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I, ∑ p ∈ I, (if b = p then B else 0)) =
      ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I, B := by
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun v hv =>
      Finset.sum_congr rfl fun b hb => ?_
    rw [hinner k v b, if_pos hb]
  rw [hstep]
  exact sum3_const_le I hB

lemma sum_erase_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s.erase a, f i ≤ ∑ i ∈ s, f i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a s) (fun i hi _ => hf i hi)

lemma sum4_erase_le_full {N : ℕ} (I : Finset (Fin N))
    (F : Fin N → Fin N → Fin N → Fin N → ℝ)
    (hF : ∀ k v b p, 0 ≤ F k v b p) :
    ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase v, F k v b p ≤
      ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I, ∑ p ∈ I, F k v b p := by
  refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun v hv => ?_
  have h1 : (∑ b ∈ I.erase k, ∑ p ∈ I.erase v, F k v b p) ≤
      ∑ b ∈ I.erase k, ∑ p ∈ I, F k v b p := by
    refine Finset.sum_le_sum fun b hb =>
      sum_erase_le_sum I v (fun p => F k v b p) (fun p hp => hF k v b p)
  have h2 : (∑ b ∈ I.erase k, ∑ p ∈ I, F k v b p) ≤
      ∑ b ∈ I, ∑ p ∈ I, F k v b p :=
    sum_erase_le_sum I k (fun b => ∑ p ∈ I, F k v b p)
      (fun b hb => Finset.sum_nonneg fun p hp => hF k v b p)
  exact h1.trans h2

lemma sum3_erase_le_full {N : ℕ} (I : Finset (Fin N))
    (F : Fin N → Fin N → Fin N → ℝ) (hF : ∀ k v b, 0 ≤ F k v b) :
    ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, F k v b ≤
      ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I, F k v b := by
  refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun v hv => ?_
  exact sum_erase_le_sum I k (fun b => F k v b) (fun b hb => hF k v b)

/-- Bundled leaf estimates used for the non-diagonal sums. -/
structure NodLeafData (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (flow : IndependentVlasovFlow α T f) (row : ScalesRow) (s : ℝ) (ε : ℝ) where
  Cf : ℝ
  hCf0 : 0 ≤ Cf
  hfst : ∀ᶠ N : ℕ in atTop, 1 ≤ N → ∀ lval : ℝ, IsS2Radius row N lval → ∀ c : Phase,
    ∫⁻ z : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s z c)
        ∂(vlasovMeasure f s) ≤
      ENNReal.ofReal (Cf * (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ))
  hsnd : ∀ᶠ N : ℕ in atTop, 1 ≤ N → ∀ lval : ℝ, IsS2Radius row N lval → ∀ c : Phase,
    ∫⁻ z : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s c z)
        ∂(vlasovMeasure f s) ≤
      ENNReal.ofReal (Cf * (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ))
  Cw : ℝ
  hCw0 : 0 ≤ Cw
  hwfst : ∀ᶠ N : ℕ in atTop, 1 ≤ N → ∀ lval : ℝ, IsS2Radius row N lval →
    ∀ c : Phase, ∀ ζ : Pos,
    ∫⁻ z : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s z c *
        ‖rieszKernel α (position z - ζ)‖) ∂(vlasovMeasure f s) ≤
      ENNReal.ofReal (Cw * (N : ℝ) ^ ε / (N : ℝ))
  hwsnd : ∀ᶠ N : ℕ in atTop, 1 ≤ N → ∀ lval : ℝ, IsS2Radius row N lval →
    ∀ c : Phase, ∀ ζ : Pos,
    ∫⁻ z : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s c z *
        ‖rieszKernel α (position z - ζ)‖) ∂(vlasovMeasure f s) ≤
      ENNReal.ofReal (Cw * (N : ℝ) ^ ε / (N : ℝ))
  Cq : ℝ
  hCq0 : 0 ≤ Cq
  hq : ∀ᶠ N : ℕ in atTop, 1 ≤ N → ∀ lval : ℝ, IsS2Radius row N lval → ∀ ξ : Phase,
    ∫⁻ z : Phase, QdiffE α χ row N lval ξ z ∂(vlasovMeasure f s) ≤
      ENNReal.ofReal (Cq * lval ^ (1 + (row.d : ℝ)))
  Cqk : ℝ
  hCqk0 : 0 ≤ Cqk
  hQK : ∀ (row : ScalesRow), IsSignScaleRow row → ∀ {N : ℕ}, 1 ≤ N →
    ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N → ∀ z z' : Phase,
      Qdiff α χ row N lval z z' ≤ Cqk * Kforce α z z'
  Kr : ℝ
  hKr0 : 0 ≤ Kr
  hK : ∀ c : Phase,
    ∫⁻ z : Phase, KforceE α c z ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Kr

lemma exists_nodLeafData
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInput α T f χ flow s) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : NodLeafData α T f χ flow row s ε, True := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨Cf1, hCf1_0, hCf1⟩ :=
    Jker_first_lintegral_fst_le hbase hframe hrow hs hS9 ε hε
  obtain ⟨Cf2, hCf2_0, hCf2⟩ :=
    Jker_first_lintegral_le hbase hframe hrow hs hS9 ε hε
  let Cf := max Cf1 Cf2
  have hCf0 : 0 ≤ Cf := le_trans hCf1_0 (le_max_left _ _)
  obtain ⟨Cw1, hCw1_0, hCw1⟩ :=
    Jker_weighted_lintegral_fst_le hbase hframe hα hrow hs hS9 ε hε
  obtain ⟨Cw2, hCw2_0, hCw2⟩ :=
    Jker_weighted_lintegral_le hbase hframe hα hrow hs hS9 ε hε
  let Cw := max Cw1 Cw2
  have hCw0 : 0 ≤ Cw := le_trans hCw1_0 (le_max_left _ _)
  obtain ⟨Cq, hCq0, hCq⟩ :=
    Qdiff_lintegral_le (Φ := flow.Φ) hbase hframe hχ hrow hα hd2 hs
  obtain ⟨Cqk, hCqk0, hQK⟩ := exists_Qdiff_le_Kforce hα hχ
  obtain ⟨Kr, hKr0, hKr⟩ := Kforce_lintegral_le (f := f) hbase hα
  refine ⟨{
    Cf := Cf
    hCf0 := hCf0
    hfst := ?_
    hsnd := ?_
    Cw := Cw
    hCw0 := hCw0
    hwfst := ?_
    hwsnd := ?_
    Cq := Cq
    hCq0 := hCq0
    hq := ?_
    Cqk := Cqk
    hCqk0 := hCqk0
    hQK := hQK
    Kr := Kr
    hKr0 := hKr0
    hK := ?_ }, trivial⟩
  · filter_upwards [hCf1] with N hN
    intro hN1 lval hlval c
    refine (hN lval hlval c).trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : Cf1 ≤ Cf := le_max_left _ _
    have hbase0 : 0 ≤ (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ) := by positivity
    calc Cf1 * (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ)
        = Cf1 * ((N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ)) := by ring
      _ ≤ Cf * ((N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ)) := mul_le_mul_of_nonneg_right hle hbase0
      _ = Cf * (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ) := by ring
  · filter_upwards [hCf2] with N hN
    intro hN1 lval hlval c
    refine (hN lval hlval c).trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : Cf2 ≤ Cf := le_max_right _ _
    have hbase0 : 0 ≤ (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ) := by positivity
    calc Cf2 * (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ)
        = Cf2 * ((N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ)) := by ring
      _ ≤ Cf * ((N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ)) := mul_le_mul_of_nonneg_right hle hbase0
      _ = Cf * (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ) := by ring
  · filter_upwards [hCw1] with N hN
    intro hN1 lval hlval c ζ
    refine (hN lval hlval c ζ).trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : Cw1 ≤ Cw := le_max_left _ _
    have hbase0 : 0 ≤ (N : ℝ) ^ ε / (N : ℝ) := by positivity
    calc Cw1 * (N : ℝ) ^ ε / (N : ℝ)
        = Cw1 * ((N : ℝ) ^ ε / (N : ℝ)) := by ring
      _ ≤ Cw * ((N : ℝ) ^ ε / (N : ℝ)) := mul_le_mul_of_nonneg_right hle hbase0
      _ = Cw * (N : ℝ) ^ ε / (N : ℝ) := by ring
  · filter_upwards [hCw2] with N hN
    intro hN1 lval hlval c ζ
    refine (hN lval hlval c ζ).trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : Cw2 ≤ Cw := le_max_right _ _
    have hbase0 : 0 ≤ (N : ℝ) ^ ε / (N : ℝ) := by positivity
    calc Cw2 * (N : ℝ) ^ ε / (N : ℝ)
        = Cw2 * ((N : ℝ) ^ ε / (N : ℝ)) := by ring
      _ ≤ Cw * ((N : ℝ) ^ ε / (N : ℝ)) := mul_le_mul_of_nonneg_right hle hbase0
      _ = Cw * (N : ℝ) ^ ε / (N : ℝ) := by ring
  · filter_upwards [hCq] with N hN
    intro hN1 lval hlval ξ
    exact hN lval hlval ξ
  · intro c
    exact hKr s hsprof c

end RieszChaos.ProofsB.S10.R1
