module

public import RieszChaos.ProofsB.S10.R1.R1NodA3

@[expose] public section
/-!
# Assembled bounds for the four non-diagonal sums `nA1`, `nA2`, `nA3`, `nA4`
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

lemma lintegral_finset_sum4_dep {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (I : Finset (Fin N)) (J : Fin N → Fin N → Finset (Fin N))
    (G : Fin N → Fin N → Fin N → Fin N → Ω → ℝ≥0∞)
    (hG : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k, ∀ p ∈ J v b, Measurable (G k v b p)) :
    ∫⁻ ω, (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ J v b, G k v b p ω) ∂μ =
      ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ J v b,
        ∫⁻ ω, G k v b p ω ∂μ := by
  classical
  refine (lintegral_finsetSum I (fun k hk => ?_)).trans ?_
  · exact Finset.measurable_sum I fun v hv =>
      Finset.measurable_sum (I.erase k) fun b hb =>
        Finset.measurable_sum (J v b) fun p hp => hG k hk v hv b hb p hp
  · refine Finset.sum_congr rfl fun k hk => ?_
    refine (lintegral_finsetSum I (fun v hv => ?_)).trans ?_
    · exact Finset.measurable_sum (I.erase k) fun b hb =>
        Finset.measurable_sum (J v b) fun p hp => hG k hk v hv b hb p hp
    · refine Finset.sum_congr rfl fun v hv => ?_
      refine (lintegral_finsetSum (I.erase k) (fun b hb => ?_)).trans ?_
      · exact Finset.measurable_sum (J v b) fun p hp => hG k hk v hv b hb p hp
      · refine Finset.sum_congr rfl fun b hb => ?_
        exact lintegral_finsetSum (J v b) (fun p hp => hG k hk v hv b hb p hp)

lemma lintegral_finset_sum3_dep {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (I : Finset (Fin N))
    (G : Fin N → Fin N → Fin N → Ω → ℝ≥0∞)
    (hG : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k, Measurable (G k v b)) :
    ∫⁻ ω, (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, G k v b ω) ∂μ =
      ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∫⁻ ω, G k v b ω ∂μ := by
  classical
  refine (lintegral_finsetSum I (fun k hk => ?_)).trans ?_
  · exact Finset.measurable_sum I fun v hv =>
      Finset.measurable_sum (I.erase k) fun b hb => hG k hk v hv b hb
  · refine Finset.sum_congr rfl fun k hk => ?_
    refine (lintegral_finsetSum I (fun v hv => ?_)).trans ?_
    · exact Finset.measurable_sum (I.erase k) fun b hb => hG k hk v hv b hb
    · refine Finset.sum_congr rfl fun v hv => ?_
      exact lintegral_finsetSum (I.erase k) (fun b hb => hG k hk v hv b hb)

lemma ofReal_sum4_dep {N : ℕ} (I : Finset (Fin N)) (J : Fin N → Fin N → Finset (Fin N))
    (f : Fin N → Fin N → Fin N → Fin N → ℝ)
    (hf : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k, ∀ p ∈ J v b, 0 ≤ f k v b p) :
    ENNReal.ofReal (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ J v b, f k v b p) =
      ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ J v b,
        ENNReal.ofReal (f k v b p) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun k hk => Finset.sum_nonneg fun v hv =>
    Finset.sum_nonneg fun b hb => Finset.sum_nonneg fun p hp => hf k hk v hv b hb p hp)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun v hv => Finset.sum_nonneg fun b hb =>
    Finset.sum_nonneg fun p hp => hf k hk v hv b hb p hp)]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun b hb => Finset.sum_nonneg fun p hp =>
    hf k hk v hv b hb p hp)]
  refine Finset.sum_congr rfl fun b hb => ?_
  exact ENNReal.ofReal_sum_of_nonneg (fun p hp => hf k hk v hv b hb p hp)

lemma ofReal_sum3_dep {N : ℕ} (I : Finset (Fin N))
    (f : Fin N → Fin N → Fin N → ℝ)
    (hf : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k, 0 ≤ f k v b) :
    ENNReal.ofReal (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, f k v b) =
      ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ENNReal.ofReal (f k v b) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun k hk => Finset.sum_nonneg fun v hv =>
    Finset.sum_nonneg fun b hb => hf k hk v hv b hb)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun v hv => Finset.sum_nonneg fun b hb =>
    hf k hk v hv b hb)]
  refine Finset.sum_congr rfl fun v hv => ?_
  exact ENNReal.ofReal_sum_of_nonneg (fun b hb => hf k hk v hv b hb)

lemma sum4_if_eq_snd_le {N : ℕ} (I : Finset (Fin N)) {B : ℝ} (hB : 0 ≤ B) :
    ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I, ∑ p ∈ I, (if v = p then B else 0) ≤
      (N : ℝ) ^ 3 * B := by
  have hinner : ∀ k v b : Fin N, ∑ p ∈ I, (if v = p then B else 0) =
      if v ∈ I then B else 0 := by
    intro k v b
    simpa using (Finset.sum_ite_eq I v (fun _ => B))
  have hstep : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I, ∑ p ∈ I, (if v = p then B else 0)) =
      ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I, B := by
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun v hv =>
      Finset.sum_congr rfl fun b hb => ?_
    rw [hinner k v b, if_pos hv]
  rw [hstep]
  exact sum3_const_le I hB

lemma sum4_erase_b_le_full {N : ℕ} (I : Finset (Fin N))
    (F : Fin N → Fin N → Fin N → Fin N → ℝ)
    (hF : ∀ k v b p, 0 ≤ F k v b p) :
    ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase b, F k v b p ≤
      ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I, ∑ p ∈ I, F k v b p := by
  refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun v hv => ?_
  have h1 : (∑ b ∈ I.erase k, ∑ p ∈ I.erase b, F k v b p) ≤
      ∑ b ∈ I.erase k, ∑ p ∈ I, F k v b p := by
    refine Finset.sum_le_sum fun b hb => ?_
    exact sum_erase_le_sum I b (fun p => F k v b p) (fun p hp => hF k v b p)
  have h2 : (∑ b ∈ I.erase k, ∑ p ∈ I, F k v b p) ≤
      ∑ b ∈ I, ∑ p ∈ I, F k v b p :=
    sum_erase_le_sum I k (fun b => ∑ p ∈ I, F k v b p)
      (fun b hb => Finset.sum_nonneg fun p hp => hF k v b p)
  exact h1.trans h2

lemma measurable_config_KforceE (α : ℝ) {N : ℕ} (a b : Fin N) :
    Measurable (fun Z : Config N => KforceE α (Z a) (Z b)) := by
  have hpair : Measurable (fun Z : Config N => (Z a, Z b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  have h := (KforceE_measurable α).comp hpair
  simpa [Function.uncurry, Function.comp_def] using h

lemma measurable_config_tA1E {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} (s : ℝ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (k v b p : Fin N) :
    Measurable (fun Z : Config N =>
      ENNReal.ofReal (tA1 α χ row N flow.Φ s k v b p Z)) := by
  have hlB : IsS2Radius row N (signB row N) := Or.inl rfl
  have hlB' : IsS2Radius row N (signBPrime row N) := Or.inr rfl
  have h1 : 0 < signB row N := signB_pos' row hN
  have h1' : 0 < signBPrime row N := signBPrime_pos' row hN
  have hEq : (fun Z : Config N =>
      ENNReal.ofReal (tA1 α χ row N flow.Φ s k v b p Z)) =
      fun Z => ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v)) *
        ENNReal.ofReal (Jker row N (signB row N) flow.Φ s (Z v) (Z b)) *
        QdiffE α χ row N (signB row N) (Z v) (Z p) := by
    funext Z
    have hJ1nn := Jker_nonneg hrow hN hlB' flow.Φ s (Z k) (Z v)
    have hJ0nn := Jker_nonneg hrow hN hlB flow.Φ s (Z v) (Z b)
    have hQnn := Qdiff_nonneg α χ row N (signB row N) (Z v) (Z p)
    unfold tA1
    rw [ofReal_mul3_eq hJ1nn hJ0nn hQnn]
    rfl
  rw [hEq]
  exact ((measurable_config_JkerE flow s hrow hN h1' k v).mul
    (measurable_config_JkerE flow s hrow hN h1 v b)).mul
    (measurable_config_QdiffE (α := α) hχ row N (signB row N) (k := v) (v := p))

lemma measurable_config_tA2E {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} (s : ℝ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (k v b p : Fin N) :
    Measurable (fun Z : Config N =>
      ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z)) := by
  have hlB : IsS2Radius row N (signB row N) := Or.inl rfl
  have hlB' : IsS2Radius row N (signBPrime row N) := Or.inr rfl
  have h1 : 0 < signB row N := signB_pos' row hN
  have h1' : 0 < signBPrime row N := signBPrime_pos' row hN
  have hEq : (fun Z : Config N =>
      ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z)) =
      fun Z => ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v)) *
        ENNReal.ofReal (Jker row N (signB row N) flow.Φ s (Z v) (Z b)) *
        QdiffE α χ row N (signB row N) (Z b) (Z p) := by
    funext Z
    have hJ1nn := Jker_nonneg hrow hN hlB' flow.Φ s (Z k) (Z v)
    have hJ0nn := Jker_nonneg hrow hN hlB flow.Φ s (Z v) (Z b)
    have hQnn := Qdiff_nonneg α χ row N (signB row N) (Z b) (Z p)
    unfold tA2
    rw [ofReal_mul3_eq hJ1nn hJ0nn hQnn]
    rfl
  rw [hEq]
  exact ((measurable_config_JkerE flow s hrow hN h1' k v).mul
    (measurable_config_JkerE flow s hrow hN h1 v b)).mul
    (measurable_config_QdiffE (α := α) hχ row N (signB row N) (k := b) (v := p))

lemma measurable_config_tA3E {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} (s : ℝ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (k v b i : Fin N) :
    Measurable (fun Z : Config N =>
      ENNReal.ofReal (tA3 α row N flow.Φ s k v b i Z)) := by
  have hlB : IsS2Radius row N (signB row N) := Or.inl rfl
  have hlB' : IsS2Radius row N (signBPrime row N) := Or.inr rfl
  have h1 : 0 < signB row N := signB_pos' row hN
  have h1' : 0 < signBPrime row N := signBPrime_pos' row hN
  have hEq : (fun Z : Config N =>
      ENNReal.ofReal (tA3 α row N flow.Φ s k v b i Z)) =
      fun Z => ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v)) *
        ENNReal.ofReal (Jker row N (signB row N) flow.Φ s (Z v) (Z b)) *
        KforceE α (Z v) (Z i) := by
    funext Z
    have hJ1nn := Jker_nonneg hrow hN hlB' flow.Φ s (Z k) (Z v)
    have hJ0nn := Jker_nonneg hrow hN hlB flow.Φ s (Z v) (Z b)
    have hKnn := Kforce_nonneg α (Z v) (Z i)
    unfold tA3
    rw [ofReal_mul3_eq hJ1nn hJ0nn hKnn]
    rfl
  rw [hEq]
  exact ((measurable_config_JkerE flow s hrow hN h1' k v).mul
    (measurable_config_JkerE flow s hrow hN h1 v b)).mul
    (measurable_config_KforceE α v i)

lemma measurable_config_tA4E {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} (s : ℝ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (k v b i : Fin N) :
    Measurable (fun Z : Config N =>
      ENNReal.ofReal (tA4 α row N flow.Φ s k v b i Z)) := by
  have hlB : IsS2Radius row N (signB row N) := Or.inl rfl
  have hlB' : IsS2Radius row N (signBPrime row N) := Or.inr rfl
  have h1 : 0 < signB row N := signB_pos' row hN
  have h1' : 0 < signBPrime row N := signBPrime_pos' row hN
  have hEq : (fun Z : Config N =>
      ENNReal.ofReal (tA4 α row N flow.Φ s k v b i Z)) =
      fun Z => ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v)) *
        ENNReal.ofReal (Jker row N (signB row N) flow.Φ s (Z v) (Z b)) *
        KforceE α (Z b) (Z i) := by
    funext Z
    have hJ1nn := Jker_nonneg hrow hN hlB' flow.Φ s (Z k) (Z v)
    have hJ0nn := Jker_nonneg hrow hN hlB flow.Φ s (Z v) (Z b)
    have hKnn := Kforce_nonneg α (Z b) (Z i)
    unfold tA4
    rw [ofReal_mul3_eq hJ1nn hJ0nn hKnn]
    rfl
  rw [hEq]
  exact ((measurable_config_JkerE flow s hrow hN h1' k v).mul
    (measurable_config_JkerE flow s hrow hN h1 v b)).mul
    (measurable_config_KforceE α b i)

lemma ofReal_row_bound_eq {A0 Aws Aq : ℝ} (hA0 : 0 ≤ A0) (hAws : 0 ≤ Aws) (hAq : 0 ≤ Aq)
    (P Q : Prop) [Decidable P] [Decidable Q] :
    ENNReal.ofReal (A0 * A0 * Aq + (if P then Aws * A0 else 0) +
        (if Q then Aws * A0 else 0)) =
      ENNReal.ofReal (A0 * A0 * Aq) + (if P then ENNReal.ofReal (Aws * A0) else 0) +
        (if Q then ENNReal.ofReal (Aws * A0) else 0) := by
  have hAprod : 0 ≤ A0 * A0 * Aq := by positivity
  have hB : 0 ≤ Aws * A0 := mul_nonneg hAws hA0
  have hP : 0 ≤ (if P then Aws * A0 else 0) := by split_ifs <;> positivity
  have hQ : 0 ≤ (if Q then Aws * A0 else 0) := by split_ifs <;> positivity
  have hPeq : ENNReal.ofReal (if P then Aws * A0 else 0) =
      if P then ENNReal.ofReal (Aws * A0) else 0 := by
    by_cases h : P <;> simp [h]
  have hQeq : ENNReal.ofReal (if Q then Aws * A0 else 0) =
      if Q then ENNReal.ofReal (Aws * A0) else 0 := by
    by_cases h : Q <;> simp [h]
  rw [ENNReal.ofReal_add (add_nonneg hAprod hP) hQ,
    ENNReal.ofReal_add hAprod hP, hPeq, hQeq]

end RieszChaos.ProofsB.S10.R1
