module

public import RieszChaos.ProofsB.S10.R1.R1NodA2

@[expose] public section
/-!
# Pointwise bounds for the bare-force summands `tA3` and `tA4`

The non-diagonal part of the `r = 1` row splits into `nA1, nA2` (source
`Q`-difference) and `nA3, nA4` (bare force to the pair label `i`).  This
module bounds one summand of each bare-force contribution.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

noncomputable def tA3 (α : ℝ) (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (k v b i : Fin N) (Z : Config N) : ℝ :=
  Jker row N (signBPrime row N) Φ s (Z k) (Z v) *
    Jker row N (signB row N) Φ s (Z v) (Z b) *
    Kforce α (Z v) (Z i)

noncomputable def tA4 (α : ℝ) (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (k v b i : Fin N) (Z : Config N) : ℝ :=
  Jker row N (signBPrime row N) Φ s (Z k) (Z v) *
    Jker row N (signB row N) Φ s (Z v) (Z b) *
    Kforce α (Z b) (Z i)

/-- Pointwise-in-`N` bound for one summand of `nA3`. -/
lemma tA3_lintegral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    {s0 : ℝ} (hs : s0 ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (k v b i : Fin N) (hkb : k ≠ b) (hki : k ≠ i) (hvi : v ≠ i) (hbi : b ≠ i)
    {A0 Kr : ℝ} (hA0 : 0 ≤ A0) (hKr : 0 ≤ Kr)
    (hfst1 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s0 z c)
          ∂(vlasovMeasure f s0) ≤ ENNReal.ofReal A0)
    (hsnd0 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s0 c z)
          ∂(vlasovMeasure f s0) ≤ ENNReal.ofReal A0)
    (hK : ∀ c : Phase,
      ∫⁻ z : Phase, KforceE α c z ∂(vlasovMeasure f s0) ≤ ENNReal.ofReal Kr) :
    ∫⁻ Z : Config N, ENNReal.ofReal (tA3 α row N flow.Φ s0 k v b i Z)
        ∂(productLaw f s0 N) ≤ ENNReal.ofReal (A0 * A0 * Kr) := by
  classical
  have hsprof : s0 ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob1 : IsProbabilityMeasure (vlasovMeasure f s0) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  have hprob1' : IsProbabilityMeasure (oneParticleMeasure (f s0)) := hprob1
  have hprobP : IsProbabilityMeasure (productLaw f s0 N) := by
    unfold productLaw productMeasure
    infer_instance
  let μ1 := vlasovMeasure f s0
  let μ := productLaw f s0 N
  have hlB : IsS2Radius row N (signB row N) := Or.inl rfl
  have hlB' : IsS2Radius row N (signBPrime row N) := Or.inr rfl
  have hRHSnonneg : 0 ≤ ENNReal.ofReal (A0 * A0 * Kr) := zero_le
  have hwint : (∫⁻ c : Phase, (1 : ℝ≥0∞) ∂μ1) ≤ (1 : ℝ≥0∞) := by
    change (∫⁻ c : Phase, (1 : ℝ≥0∞) ∂(vlasovMeasure f s0)) ≤ 1
    simp
  have hJ1pair : Measurable (fun q : Phase × Phase =>
      ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s0 q.1 q.2)) :=
    (Jker_measurable flow s0 hrow hN (signBPrime_pos' row hN)).ennreal_ofReal
  have hJ0pair : Measurable (fun q : Phase × Phase =>
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s0 q.1 q.2)) :=
    (Jker_measurable flow s0 hrow hN (signB_pos' row hN)).ennreal_ofReal
  have hHmeas0 : Measurable (Function.uncurry (fun z c : Phase =>
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s0 c z))) := by
    have hswap : Measurable (fun q : Phase × Phase => (q.2, q.1)) :=
      measurable_snd.prodMk measurable_fst
    have h := hJ0pair.comp hswap
    change Measurable (fun q : Phase × Phase =>
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s0 q.2 q.1))
    simpa [Function.comp_def] using h
  have hKmeas : Measurable (Function.uncurry (fun z c : Phase =>
      KforceE α c z)) := by
    have h := KforceE_measurable_swap α
    change Measurable (fun q : Phase × Phase => KforceE α q.2 q.1)
    exact h
  by_cases hbad : k = v ∨ v = b
  · have hzero : ∀ Z, tA3 α row N flow.Φ s0 k v b i Z = 0 := by
      intro Z
      unfold tA3
      rcases hbad with rfl | hvb
      · rw [Jker_self_eq_zero]; ring
      · have hZ : Z v = Z b := by rw [hvb]
        rw [hZ, Jker_self_eq_zero]; ring
    have hInt0 : (∫⁻ Z : Config N,
        ENNReal.ofReal (tA3 α row N flow.Φ s0 k v b i Z) ∂μ) = 0 := by
      simp [hzero]
    rw [hInt0]
    exact hRHSnonneg
  push_neg at hbad
  obtain ⟨hkv, hvb⟩ := hbad
  let F : Phase → Phase → ℝ≥0∞ := fun z c =>
    ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s0 z c)
  let H : Phase → Phase → ℝ≥0∞ := fun z c =>
    ENNReal.ofReal (Jker row N (signB row N) flow.Φ s0 c z)
  let KK : Phase → Phase → ℝ≥0∞ := fun z c => KforceE α c z
  have hFmeas : Measurable (Function.uncurry F) := hJ1pair
  have hHmeas : Measurable (Function.uncurry H) := hHmeas0
  have hKKmeas : Measurable (Function.uncurry KK) := hKmeas
  have hFA : ∀ c : Phase, ∫⁻ z : Phase, F z c ∂μ1 ≤ ENNReal.ofReal A0 :=
    fun c => hfst1 c
  have hHB : ∀ c : Phase, ∫⁻ z : Phase, H z c ∂μ1 ≤ ENNReal.ofReal A0 :=
    fun c => hsnd0 c
  have hKD : ∀ c : Phase, ∫⁻ z : Phase, KK z c ∂μ1 ≤ ENNReal.ofReal Kr :=
    fun c => hK c
  have hwrap := productLaw_star3_le (f := f) (s := s0) (N := N)
    (a0 := v) (a1 := k) (a2 := b) (a3 := i)
    (Ne.symm hkv) hvb hvi hkb hki hbi
    (fun _ => (1 : ℝ≥0∞)) F H KK (measurable_const) hFmeas hHmeas hKKmeas
    (A := ENNReal.ofReal A0) (B := ENNReal.ofReal A0)
    (D := ENNReal.ofReal Kr) (C := 1)
    hwint hFA hHB hKD
  have hpoint : ∀ Z : Config N,
      ENNReal.ofReal (tA3 α row N flow.Φ s0 k v b i Z) =
        (fun _ : Phase => (1 : ℝ≥0∞)) (Z v) * F (Z k) (Z v) *
          H (Z b) (Z v) * KK (Z i) (Z v) := by
    intro Z
    have hJ1nn : 0 ≤ Jker row N (signBPrime row N) flow.Φ s0 (Z k) (Z v) :=
      Jker_nonneg hrow hN hlB' flow.Φ s0 _ _
    have hJ0nn : 0 ≤ Jker row N (signB row N) flow.Φ s0 (Z v) (Z b) :=
      Jker_nonneg hrow hN hlB flow.Φ s0 _ _
    have hKnn : 0 ≤ Kforce α (Z v) (Z i) := Kforce_nonneg α _ _
    unfold tA3
    rw [ofReal_mul3_eq hJ1nn hJ0nn hKnn]
    simp [F, H, KK, KforceE]
  have hmono : (∫⁻ Z : Config N,
      ENNReal.ofReal (tA3 α row N flow.Φ s0 k v b i Z) ∂μ) ≤
      (∫⁻ Z : Config N,
      (fun _ : Phase => (1 : ℝ≥0∞)) (Z v) * F (Z k) (Z v) *
        H (Z b) (Z v) * KK (Z i) (Z v) ∂μ) :=
    le_of_eq (lintegral_congr hpoint)
  refine hmono.trans (hwrap.trans ?_)
  have h1 : (1 : ℝ≥0∞) * ENNReal.ofReal A0 * ENNReal.ofReal A0 *
      ENNReal.ofReal Kr = ENNReal.ofReal (A0 * A0 * Kr) := by
    rw [one_mul, ← ENNReal.ofReal_mul hA0,
      ← ENNReal.ofReal_mul (mul_nonneg hA0 hA0)]
  rw [h1]

/-- Pointwise-in-`N` bound for one summand of `nA4`. -/
lemma tA4_lintegral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    {s0 : ℝ} (hs : s0 ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (k v b i : Fin N) (hkb : k ≠ b) (hki : k ≠ i) (hvi : v ≠ i) (hbi : b ≠ i)
    {A0 Kr : ℝ} (hA0 : 0 ≤ A0) (hKr : 0 ≤ Kr)
    (hsnd1 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s0 c z)
          ∂(vlasovMeasure f s0) ≤ ENNReal.ofReal A0)
    (hsnd0 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s0 c z)
          ∂(vlasovMeasure f s0) ≤ ENNReal.ofReal A0)
    (hK : ∀ c : Phase,
      ∫⁻ z : Phase, KforceE α c z ∂(vlasovMeasure f s0) ≤ ENNReal.ofReal Kr) :
    ∫⁻ Z : Config N, ENNReal.ofReal (tA4 α row N flow.Φ s0 k v b i Z)
        ∂(productLaw f s0 N) ≤ ENNReal.ofReal (A0 * A0 * Kr) := by
  classical
  have hsprof : s0 ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob1 : IsProbabilityMeasure (vlasovMeasure f s0) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  have hprob1' : IsProbabilityMeasure (oneParticleMeasure (f s0)) := hprob1
  have hprobP : IsProbabilityMeasure (productLaw f s0 N) := by
    unfold productLaw productMeasure
    infer_instance
  let μ1 := vlasovMeasure f s0
  let μ := productLaw f s0 N
  have hlB : IsS2Radius row N (signB row N) := Or.inl rfl
  have hlB' : IsS2Radius row N (signBPrime row N) := Or.inr rfl
  have hRHSnonneg : 0 ≤ ENNReal.ofReal (A0 * A0 * Kr) := zero_le
  have hJ1pair : Measurable (fun q : Phase × Phase =>
      ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s0 q.1 q.2)) :=
    (Jker_measurable flow s0 hrow hN (signBPrime_pos' row hN)).ennreal_ofReal
  have hJ0pair : Measurable (fun q : Phase × Phase =>
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s0 q.1 q.2)) :=
    (Jker_measurable flow s0 hrow hN (signB_pos' row hN)).ennreal_ofReal
  have hKmeas : Measurable (Function.uncurry (fun z c : Phase => KforceE α z c)) :=
    KforceE_measurable α
  by_cases hbad : k = v ∨ v = b
  · have hzero : ∀ Z, tA4 α row N flow.Φ s0 k v b i Z = 0 := by
      intro Z
      unfold tA4
      rcases hbad with rfl | hvb
      · rw [Jker_self_eq_zero]; ring
      · have hZ : Z v = Z b := by rw [hvb]
        rw [hZ, Jker_self_eq_zero]; ring
    have hInt0 : (∫⁻ Z : Config N,
        ENNReal.ofReal (tA4 α row N flow.Φ s0 k v b i Z) ∂μ) = 0 := by
      simp [hzero]
    rw [hInt0]
    exact hRHSnonneg
  push_neg at hbad
  obtain ⟨hkv, hvb⟩ := hbad
  let F : Phase → Phase → ℝ≥0∞ := fun x0 x1 =>
    ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s0 x0 x1)
  let H : Phase → Phase → ℝ≥0∞ := fun x1 x2 =>
    ENNReal.ofReal (Jker row N (signB row N) flow.Φ s0 x1 x2)
  let KK : Phase → Phase → ℝ≥0∞ := fun x2 x3 => KforceE α x2 x3
  have hFmeas : Measurable (Function.uncurry F) := hJ1pair
  have hHmeas : Measurable (Function.uncurry H) := hJ0pair
  have hKKmeas : Measurable (Function.uncurry KK) := hKmeas
  have hFA : ∀ x0 : Phase, ∫⁻ x1 : Phase, F x0 x1 ∂μ1 ≤ ENNReal.ofReal A0 :=
    fun x0 => hsnd1 x0
  have hHB : ∀ x1 : Phase, ∫⁻ x2 : Phase, H x1 x2 ∂μ1 ≤ ENNReal.ofReal A0 :=
    fun x1 => hsnd0 x1
  have hKC : ∀ x2 : Phase, ∫⁻ x3 : Phase, KK x2 x3 ∂μ1 ≤ ENNReal.ofReal Kr :=
    fun x2 => hK x2
  have hwrap := productLaw_chain_le (f := f) (s := s0) (N := N)
    (a0 := k) (a1 := v) (a2 := b) (a3 := i)
    hkv hkb hki hvb hvi hbi
    F H KK hFmeas hHmeas hKKmeas
    (A := ENNReal.ofReal A0) (B := ENNReal.ofReal A0) (C := ENNReal.ofReal Kr)
    hFA hHB hKC
  have hpoint : ∀ Z : Config N,
      ENNReal.ofReal (tA4 α row N flow.Φ s0 k v b i Z) =
        F (Z k) (Z v) * H (Z v) (Z b) * KK (Z b) (Z i) := by
    intro Z
    have hJ1nn : 0 ≤ Jker row N (signBPrime row N) flow.Φ s0 (Z k) (Z v) :=
      Jker_nonneg hrow hN hlB' flow.Φ s0 _ _
    have hJ0nn : 0 ≤ Jker row N (signB row N) flow.Φ s0 (Z v) (Z b) :=
      Jker_nonneg hrow hN hlB flow.Φ s0 _ _
    have hKnn : 0 ≤ Kforce α (Z b) (Z i) := Kforce_nonneg α _ _
    unfold tA4
    rw [ofReal_mul3_eq hJ1nn hJ0nn hKnn]
    simp [F, H, KK, KforceE]
  have hmono : (∫⁻ Z : Config N,
      ENNReal.ofReal (tA4 α row N flow.Φ s0 k v b i Z) ∂μ) ≤
      (∫⁻ Z : Config N,
      F (Z k) (Z v) * H (Z v) (Z b) * KK (Z b) (Z i) ∂μ) :=
    le_of_eq (lintegral_congr hpoint)
  refine hmono.trans (hwrap.trans ?_)
  have h1 : ENNReal.ofReal A0 * ENNReal.ofReal A0 * ENNReal.ofReal Kr =
      ENNReal.ofReal (A0 * A0 * Kr) := by
    rw [← ENNReal.ofReal_mul hA0,
      ← ENNReal.ofReal_mul (mul_nonneg hA0 hA0)]
  rw [h1]

end RieszChaos.ProofsB.S10.R1
