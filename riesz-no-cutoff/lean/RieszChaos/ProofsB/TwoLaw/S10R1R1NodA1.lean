module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.R1.R1NodA1
public import RieszChaos.ProofsB.TwoLaw.S10R1R1Wrappers

/-! Version for two laws of
`RieszChaos.ProofsB.S10.R1.R1NodA1`:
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

lemma tA1_lintegral_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (k v b p : Fin N) (hkb : k ≠ b) (hpv : p ≠ v)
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
    ∫⁻ Z : Config N, ENNReal.ofReal (tA1 α χ row N flow.Φ s k v b p Z)
        ∂(productLaw (lawN N) s N) ≤
      ENNReal.ofReal (A0 * A0 * Aq) +
        (if k = p then ENNReal.ofReal (Aws * A0) else 0) +
        (if b = p then ENNReal.ofReal (Aws * A0) else 0) := by
  classical
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob1 : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    hbase.lawN_prob N _ hsprof
  have hprob1' : IsProbabilityMeasure (oneParticleMeasure ((lawN N) s)) := hprob1
  have hprobP : IsProbabilityMeasure (productLaw (lawN N) s N) := by
    unfold productLaw productMeasure
    infer_instance
  let μ1 := vlasovMeasure (lawN N) s
  let μ := productLaw (lawN N) s N
  have hlB : IsS2Radius row N (signB row N) := Or.inl rfl
  have hlB' : IsS2Radius row N (signBPrime row N) := Or.inr rfl
  have htermNonneg : ∀ Z, 0 ≤ tA1 α χ row N flow.Φ s k v b p Z := by
    intro Z
    unfold tA1
    exact mul_nonneg (mul_nonneg
      (Jker_nonneg hrow hN hlB' flow.Φ s _ _)
      (Jker_nonneg hrow hN hlB flow.Φ s _ _))
      (Qdiff_nonneg α χ row N (signB row N) _ _)
  have hRHSnonneg : 0 ≤ ENNReal.ofReal (A0 * A0 * Aq) +
        (if k = p then ENNReal.ofReal (Aws * A0) else 0) +
        (if b = p then ENNReal.ofReal (Aws * A0) else 0) := by
    refine add_nonneg (add_nonneg (zero_le) ?_) ?_
    · split_ifs <;> exact zero_le
    · split_ifs <;> exact zero_le
  by_cases hbad : k = v ∨ v = b
  · have hzero : ∀ Z, tA1 α χ row N flow.Φ s k v b p Z = 0 := by
      intro Z
      unfold tA1
      rcases hbad with rfl | hvb
      · rw [Jker_self_eq_zero]; ring
      · have : Z v = Z b := by rw [hvb]
        rw [this, Jker_self_eq_zero]; ring
    have hInt0 : (∫⁻ Z : Config N,
        ENNReal.ofReal (tA1 α χ row N flow.Φ s k v b p Z) ∂μ) = 0 := by
      simp [hzero]
    rw [hInt0]
    exact hRHSnonneg
  push_neg at hbad
  obtain ⟨hkv, hvb⟩ := hbad
  have hwint : (∫⁻ c : Phase, (1 : ℝ≥0∞) ∂μ1) ≤ (1 : ℝ≥0∞) := by
    change (∫⁻ c : Phase, (1 : ℝ≥0∞) ∂(vlasovMeasure (lawN N) s)) ≤ 1
    simp
  
  have hHmeas0 : Measurable (Function.uncurry (fun z c : Phase =>
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z))) := by
    have h0 := (Jker_measurable flow s hrow hN (signB_pos' row hN)).ennreal_ofReal
    have hswap : Measurable (fun q : Phase × Phase => (q.2, q.1)) :=
      measurable_snd.prodMk measurable_fst
    have h := h0.comp hswap
    change Measurable (fun q : Phase × Phase =>
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s q.2 q.1))
    exact h
  have hF1meas : Measurable (Function.uncurry (fun z c : Phase =>
      ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c))) := by
    have h0 := (Jker_measurable flow s hrow hN (signBPrime_pos' row hN)).ennreal_ofReal
    change Measurable (fun q : Phase × Phase =>
      ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s q.1 q.2))
    exact h0
  have hKmeas : Measurable (Function.uncurry (fun z c : Phase =>
      QdiffE α χ row N (signB row N) c z)) := by
    change Measurable (fun q : Phase × Phase =>
      QdiffE α χ row N (signB row N) q.2 q.1)
    exact QdiffE_measurable_swap α hχ row N (signB row N)
  have hWmeas : Measurable (fun _ : Phase => (1 : ℝ≥0∞)) := measurable_const
  
  by_cases hkp : k = p
  · let F : Phase → Phase → ℝ≥0∞ := fun z c =>
      ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
        (Cqk * Kforce α c z))
    let H : Phase → Phase → ℝ≥0∞ := fun z c =>
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z)
    have hFmeas : Measurable (Function.uncurry F) :=
      measurable_weighted_fst flow s hrow hN hlB' hCqk
    have hHmeas : Measurable (Function.uncurry H) := hHmeas0
    have hFA : ∀ c : Phase, ∫⁻ z : Phase, F z c ∂μ1 ≤ ENNReal.ofReal Aws :=
      fun c => hw1 c
    have hHB : ∀ c : Phase, ∫⁻ z : Phase, H z c ∂μ1 ≤ ENNReal.ofReal A0 :=
      fun c => hsnd0 c
    have hwrap := productLaw_star2_le_gen (lawN := lawN) (s := s) (N := N)
      (a0 := v) (a1 := k) (a2 := b)
      (Ne.symm hkv) hvb hkb
      (fun _ => (1 : ℝ≥0∞)) F H hWmeas hFmeas hHmeas
      (A := ENNReal.ofReal Aws) (B := ENNReal.ofReal A0) (C := 1)
      hwint hFA hHB
    have hpoint : ∀ Z : Config N,
        ENNReal.ofReal (tA1 α χ row N flow.Φ s k v b p Z) ≤
          (fun _ : Phase => (1 : ℝ≥0∞)) (Z v) * F (Z k) (Z v) * H (Z b) (Z v) := by
      intro Z
      have hQ := hQKp (Z v) (Z k)
      have hJ1nn : 0 ≤ Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) :=
        Jker_nonneg hrow hN hlB' flow.Φ s _ _
      have hJ0nn : 0 ≤ Jker row N (signB row N) flow.Φ s (Z v) (Z b) :=
        Jker_nonneg hrow hN hlB flow.Φ s _ _
      have hQnn : 0 ≤ Qdiff α χ row N (signB row N) (Z v) (Z k) :=
        Qdiff_nonneg α χ row N (signB row N) _ _
      have hCKnn : 0 ≤ Cqk * Kforce α (Z v) (Z k) := le_trans hQnn hQ
      have hle : tA1 α χ row N flow.Φ s k v b p Z ≤
          (Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
            (Cqk * Kforce α (Z v) (Z k))) *
            Jker row N (signB row N) flow.Φ s (Z v) (Z b) := by
        unfold tA1
        rw [← hkp]
        calc Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
              Jker row N (signB row N) flow.Φ s (Z v) (Z b) *
                Qdiff α χ row N (signB row N) (Z v) (Z k)
            = (Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
                Jker row N (signB row N) flow.Φ s (Z v) (Z b)) *
                  Qdiff α χ row N (signB row N) (Z v) (Z k) := by ring
          _ ≤ (Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
                Jker row N (signB row N) flow.Φ s (Z v) (Z b)) *
                  (Cqk * Kforce α (Z v) (Z k)) :=
              mul_le_mul_of_nonneg_left hQ (mul_nonneg hJ1nn hJ0nn)
          _ = (Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
                (Cqk * Kforce α (Z v) (Z k))) *
                  Jker row N (signB row N) flow.Φ s (Z v) (Z b) := by ring
      calc ENNReal.ofReal (tA1 α χ row N flow.Φ s k v b p Z)
          ≤ ENNReal.ofReal ((Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
              (Cqk * Kforce α (Z v) (Z k))) *
              Jker row N (signB row N) flow.Φ s (Z v) (Z b)) :=
            ENNReal.ofReal_le_ofReal hle
        _ = 1 * F (Z k) (Z v) * H (Z b) (Z v) := by
            simp only [F, H]
            rw [ofReal_mul2_eq (mul_nonneg hJ1nn hCKnn)]
            simp [mul_assoc]
    have hmono : (∫⁻ Z : Config N,
        ENNReal.ofReal (tA1 α χ row N flow.Φ s k v b p Z) ∂μ) ≤
        (∫⁻ Z : Config N,
        (fun _ : Phase => (1 : ℝ≥0∞)) (Z v) * F (Z k) (Z v) * H (Z b) (Z v) ∂μ) :=
      lintegral_mono hpoint
    have hRHSrewrite : (ENNReal.ofReal (A0 * A0 * Aq) +
          (if k = p then ENNReal.ofReal (Aws * A0) else 0) +
          (if b = p then ENNReal.ofReal (Aws * A0) else 0)) =
        ENNReal.ofReal (A0 * A0 * Aq) + ENNReal.ofReal (Aws * A0) + 0 := by
      rw [if_pos hkp, if_neg]
      intro hbp
      exact hkb (hkp.trans hbp.symm)
    rw [hRHSrewrite]
    refine hmono.trans ?_
    refine hwrap.trans ?_
    have h1 : (1 : ℝ≥0∞) * ENNReal.ofReal Aws * ENNReal.ofReal A0 =
        ENNReal.ofReal (Aws * A0) := by
      rw [one_mul, ← ENNReal.ofReal_mul hAws]
    rw [h1]
    simp only [add_zero]
    exact le_add_of_nonneg_left zero_le
  
  by_cases hbp : b = p
  · let F : Phase → Phase → ℝ≥0∞ := fun z c =>
      ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c)
    let H : Phase → Phase → ℝ≥0∞ := fun z c =>
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z *
        (Cqk * Kforce α c z))
    have hFmeas : Measurable (Function.uncurry F) := hF1meas
    have hHmeas : Measurable (Function.uncurry H) :=
      measurable_weighted_snd flow s hrow hN hlB hCqk
    have hFA : ∀ c : Phase, ∫⁻ z : Phase, F z c ∂μ1 ≤ ENNReal.ofReal A0 :=
      fun c => hfst1 c
    have hHB : ∀ c : Phase, ∫⁻ z : Phase, H z c ∂μ1 ≤ ENNReal.ofReal Aws :=
      fun c => hw0 c
    have hwrap := productLaw_star2_le_gen (lawN := lawN) (s := s) (N := N)
      (a0 := v) (a1 := k) (a2 := b)
      (Ne.symm hkv) hvb hkb
      (fun _ => (1 : ℝ≥0∞)) F H hWmeas hFmeas hHmeas
      (A := ENNReal.ofReal A0) (B := ENNReal.ofReal Aws) (C := 1)
      hwint hFA hHB
    have hpoint : ∀ Z : Config N,
        ENNReal.ofReal (tA1 α χ row N flow.Φ s k v b p Z) ≤
          (fun _ : Phase => (1 : ℝ≥0∞)) (Z v) * F (Z k) (Z v) * H (Z b) (Z v) := by
      intro Z
      have hQ := hQKp (Z v) (Z b)
      have hJ1nn : 0 ≤ Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) :=
        Jker_nonneg hrow hN hlB' flow.Φ s _ _
      have hJ0nn : 0 ≤ Jker row N (signB row N) flow.Φ s (Z v) (Z b) :=
        Jker_nonneg hrow hN hlB flow.Φ s _ _
      have hQnn : 0 ≤ Qdiff α χ row N (signB row N) (Z v) (Z b) :=
        Qdiff_nonneg α χ row N (signB row N) _ _
      have hCKnn : 0 ≤ Cqk * Kforce α (Z v) (Z b) := le_trans hQnn hQ
      have hle : tA1 α χ row N flow.Φ s k v b p Z ≤
          Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
            (Jker row N (signB row N) flow.Φ s (Z v) (Z b) *
              (Cqk * Kforce α (Z v) (Z b))) := by
        unfold tA1
        rw [← hbp]
        calc Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
              Jker row N (signB row N) flow.Φ s (Z v) (Z b) *
                Qdiff α χ row N (signB row N) (Z v) (Z b)
            = Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
                (Jker row N (signB row N) flow.Φ s (Z v) (Z b) *
                  Qdiff α χ row N (signB row N) (Z v) (Z b)) := by ring
          _ ≤ Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
                (Jker row N (signB row N) flow.Φ s (Z v) (Z b) *
                  (Cqk * Kforce α (Z v) (Z b))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ hJ0nn) hJ1nn
      calc ENNReal.ofReal (tA1 α χ row N flow.Φ s k v b p Z)
          ≤ ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
              (Jker row N (signB row N) flow.Φ s (Z v) (Z b) *
                (Cqk * Kforce α (Z v) (Z b)))) :=
            ENNReal.ofReal_le_ofReal hle
        _ = 1 * F (Z k) (Z v) * H (Z b) (Z v) := by
            simp only [F, H]
            rw [ofReal_mul2_eq hJ1nn]
            simp
    have hmono : (∫⁻ Z : Config N,
        ENNReal.ofReal (tA1 α χ row N flow.Φ s k v b p Z) ∂μ) ≤
        (∫⁻ Z : Config N,
        (fun _ : Phase => (1 : ℝ≥0∞)) (Z v) * F (Z k) (Z v) * H (Z b) (Z v) ∂μ) :=
      lintegral_mono hpoint
    have hRHSrewrite : (ENNReal.ofReal (A0 * A0 * Aq) +
          (if k = p then ENNReal.ofReal (Aws * A0) else 0) +
          (if b = p then ENNReal.ofReal (Aws * A0) else 0)) =
        ENNReal.ofReal (A0 * A0 * Aq) + 0 + ENNReal.ofReal (Aws * A0) := by
      rw [if_neg, if_pos hbp]
      intro hkp'
      exact hkb (hkp'.trans hbp.symm)
    rw [hRHSrewrite]
    refine hmono.trans ?_
    refine hwrap.trans ?_
    have h1 : (1 : ℝ≥0∞) * ENNReal.ofReal A0 * ENNReal.ofReal Aws =
        ENNReal.ofReal (Aws * A0) := by
      rw [one_mul, ← ENNReal.ofReal_mul hA0]
      simp [mul_comm]
    rw [h1]
    simp only [add_zero]
    exact le_add_of_nonneg_left zero_le
  
  have hkp' : k ≠ p := hkp
  have hbp' : b ≠ p := hbp
  let F : Phase → Phase → ℝ≥0∞ := fun z c =>
    ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c)
  let H : Phase → Phase → ℝ≥0∞ := fun z c =>
    ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z)
  let KK : Phase → Phase → ℝ≥0∞ := fun z c =>
    QdiffE α χ row N (signB row N) c z
  have hFmeas : Measurable (Function.uncurry F) := hF1meas
  have hHmeas : Measurable (Function.uncurry H) := hHmeas0
  have hKKmeas : Measurable (Function.uncurry KK) := hKmeas
  have hFA : ∀ c : Phase, ∫⁻ z : Phase, F z c ∂μ1 ≤ ENNReal.ofReal A0 :=
    fun c => hfst1 c
  have hHB : ∀ c : Phase, ∫⁻ z : Phase, H z c ∂μ1 ≤ ENNReal.ofReal A0 :=
    fun c => hsnd0 c
  have hKD : ∀ c : Phase, ∫⁻ z : Phase, KK z c ∂μ1 ≤ ENNReal.ofReal Aq :=
    fun c => hq c
  have hwrap := productLaw_star3_le_gen (lawN := lawN) (s := s) (N := N)
    (a0 := v) (a1 := k) (a2 := b) (a3 := p)
    (Ne.symm hkv) hvb (Ne.symm hpv) hkb hkp' hbp'
    (fun _ => (1 : ℝ≥0∞)) F H KK hWmeas hFmeas hHmeas hKKmeas
    (A := ENNReal.ofReal A0) (B := ENNReal.ofReal A0) (D := ENNReal.ofReal Aq) (C := 1)
    hwint hFA hHB hKD
  have hpoint : ∀ Z : Config N,
      ENNReal.ofReal (tA1 α χ row N flow.Φ s k v b p Z) =
        (fun _ : Phase => (1 : ℝ≥0∞)) (Z v) * F (Z k) (Z v) * H (Z b) (Z v) *
          KK (Z p) (Z v) := by
    intro Z
    have hJ1nn : 0 ≤ Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) :=
      Jker_nonneg hrow hN hlB' flow.Φ s _ _
    have hJ0nn : 0 ≤ Jker row N (signB row N) flow.Φ s (Z v) (Z b) :=
      Jker_nonneg hrow hN hlB flow.Φ s _ _
    have hQnn : 0 ≤ Qdiff α χ row N (signB row N) (Z v) (Z p) :=
      Qdiff_nonneg α χ row N (signB row N) _ _
    unfold tA1
    rw [ofReal_mul3_eq hJ1nn hJ0nn hQnn]
    simp [F, H, KK, QdiffE]
  have hmono : (∫⁻ Z : Config N,
      ENNReal.ofReal (tA1 α χ row N flow.Φ s k v b p Z) ∂μ) ≤
      (∫⁻ Z : Config N,
      (fun _ : Phase => (1 : ℝ≥0∞)) (Z v) * F (Z k) (Z v) * H (Z b) (Z v) *
        KK (Z p) (Z v) ∂μ) :=
    le_of_eq (lintegral_congr hpoint)
  have hRHSrewrite : (ENNReal.ofReal (A0 * A0 * Aq) +
        (if k = p then ENNReal.ofReal (Aws * A0) else 0) +
        (if b = p then ENNReal.ofReal (Aws * A0) else 0)) =
      ENNReal.ofReal (A0 * A0 * Aq) := by
    rw [if_neg hkp', if_neg hbp']
    simp
  rw [hRHSrewrite]
  refine hmono.trans ?_
  refine hwrap.trans ?_
  have h1 : (1 : ℝ≥0∞) * ENNReal.ofReal A0 * ENNReal.ofReal A0 *
      ENNReal.ofReal Aq = ENNReal.ofReal (A0 * A0 * Aq) := by
    rw [one_mul, ← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul (mul_nonneg hA0 hA0)]
  rw [h1]

end RieszChaos.ProofsB.S10.R1
