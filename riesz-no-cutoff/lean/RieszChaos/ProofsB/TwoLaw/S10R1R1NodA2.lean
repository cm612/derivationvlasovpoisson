module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.R1.R1NodA2
public import RieszChaos.ProofsB.TwoLaw.S10R1R1Wrappers

/-! Version for two laws of
`RieszChaos.ProofsB.S10.R1.R1NodA2`:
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

lemma tA2_lintegral_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (k v b p : Fin N) (hkb : k ≠ b) (hpb : p ≠ b)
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
    ∫⁻ Z : Config N, ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z)
        ∂(productLaw (lawN N) s N) ≤
      ENNReal.ofReal (A0 * A0 * Aq) +
        (if v = p then ENNReal.ofReal (Aws * A0) else 0) +
        (if k = p then ENNReal.ofReal (Aws * A0) else 0) := by
  classical
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob1 : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    hbase.lawN_prob N _ hsprof
  let μ1 := vlasovMeasure (lawN N) s
  let μ := productLaw (lawN N) s N
  have hlB : IsS2Radius row N (signB row N) := Or.inl rfl
  have hlB' : IsS2Radius row N (signBPrime row N) := Or.inr rfl
  have htermNonneg : ∀ Z, 0 ≤ tA2 α χ row N flow.Φ s k v b p Z := by
    intro Z
    unfold tA2
    exact mul_nonneg (mul_nonneg
      (Jker_nonneg hrow hN hlB' flow.Φ s _ _)
      (Jker_nonneg hrow hN hlB flow.Φ s _ _))
      (Qdiff_nonneg α χ row N (signB row N) _ _)
  have hRHSnonneg : 0 ≤ ENNReal.ofReal (A0 * A0 * Aq) +
        (if v = p then ENNReal.ofReal (Aws * A0) else 0) +
        (if k = p then ENNReal.ofReal (Aws * A0) else 0) := by
    refine add_nonneg (add_nonneg zero_le ?_) ?_
    · split_ifs <;> exact zero_le
    · split_ifs <;> exact zero_le
  have hwint : (∫⁻ c : Phase, (1 : ℝ≥0∞) ∂μ1) ≤ (1 : ℝ≥0∞) := by
    change (∫⁻ c : Phase, (1 : ℝ≥0∞) ∂(vlasovMeasure (lawN N) s)) ≤ 1
    simp
  
  have hJ1pair : Measurable (fun q : Phase × Phase =>
      ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s q.1 q.2)) :=
    (Jker_measurable flow s hrow hN (signBPrime_pos' row hN)).ennreal_ofReal
  have hJ0pair : Measurable (fun q : Phase × Phase =>
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s q.1 q.2)) :=
    (Jker_measurable flow s hrow hN (signB_pos' row hN)).ennreal_ofReal
  have hJ1meas : Measurable (Function.uncurry (fun z c : Phase =>
      ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c))) := by
    change Measurable (fun q : Phase × Phase =>
      ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s q.1 q.2))
    exact hJ1pair
  have hJ0meas : Measurable (Function.uncurry (fun z c : Phase =>
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c))) := by
    change Measurable (fun q : Phase × Phase =>
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s q.1 q.2))
    exact hJ0pair
  have hHmeas0 : Measurable (Function.uncurry (fun z c : Phase =>
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z))) := by
    have hswap : Measurable (fun q : Phase × Phase => (q.2, q.1)) :=
      measurable_snd.prodMk measurable_fst
    have h := hJ0pair.comp hswap
    change Measurable (fun q : Phase × Phase =>
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s q.2 q.1))
    simpa [Function.comp_def] using h
  have hQmeas : Measurable (Function.uncurry (fun z c : Phase =>
      QdiffE α χ row N (signB row N) z c)) := by
    change Measurable (Function.uncurry (QdiffE α χ row N (signB row N)))
    exact QdiffE_measurable α hχ row N (signB row N)
  have hWmeas : Measurable (fun _ : Phase => (1 : ℝ≥0∞)) := measurable_const
  
  by_cases hbad : k = v ∨ v = b
  · have hzero : ∀ Z, tA2 α χ row N flow.Φ s k v b p Z = 0 := by
      intro Z
      unfold tA2
      rcases hbad with rfl | hvb
      · rw [Jker_self_eq_zero]; ring
      · have hZ : Z v = Z b := by rw [hvb]
        rw [hZ, Jker_self_eq_zero]; ring
    have hInt0 : (∫⁻ Z : Config N,
        ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z) ∂μ) = 0 := by
      simp [hzero]
    rw [hInt0]
    exact hRHSnonneg
  push_neg at hbad
  obtain ⟨hkv, hvb⟩ := hbad
  
  by_cases hvp : v = p
  · let F : Phase → Phase → ℝ≥0∞ := fun z c =>
      ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c)
    let H : Phase → Phase → ℝ≥0∞ := fun z c =>
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c *
        (Cqk * Kforce α z c))
    have hFmeas : Measurable (Function.uncurry F) := hJ1meas
    have hHmeas : Measurable (Function.uncurry H) :=
      measurable_weighted_fst_same flow s hrow hN hlB hCqk
    have hFA : ∀ c : Phase, ∫⁻ z : Phase, F z c ∂μ1 ≤ ENNReal.ofReal A0 :=
      fun c => hfst1 c
    have hHB : ∀ c : Phase, ∫⁻ z : Phase, H z c ∂μ1 ≤ ENNReal.ofReal Aws :=
      fun c => hw0 c c
    have hwrap := productLaw_star2_le_gen (lawN := lawN) (s := s) (N := N)
      (a0 := v) (a1 := k) (a2 := b)
      (Ne.symm hkv) hvb hkb
      (fun _ => (1 : ℝ≥0∞)) F H hWmeas hFmeas hHmeas
      (A := ENNReal.ofReal A0) (B := ENNReal.ofReal Aws) (C := 1)
      hwint hFA hHB
    have hpoint : ∀ Z : Config N,
        ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z) ≤
          (fun _ : Phase => (1 : ℝ≥0∞)) (Z v) * F (Z k) (Z v) * H (Z b) (Z v) := by
      intro Z
      have hQ := hQKp (Z b) (Z v)
      have hJ1nn : 0 ≤ Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) :=
        Jker_nonneg hrow hN hlB' flow.Φ s _ _
      have hJ0nn : 0 ≤ Jker row N (signB row N) flow.Φ s (Z b) (Z v) :=
        Jker_nonneg hrow hN hlB flow.Φ s _ _
      have hQnn : 0 ≤ Qdiff α χ row N (signB row N) (Z b) (Z v) :=
        Qdiff_nonneg α χ row N (signB row N) _ _
      have hle : tA2 α χ row N flow.Φ s k v b p Z ≤
          Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
            (Jker row N (signB row N) flow.Φ s (Z b) (Z v) *
              (Cqk * Kforce α (Z b) (Z v))) := by
        unfold tA2
        rw [← hvp]
        have hJ0symm : Jker row N (signB row N) flow.Φ s (Z v) (Z b) =
            Jker row N (signB row N) flow.Φ s (Z b) (Z v) :=
          Jker_comm _ _ _ _ _ _ _
        calc Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
              Jker row N (signB row N) flow.Φ s (Z v) (Z b) *
                Qdiff α χ row N (signB row N) (Z b) (Z v)
            = Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
                (Jker row N (signB row N) flow.Φ s (Z b) (Z v) *
                  Qdiff α χ row N (signB row N) (Z b) (Z v)) := by
              rw [hJ0symm]; ring
          _ ≤ Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
                (Jker row N (signB row N) flow.Φ s (Z b) (Z v) *
                  (Cqk * Kforce α (Z b) (Z v))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hQ hJ0nn) hJ1nn
      calc ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z)
          ≤ ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
              (Jker row N (signB row N) flow.Φ s (Z b) (Z v) *
                (Cqk * Kforce α (Z b) (Z v)))) :=
            ENNReal.ofReal_le_ofReal hle
        _ = 1 * F (Z k) (Z v) * H (Z b) (Z v) := by
            simp only [F, H]
            rw [ofReal_mul2_eq hJ1nn]
            simp
    have hmono : (∫⁻ Z : Config N,
        ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z) ∂μ) ≤
        (∫⁻ Z : Config N,
        (fun _ : Phase => (1 : ℝ≥0∞)) (Z v) * F (Z k) (Z v) * H (Z b) (Z v) ∂μ) :=
      lintegral_mono hpoint
    have hRHSrewrite : (ENNReal.ofReal (A0 * A0 * Aq) +
          (if v = p then ENNReal.ofReal (Aws * A0) else 0) +
          (if k = p then ENNReal.ofReal (Aws * A0) else 0)) =
        ENNReal.ofReal (A0 * A0 * Aq) + ENNReal.ofReal (Aws * A0) + 0 := by
      rw [if_pos hvp, if_neg]
      intro hkp
      exact hkv (hkp.trans hvp.symm)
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
  
  by_cases hkp : k = p
  · let G : Phase → Phase → ℝ≥0∞ := fun x1 x0 =>
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s x0 x1)
    let F : Phase → Phase → Phase → ℝ≥0∞ := fun x2 x1 x0 =>
      ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s x2 x0 *
        (Cqk * Kforce α x2 x1))
    have hGmeas : Measurable (Function.uncurry G) := hHmeas0
    have hFmeas : Measurable (fun p : Phase × Phase × Phase =>
        F p.1 p.2.1 p.2.2) := by
      have h := measurable_weighted_phase3 flow s hrow hN hlB' hCqk
      let ψ : Phase × Phase × Phase → Phase × Phase × Phase :=
        fun p => (p.1, p.2.2, p.2.1)
      have hψ : Measurable ψ := by
        have h1 : Measurable (fun p : Phase × Phase × Phase => p.1) := measurable_fst
        have h2 : Measurable (fun p : Phase × Phase × Phase => p.2.2) :=
          measurable_snd.comp measurable_snd
        have h3 : Measurable (fun p : Phase × Phase × Phase => p.2.1) :=
          measurable_fst.comp measurable_snd
        exact h1.prodMk (h2.prodMk h3)
      have hcomp := h.comp hψ
      simpa [ψ, Function.comp_def, F] using hcomp
    have hGint : ∀ x0 : Phase, ∫⁻ x1 : Phase, G x1 x0 ∂μ1 ≤ ENNReal.ofReal A0 :=
      fun x0 => hsnd0 x0
    have hFint : ∀ x0 x1 : Phase,
        ∫⁻ x2 : Phase, F x2 x1 x0 ∂μ1 ≤ ENNReal.ofReal Aws :=
      fun x0 x1 => hw1 x0 x1
    have hwrap := productLaw_triangle_le_gen (lawN := lawN) (s := s) (N := N)
      (a0 := v) (a1 := b) (a2 := k)
      hvb (Ne.symm hkv) (Ne.symm hkb)
      G F hGmeas hFmeas
      (A := ENNReal.ofReal Aws) (B := ENNReal.ofReal A0)
      hGint hFint
    have hpoint : ∀ Z : Config N,
        ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z) ≤
          G (Z b) (Z v) * F (Z k) (Z b) (Z v) := by
      intro Z
      have hQ := hQKp (Z b) (Z k)
      have hJ1nn : 0 ≤ Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) :=
        Jker_nonneg hrow hN hlB' flow.Φ s _ _
      have hJ0nn : 0 ≤ Jker row N (signB row N) flow.Φ s (Z v) (Z b) :=
        Jker_nonneg hrow hN hlB flow.Φ s _ _
      have hQnn : 0 ≤ Qdiff α χ row N (signB row N) (Z b) (Z k) :=
        Qdiff_nonneg α χ row N (signB row N) _ _
      have hle : tA2 α χ row N flow.Φ s k v b p Z ≤
          Jker row N (signB row N) flow.Φ s (Z v) (Z b) *
            (Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
              (Cqk * Kforce α (Z k) (Z b))) := by
        unfold tA2
        rw [← hkp]
        have hKeq : Kforce α (Z b) (Z k) = Kforce α (Z k) (Z b) :=
          Kforce_comm α _ _
        calc Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
              Jker row N (signB row N) flow.Φ s (Z v) (Z b) *
                Qdiff α χ row N (signB row N) (Z b) (Z k)
            ≤ Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
                Jker row N (signB row N) flow.Φ s (Z v) (Z b) *
                  (Cqk * Kforce α (Z b) (Z k)) :=
              mul_le_mul_of_nonneg_left hQ (mul_nonneg hJ1nn hJ0nn)
          _ = Jker row N (signB row N) flow.Φ s (Z v) (Z b) *
                (Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
                  (Cqk * Kforce α (Z k) (Z b))) := by
              rw [hKeq]; ring
      calc ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z)
          ≤ ENNReal.ofReal (Jker row N (signB row N) flow.Φ s (Z v) (Z b) *
              (Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) *
                (Cqk * Kforce α (Z k) (Z b)))) :=
            ENNReal.ofReal_le_ofReal hle
        _ = G (Z b) (Z v) * F (Z k) (Z b) (Z v) := by
            simp only [G, F]
            rw [ofReal_mul2_eq hJ0nn]
    have hmono : (∫⁻ Z : Config N,
        ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z) ∂μ) ≤
        (∫⁻ Z : Config N, G (Z b) (Z v) * F (Z k) (Z b) (Z v) ∂μ) :=
      lintegral_mono hpoint
    have hRHSrewrite : (ENNReal.ofReal (A0 * A0 * Aq) +
          (if v = p then ENNReal.ofReal (Aws * A0) else 0) +
          (if k = p then ENNReal.ofReal (Aws * A0) else 0)) =
        ENNReal.ofReal (A0 * A0 * Aq) + 0 + ENNReal.ofReal (Aws * A0) := by
      rw [if_neg hvp, if_pos hkp]
    rw [hRHSrewrite]
    refine hmono.trans ?_
    refine hwrap.trans ?_
    have h1 : ENNReal.ofReal Aws * ENNReal.ofReal A0 = ENNReal.ofReal (Aws * A0) :=
      (ENNReal.ofReal_mul hAws).symm
    rw [h1]
    exact le_add_of_nonneg_left (add_nonneg zero_le zero_le)
  
  let F : Phase → Phase → ℝ≥0∞ := fun x0 x1 =>
    ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s x0 x1)
  let H : Phase → Phase → ℝ≥0∞ := fun x1 x2 =>
    ENNReal.ofReal (Jker row N (signB row N) flow.Φ s x1 x2)
  let KK : Phase → Phase → ℝ≥0∞ := fun x2 x3 =>
    QdiffE α χ row N (signB row N) x2 x3
  have hFmeas : Measurable (Function.uncurry F) := hJ1meas
  have hHmeas : Measurable (Function.uncurry H) := hJ0meas
  have hKKmeas : Measurable (Function.uncurry KK) := hQmeas
  have hFA : ∀ x0 : Phase, ∫⁻ x1 : Phase, F x0 x1 ∂μ1 ≤ ENNReal.ofReal A0 :=
    fun x0 => hsnd1 x0
  have hHB : ∀ x1 : Phase, ∫⁻ x2 : Phase, H x1 x2 ∂μ1 ≤ ENNReal.ofReal A0 :=
    fun x1 => hsnd0 x1
  have hKC : ∀ x2 : Phase, ∫⁻ x3 : Phase, KK x2 x3 ∂μ1 ≤ ENNReal.ofReal Aq :=
    fun x2 => hq x2
  have hwrap := productLaw_chain_le_gen (lawN := lawN) (s := s) (N := N)
    (a0 := k) (a1 := v) (a2 := b) (a3 := p)
    hkv hkb hkp hvb hvp (Ne.symm hpb)
    F H KK hFmeas hHmeas hKKmeas
    (A := ENNReal.ofReal A0) (B := ENNReal.ofReal A0) (C := ENNReal.ofReal Aq)
    hFA hHB hKC
  have hpoint : ∀ Z : Config N,
      ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z) =
        F (Z k) (Z v) * H (Z v) (Z b) * KK (Z b) (Z p) := by
    intro Z
    have hJ1nn : 0 ≤ Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) :=
      Jker_nonneg hrow hN hlB' flow.Φ s _ _
    have hJ0nn : 0 ≤ Jker row N (signB row N) flow.Φ s (Z v) (Z b) :=
      Jker_nonneg hrow hN hlB flow.Φ s _ _
    have hQnn : 0 ≤ Qdiff α χ row N (signB row N) (Z b) (Z p) :=
      Qdiff_nonneg α χ row N (signB row N) _ _
    unfold tA2
    rw [ofReal_mul3_eq hJ1nn hJ0nn hQnn]
    simp [F, H, KK, QdiffE]
  have hmono : (∫⁻ Z : Config N,
      ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z) ∂μ) ≤
      (∫⁻ Z : Config N,
      F (Z k) (Z v) * H (Z v) (Z b) * KK (Z b) (Z p) ∂μ) :=
    le_of_eq (lintegral_congr hpoint)
  have hRHSrewrite : (ENNReal.ofReal (A0 * A0 * Aq) +
        (if v = p then ENNReal.ofReal (Aws * A0) else 0) +
        (if k = p then ENNReal.ofReal (Aws * A0) else 0)) =
      ENNReal.ofReal (A0 * A0 * Aq) := by
    rw [if_neg hvp, if_neg hkp]
    simp
  rw [hRHSrewrite]
  refine hmono.trans ?_
  refine hwrap.trans ?_
  rw [← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul (mul_nonneg hA0 hA0)]

end RieszChaos.ProofsB.S10.R1
