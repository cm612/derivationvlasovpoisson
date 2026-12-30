module

public import RieszChaos.ProofsB.S10.R1.R1NodA1

@[expose] public section
/-!
# Pointwise bound for one summand of `nA2` (source `Qdiff` at the last index `b`)
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

noncomputable def tA2 (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (k v b p : Fin N) (Z : Config N) : ℝ :=
  Jker row N (signBPrime row N) Φ s (Z k) (Z v) *
    Jker row N (signB row N) Φ s (Z v) (Z b) *
    Qdiff α χ row N (signB row N) (Z b) (Z p)

/-- Measurability of the weighted kernel with the force in the same argument
order as the kernel. -/
lemma measurable_weighted_fst_same
    {α T : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f) (s : ℝ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hlval : IsS2Radius row N lval) {Cqk : ℝ} (hCqk : 0 ≤ Cqk) :
    Measurable (fun q : Phase × Phase =>
      ENNReal.ofReal (Jker row N lval flow.Φ s q.1 q.2 *
        (Cqk * Kforce α q.1 q.2))) := by
  have hlpos : 0 < lval := by
    rcases hlval with rfl | rfl
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hJ : Measurable (fun q : Phase × Phase =>
      ENNReal.ofReal (Jker row N lval flow.Φ s q.1 q.2)) :=
    (Jker_measurable flow s hrow hN hlpos).ennreal_ofReal
  have hK : Measurable (fun q : Phase × Phase =>
      ENNReal.ofReal Cqk * KforceE α q.1 q.2) :=
    measurable_const.mul (KforceE_measurable α)
  have hEq : (fun q : Phase × Phase =>
      ENNReal.ofReal (Jker row N lval flow.Φ s q.1 q.2 *
        (Cqk * Kforce α q.1 q.2))) =
      fun q => ENNReal.ofReal (Jker row N lval flow.Φ s q.1 q.2) *
        (ENNReal.ofReal Cqk * KforceE α q.1 q.2) := by
    funext q
    rw [ENNReal.ofReal_mul (Jker_nonneg hrow hN hlval flow.Φ s _ _)]
    rw [ENNReal.ofReal_mul hCqk]
    rfl
  rw [hEq]
  exact hJ.mul hK

/-- Joint measurability of the three-phase weighted kernel used in the
triangle bound. -/
lemma measurable_weighted_phase3
    {α T : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f) (s : ℝ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hlval : IsS2Radius row N lval) {Cqk : ℝ} (hCqk : 0 ≤ Cqk) :
    Measurable (fun p : Phase × Phase × Phase =>
      ENNReal.ofReal (Jker row N lval flow.Φ s p.1 p.2.1 *
        (Cqk * Kforce α p.1 p.2.2))) := by
  have hlpos : 0 < lval := by
    rcases hlval with rfl | rfl
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hJpair : Measurable (fun q : Phase × Phase =>
      ENNReal.ofReal (Jker row N lval flow.Φ s q.1 q.2)) :=
    (Jker_measurable flow s hrow hN hlpos).ennreal_ofReal
  let φ1 : Phase × Phase × Phase → Phase × Phase := fun p => (p.1, p.2.1)
  have hφ1 : Measurable φ1 := by
    have h1 : Measurable (fun p : Phase × Phase × Phase => p.1) := measurable_fst
    have h2 : Measurable (fun p : Phase × Phase × Phase => p.2.1) :=
      measurable_fst.comp measurable_snd
    exact h1.prodMk h2
  have hJ : Measurable (fun p : Phase × Phase × Phase =>
      ENNReal.ofReal (Jker row N lval flow.Φ s p.1 p.2.1)) := by
    have h := hJpair.comp hφ1
    simpa [φ1, Function.comp_def] using h
  have hKpair : Measurable (fun q : Phase × Phase =>
      ENNReal.ofReal Cqk * KforceE α q.1 q.2) :=
    measurable_const.mul (KforceE_measurable α)
  let φ2 : Phase × Phase × Phase → Phase × Phase := fun p => (p.1, p.2.2)
  have hφ2 : Measurable φ2 := by
    have h1 : Measurable (fun p : Phase × Phase × Phase => p.1) := measurable_fst
    have h2 : Measurable (fun p : Phase × Phase × Phase => p.2.2) :=
      measurable_snd.comp measurable_snd
    exact h1.prodMk h2
  have hK : Measurable (fun p : Phase × Phase × Phase =>
      ENNReal.ofReal Cqk * KforceE α p.1 p.2.2) := by
    have h := hKpair.comp hφ2
    simpa [φ2, Function.comp_def] using h
  have hEq : (fun p : Phase × Phase × Phase =>
      ENNReal.ofReal (Jker row N lval flow.Φ s p.1 p.2.1 *
        (Cqk * Kforce α p.1 p.2.2))) =
      fun p => ENNReal.ofReal (Jker row N lval flow.Φ s p.1 p.2.1) *
        (ENNReal.ofReal Cqk * KforceE α p.1 p.2.2) := by
    funext p
    rw [ENNReal.ofReal_mul (Jker_nonneg hrow hN hlval flow.Φ s _ _)]
    rw [ENNReal.ofReal_mul hCqk]
    rfl
  rw [hEq]
  exact hJ.mul hK

/-- Pointwise-in-`N` bound for one summand of `nA2`. -/
lemma tA2_lintegral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (k v b p : Fin N) (hkb : k ≠ b) (hpb : p ≠ b)
    {Cqk : ℝ} (hCqk : 0 ≤ Cqk)
    (hQKp : ∀ z z' : Phase,
      Qdiff α χ row N (signB row N) z z' ≤ Cqk * Kforce α z z')
    {A0 Aws Aq : ℝ} (hA0 : 0 ≤ A0) (hAws : 0 ≤ Aws) (hAq : 0 ≤ Aq)
    (hfst1 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0)
    (hsnd1 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s c z)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0)
    (hfst0 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0)
    (hsnd0 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0)
    (hw1 : ∀ c z0 : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
          (Cqk * Kforce α z z0)) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Aws)
    (hw0 : ∀ c z0 : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c *
          (Cqk * Kforce α z z0)) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Aws)
    (hq : ∀ c : Phase,
      ∫⁻ z : Phase, QdiffE α χ row N (signB row N) c z ∂(vlasovMeasure f s) ≤
        ENNReal.ofReal Aq) :
    ∫⁻ Z : Config N, ENNReal.ofReal (tA2 α χ row N flow.Φ s k v b p Z)
        ∂(productLaw f s N) ≤
      ENNReal.ofReal (A0 * A0 * Aq) +
        (if v = p then ENNReal.ofReal (Aws * A0) else 0) +
        (if k = p then ENNReal.ofReal (Aws * A0) else 0) := by
  classical
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob1 : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  let μ1 := vlasovMeasure f s
  let μ := productLaw f s N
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
    change (∫⁻ c : Phase, (1 : ℝ≥0∞) ∂(vlasovMeasure f s)) ≤ 1
    simp
  -- basic uncurried measurabilities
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
  -- branch k = v or v = b: the summand vanishes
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
  -- branch v = p: merge Qdiff(b, v) with J_0(v, b)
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
    have hwrap := productLaw_star2_le (f := f) (s := s) (N := N)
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
  -- branch k = p: weighted bound on J'_{kp'} with the force to b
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
    have hwrap := productLaw_triangle_le (f := f) (s := s) (N := N)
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
  -- generic branch: three distinct labels v, k, b, p form a chain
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
  have hwrap := productLaw_chain_le (f := f) (s := s) (N := N)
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
