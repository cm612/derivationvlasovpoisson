module

public import VPFPChaos.Tracking.X2.X2SignedStoppedIntegral

/-!
# X2: time-integral bounds and outer integral reductions for stopped Dynkin

This module factors the `F1j`/`F2j` integrability and outer-integral identities
out of the long stopped signed Dynkin proof.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- Bounds and outer integral reductions for the stopped signed Dynkin argument. -/
lemma trkX2_signed_F_facts
    {U : Type*} [MeasurableSpace U] {k N : ℕ} {hk : k ≤ N} {σ : ℝ}
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M)
    {K : ℝ} {ψ : (Fin k → Phase) → ℝ} (hψ : IsC3b ψ K)
    {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} (hCc : 0 ≤ Cc)
    (hcm : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2)
    (hcb : ∀ u p, |c u p| ≤ Cc)
    {A : ℝ≥0 → Samp U N → ℝ} (s t : ℝ≥0) (hst : s ≤ t)
    (G : Samp U N → ℝ) (hG : Measurable[filt (U := U) (N := N) s] G)
    (B : ℝ) (hB : ∀ p, |G p| ≤ B) :
    let P : Measure (Samp U N) := Pr ν W
    let S : ℝ≥0 → Samp U N → ℝ := trkX2_stopClock hk hS
    let muT : Measure ℝ := volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))
    let mu : Measure (ℝ × Samp U N) := muT.prod P
    let Sprod : ℝ × Samp U N → ℝ := fun q =>
      if q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) then S q.1.toNNReal q.2 else 0
    let realUmain : ℝ × Samp U N → ℝ := fun q =>
      if q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) then
        if live (ζ q.2) q.1 then
          G q.2 * Real.exp (-A q.1.toNNReal q.2) *
            (genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
              - c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2))
        else 0
      else 0
    let realUshift : ℝ × Samp U N → ℝ := fun q =>
      if q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) then
        if live (ζ q.2) q.1 then
          G q.2 * Real.exp (-A q.1.toNNReal q.2) * ψ (Z q.1.toNNReal q.2)
        else 0
      else 0
    let F1j : ℝ → ℝ × Samp U N → ℝ := fun x q =>
      if live (ζ q.2) q.1 then
        Real.exp (-(A q.1.toNNReal q.2 + x * S q.1.toNNReal q.2)) *
          (genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
            - c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2))
      else 0
    let F2j : ℝ → ℝ × Samp U N → ℝ := fun x q =>
      if live (ζ q.2) q.1 then
        Real.exp (-(A q.1.toNNReal q.2 + x * S q.1.toNNReal q.2)) *
          ψ (Z q.1.toNNReal q.2)
      else 0
    MeasurableSet {q : ℝ × Samp U N | live (ζ q.2) q.1} →
    (Measurable fun q : ℝ × Samp U N => A q.1.toNNReal q.2) →
    (Measurable fun q : ℝ × Samp U N => trkX2_stopClock hk hS q.1.toNNReal q.2) →
    (Measurable fun q : ℝ × Samp U N => c q.1.toNNReal q.2) →
    (Measurable fun q : ℝ × Samp U N => Z q.1.toNNReal q.2) →
    (Measurable fun q : ℝ × Samp U N =>
      genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)) →
    (Measurable fun q : ℝ × Samp U N => ψ (Z q.1.toNNReal q.2)) →
    MeasurableSet {q : ℝ × Samp U N | q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ)} →
    (∀ r p, |A r p| ≤ Cc * (r : ℝ)) →
    (∀ x : ℝ, Integrable (fun q => realUmain q * Real.exp (-x * Sprod q)) mu) →
    (∀ x : ℝ, Integrable (fun q => realUshift q * Real.exp (-x * Sprod q)) mu) →
    (∀ x : ℝ, (∫ q, realUmain q * Real.exp (-x * Sprod q) ∂mu) =
      ∫ p, (∫ u in Set.Ioc (s : ℝ) (t : ℝ),
          realUmain (u, p) * Real.exp (-x * Sprod (u, p)) ∂volume) ∂P) →
    (∀ x : ℝ, (∫ q, realUshift q * Real.exp (-x * Sprod q) ∂mu) =
      ∫ p, (∫ u in Set.Ioc (s : ℝ) (t : ℝ),
          realUshift (u, p) * Real.exp (-x * Sprod (u, p)) ∂volume) ∂P) →
    (∀ x : ℝ, Measurable (F1j x)) ∧
    (∀ x : ℝ, Measurable (F2j x)) ∧
    (∀ (x : ℝ) (p : Samp U N),
      Integrable (fun u : ℝ => F1j x (u, p)) muT) ∧
    (∀ (x : ℝ) (p : Samp U N),
      Integrable (fun u : ℝ => F2j x (u, p)) muT) ∧
    (∀ (x : ℝ) (p : Samp U N),
      (∫ u, realUmain (u, p) * Real.exp (-x * Sprod (u, p)) ∂muT)
        = G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F1j x (u, p) ∂volume)) ∧
    (∀ (x : ℝ) (p : Samp U N),
      (∫ u, realUshift (u, p) * Real.exp (-x * Sprod (u, p)) ∂muT)
        = G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F2j x (u, p) ∂volume)) ∧
    (∀ x : ℝ,
      (∫ q, realUmain q * Real.exp (-x * Sprod q) ∂mu)
        = ∫ p, G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F1j x (u, p) ∂volume) ∂P) ∧
    (∀ x : ℝ,
      (∫ q, realUshift q * Real.exp (-x * Sprod q) ∂mu)
        = ∫ p, G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F2j x (u, p) ∂volume) ∂P) := by
  dsimp only
  intro hlive_joint hjoint_A hjoint_S hjoint_c hjoint_Z hjoint_gen hjoint_ψ
    hInT_meas hA_bound hFmain_int hFshift_int hFmain_swap hFshift_swap
  have hK0 : 0 ≤ K := le_trans (abs_nonneg (ψ 0)) (hψ.bound0 0)
  let P : Measure (Samp U N) := Pr ν W
  let S : ℝ≥0 → Samp U N → ℝ := trkX2_stopClock hk hS
  let muT : Measure ℝ := volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))
  let mu : Measure (ℝ × Samp U N) := muT.prod P
  let Sprod : ℝ × Samp U N → ℝ := fun q =>
    if q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) then S q.1.toNNReal q.2 else 0
  let realUmain : ℝ × Samp U N → ℝ := fun q =>
    if q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) then
      if live (ζ q.2) q.1 then
        G q.2 * Real.exp (-A q.1.toNNReal q.2) *
          (genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
            - c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2))
      else 0
    else 0
  let realUshift : ℝ × Samp U N → ℝ := fun q =>
    if q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) then
      if live (ζ q.2) q.1 then
        G q.2 * Real.exp (-A q.1.toNNReal q.2) * ψ (Z q.1.toNNReal q.2)
      else 0
    else 0
  let F1j : ℝ → ℝ × Samp U N → ℝ := fun x q =>
    if live (ζ q.2) q.1 then
      Real.exp (-(A q.1.toNNReal q.2 + x * S q.1.toNNReal q.2)) *
        (genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
          - c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2))
    else 0
  let F2j : ℝ → ℝ × Samp U N → ℝ := fun x q =>
    if live (ζ q.2) q.1 then
      Real.exp (-(A q.1.toNNReal q.2 + x * S q.1.toNNReal q.2)) *
        ψ (Z q.1.toNNReal q.2)
    else 0
  have hGmeas : Measurable G := hG.mono (Dynkin.filt_le s) le_rfl
  haveI hmuTfin : IsFiniteMeasure muT := by
    dsimp [muT]
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hF1j_meas : ∀ x : ℝ, Measurable (F1j x) := by
    intro x
    unfold F1j
    refine Measurable.ite hlive_joint ?_ measurable_const
    have hExp : Measurable fun q : ℝ × Samp U N =>
        Real.exp (-(A q.1.toNNReal q.2 + x * S q.1.toNNReal q.2)) :=
      Real.measurable_exp.comp ((hjoint_A.add (hjoint_S.const_mul x)).neg)
    exact hExp.mul (hjoint_gen.sub (hjoint_c.mul hjoint_ψ))
  have hF2j_meas : ∀ x : ℝ, Measurable (F2j x) := by
    intro x
    unfold F2j
    refine Measurable.ite hlive_joint ?_ measurable_const
    have hExp : Measurable fun q : ℝ × Samp U N =>
        Real.exp (-(A q.1.toNNReal q.2 + x * S q.1.toNNReal q.2)) :=
      Real.measurable_exp.comp ((hjoint_A.add (hjoint_S.const_mul x)).neg)
    exact hExp.mul hjoint_ψ
  have hF1j_int : ∀ (x : ℝ) (p : Samp U N),
      Integrable (fun u : ℝ => F1j x (u, p)) muT := by
    intro x p
    have hmeas : AEStronglyMeasurable (fun u : ℝ => F1j x (u, p)) muT :=
      ((hF1j_meas x).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    let Bnd : ℝ := Real.exp ((Cc + |x|) * (t : ℝ)) *
      ((k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K)
    refine Integrable.of_bound hmeas Bnd ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun u hu => ?_
    have hu_le : u.toNNReal ≤ t := by
      rw [Real.toNNReal_le_iff_le_coe]
      exact hu.2
    have hu_lt : ((u.toNNReal : ℝ≥0) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hu_le
    have hSval : S u.toNNReal p = trkX2_stopClock hk hS u.toNNReal p := rfl
    have hSnn : 0 ≤ S u.toNNReal p := by
      rw [hSval]; exact trkX2_stopClock_nonneg hk hS _ _
    have hSle : S u.toNNReal p ≤ (t : ℝ) := by
      rw [hSval]
      exact (trkX2_stopClock_le hk hS u.toNNReal p).trans hu_lt
    have hA_low : -Cc * (t : ℝ) ≤ A u.toNNReal p := by
      have h2 : -(Cc * ((u.toNNReal : ℝ≥0) : ℝ)) ≤ A u.toNNReal p := by
        have h := (abs_le.mp (hA_bound u.toNNReal p)).1
        simpa [neg_mul] using h
      have h3 : Cc * ((u.toNNReal : ℝ≥0) : ℝ) ≤ Cc * (t : ℝ) :=
        mul_le_mul_of_nonneg_left hu_lt hCc
      linarith
    have hx_low : -(|x| * (t : ℝ)) ≤ x * S u.toNNReal p := by
      have h1 : -(x * S u.toNNReal p) ≤ |x * S u.toNNReal p| := neg_le_abs _
      have h2 : |x * S u.toNNReal p| ≤ |x| * (t : ℝ) := by
        rw [abs_mul, abs_of_nonneg hSnn]
        exact mul_le_mul_of_nonneg_left hSle (abs_nonneg x)
      linarith
    have hAshift : -(A u.toNNReal p + x * S u.toNNReal p) ≤ (Cc + |x|) * (t : ℝ) := by
      have h1 : -(A u.toNNReal p + x * S u.toNNReal p)
          = -A u.toNNReal p - x * S u.toNNReal p := by ring
      rw [h1]
      nlinarith
    by_cases hl : live (ζ p) u
    · have hFval : F1j x (u, p) =
          Real.exp (-(A u.toNNReal p + x * S u.toNNReal p)) *
            (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
              - c u.toNNReal p * ψ (Z u.toNNReal p)) := by
        unfold F1j
        rw [if_pos hl]
      rw [Real.norm_eq_abs, hFval, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hExp_le : Real.exp (-(A u.toNNReal p + x * S u.toNNReal p)) ≤
          Real.exp ((Cc + |x|) * (t : ℝ)) := Real.exp_le_exp.mpr hAshift
      have hZ : ∀ i, ‖(Z u.toNNReal p i).2‖ ≤ M :=
        fun i => hS.v_bdd p u.toNNReal i hl
      have hβ : ∀ i, ‖b u.toNNReal p i‖ ≤ C :=
        fun i => hS.b_bdd p u.toNNReal i hl
      have hgen := Dynkin.abs_genK_le hψ σ (Z u.toNNReal p) (b u.toNNReal p) hZ hβ
      have hψb := hψ.bound0 (Z u.toNNReal p)
      have hcψ : |c u.toNNReal p * ψ (Z u.toNNReal p)| ≤ Cc * K := by
        rw [abs_mul]
        exact mul_le_mul (hcb _ _) hψb (abs_nonneg _) hCc
      have hdiff : |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
            - c u.toNNReal p * ψ (Z u.toNNReal p)|
          ≤ (k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K :=
        (abs_sub _ _).trans (add_le_add hgen hcψ)
      exact mul_le_mul hExp_le hdiff (abs_nonneg _) (Real.exp_pos _).le
    · have hFval : F1j x (u, p) = 0 := by
        unfold F1j
        rw [if_neg hl]
      rw [Real.norm_eq_abs, hFval, abs_zero]
      have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast Nat.zero_le k
      have hM0 := hS.M_nonneg
      have hC0 := hS.C_nonneg
      have hBnn : 0 ≤ (k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K := by
        have h1 : 0 ≤ (M + C + 3 * |σ|) := by
          have hσ0 : 0 ≤ |σ| := abs_nonneg σ
          linarith
        have h2 : 0 ≤ (k : ℝ) * (M + C + 3 * |σ|) + Cc :=
          add_nonneg (mul_nonneg hk0 h1) hCc
        have heq : (k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K =
            K * ((k : ℝ) * (M + C + 3 * |σ|) + Cc) := by ring
        rw [heq]
        exact mul_nonneg hK0 h2
      dsimp [Bnd]
      exact mul_nonneg (Real.exp_pos _).le hBnn
  have hF2j_int : ∀ (x : ℝ) (p : Samp U N),
      Integrable (fun u : ℝ => F2j x (u, p)) muT := by
    intro x p
    have hmeas : AEStronglyMeasurable (fun u : ℝ => F2j x (u, p)) muT :=
      Measurable.aestronglyMeasurable ((hF2j_meas x).comp (measurable_id.prodMk measurable_const))
    let Bnd : ℝ := Real.exp ((Cc + |x|) * (t : ℝ)) * K
    refine Integrable.of_bound hmeas Bnd ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun u hu => ?_
    have hu_le : u.toNNReal ≤ t := by
      rw [Real.toNNReal_le_iff_le_coe]
      exact hu.2
    have hu_lt : ((u.toNNReal : ℝ≥0) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hu_le
    have hSval : S u.toNNReal p = trkX2_stopClock hk hS u.toNNReal p := rfl
    have hSnn : 0 ≤ S u.toNNReal p := by
      rw [hSval]; exact trkX2_stopClock_nonneg hk hS _ _
    have hSle : S u.toNNReal p ≤ (t : ℝ) := by
      rw [hSval]
      exact (trkX2_stopClock_le hk hS u.toNNReal p).trans hu_lt
    have hA_low : -Cc * (t : ℝ) ≤ A u.toNNReal p := by
      have h2 : -(Cc * ((u.toNNReal : ℝ≥0) : ℝ)) ≤ A u.toNNReal p := by
        have h := (abs_le.mp (hA_bound u.toNNReal p)).1
        simpa [neg_mul] using h
      have h3 : Cc * ((u.toNNReal : ℝ≥0) : ℝ) ≤ Cc * (t : ℝ) :=
        mul_le_mul_of_nonneg_left hu_lt hCc
      linarith
    have hx_low : -(|x| * (t : ℝ)) ≤ x * S u.toNNReal p := by
      have h1 : -(x * S u.toNNReal p) ≤ |x * S u.toNNReal p| := neg_le_abs _
      have h2 : |x * S u.toNNReal p| ≤ |x| * (t : ℝ) := by
        rw [abs_mul, abs_of_nonneg hSnn]
        exact mul_le_mul_of_nonneg_left hSle (abs_nonneg x)
      linarith
    have hAshift : -(A u.toNNReal p + x * S u.toNNReal p) ≤ (Cc + |x|) * (t : ℝ) := by
      have h1 : -(A u.toNNReal p + x * S u.toNNReal p)
          = -A u.toNNReal p - x * S u.toNNReal p := by ring
      rw [h1]
      nlinarith
    by_cases hl : live (ζ p) u
    · have hFval : F2j x (u, p) =
          Real.exp (-(A u.toNNReal p + x * S u.toNNReal p)) *
            ψ (Z u.toNNReal p) := by
        unfold F2j
        rw [if_pos hl]
      rw [Real.norm_eq_abs, hFval, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr hAshift) (hψ.bound0 (Z u.toNNReal p))
        (abs_nonneg _) (Real.exp_pos _).le
    · have hFval : F2j x (u, p) = 0 := by
        unfold F2j
        rw [if_neg hl]
      rw [Real.norm_eq_abs, hFval, abs_zero]
      have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast Nat.zero_le k
      have hM0 := hS.M_nonneg
      have hC0 := hS.C_nonneg
      have hBnn : 0 ≤ (k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K := by
        have h1 : 0 ≤ (M + C + 3 * |σ|) := by
          have hσ0 : 0 ≤ |σ| := abs_nonneg σ
          linarith
        have h2 : 0 ≤ (k : ℝ) * (M + C + 3 * |σ|) + Cc :=
          add_nonneg (mul_nonneg hk0 h1) hCc
        have heq : (k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K =
            K * ((k : ℝ) * (M + C + 3 * |σ|) + Cc) := by ring
        rw [heq]
        exact mul_nonneg hK0 h2
      dsimp [Bnd]
      exact mul_nonneg (Real.exp_pos _).le hK0
  have houter_main_eq : ∀ (x : ℝ) (p : Samp U N),
      (∫ u, realUmain (u, p) * Real.exp (-x * Sprod (u, p)) ∂muT)
        = G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F1j x (u, p) ∂volume) := by
    intro x p
    have hmuT : muT = volume.restrict (Set.Ioc (s : ℝ) (t : ℝ)) := rfl
    rw [hmuT]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hSprod_u : Sprod (u, p) = S u.toNNReal p := by
      unfold Sprod
      rw [if_pos hu]
    unfold realUmain
    rw [hSprod_u, if_pos hu]
    by_cases hl : live (ζ p) u
    · rw [if_pos hl]
      have hcomb : Real.exp (-A u.toNNReal p) * Real.exp (-x * S u.toNNReal p)
          = Real.exp (-(A u.toNNReal p + x * S u.toNNReal p)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      unfold F1j
      rw [if_pos hl]
      rw [show (G p * Real.exp (-A u.toNNReal p)) *
            (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
              - c u.toNNReal p * ψ (Z u.toNNReal p)) *
            Real.exp (-x * S u.toNNReal p)
          = G p * ((Real.exp (-A u.toNNReal p) * Real.exp (-x * S u.toNNReal p)) *
            (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
              - c u.toNNReal p * ψ (Z u.toNNReal p))) by ring]
      rw [hcomb]
    · rw [if_neg hl]
      unfold F1j
      rw [if_neg hl]
      simp
  have houter_shift_eq : ∀ (x : ℝ) (p : Samp U N),
      (∫ u, realUshift (u, p) * Real.exp (-x * Sprod (u, p)) ∂muT)
        = G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F2j x (u, p) ∂volume) := by
    intro x p
    have hmuT : muT = volume.restrict (Set.Ioc (s : ℝ) (t : ℝ)) := rfl
    rw [hmuT]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hSprod_u : Sprod (u, p) = S u.toNNReal p := by
      unfold Sprod
      rw [if_pos hu]
    unfold realUshift
    rw [hSprod_u, if_pos hu]
    by_cases hl : live (ζ p) u
    · rw [if_pos hl]
      have hcomb : Real.exp (-A u.toNNReal p) * Real.exp (-x * S u.toNNReal p)
          = Real.exp (-(A u.toNNReal p + x * S u.toNNReal p)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      unfold F2j
      rw [if_pos hl]
      rw [show (G p * Real.exp (-A u.toNNReal p)) * ψ (Z u.toNNReal p) *
            Real.exp (-x * S u.toNNReal p)
          = G p * ((Real.exp (-A u.toNNReal p) * Real.exp (-x * S u.toNNReal p)) *
            ψ (Z u.toNNReal p)) by ring]
      rw [hcomb]
    · rw [if_neg hl]
      unfold F2j
      rw [if_neg hl]
      simp
  have hFmain_eq : ∀ x : ℝ,
      (∫ q, realUmain q * Real.exp (-x * Sprod q) ∂mu)
        = ∫ p, G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F1j x (u, p) ∂volume) ∂P := by
    intro x
    rw [hFmain_swap x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    exact houter_main_eq x p
  have hFshift_eq : ∀ x : ℝ,
      (∫ q, realUshift q * Real.exp (-x * Sprod q) ∂mu)
        = ∫ p, G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F2j x (u, p) ∂volume) ∂P := by
    intro x
    rw [hFshift_swap x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    exact houter_shift_eq x p
  exact ⟨hF1j_meas, hF2j_meas, hF1j_int, hF2j_int,
    houter_main_eq, houter_shift_eq, hFmain_eq, hFshift_eq⟩

end VPFPChaos.Tracking.X2
