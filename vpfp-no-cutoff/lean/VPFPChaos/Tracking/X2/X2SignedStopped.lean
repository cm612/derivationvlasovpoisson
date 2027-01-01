module

public import VPFPChaos.Tracking.X2.X2SignedStoppedAnalytic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# X2: signed killed Dynkin identity for a general stopping time

The unstopped signed identity of `DynkinSigned.lean` is extended to a system
`StoppedSys hk σ ν W ζ Z b C M` stopped at an arbitrary stopping time `ζ`.
The shift by a constant killing rate reduces the identity to the production
nonnegative `dynkin_killed`; the shift is removed by complex analyticity in the
shift parameter (entire parameter integral vanishing on a half-line).

The proof is split across `X2SignedStoppedBase/Setup/Integral/F/Analytic`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- **Signed killed Dynkin identity for a general stopping time.** -/
theorem trkX2_dynkin_killed_signed_stopped
    {U : Type*} [MeasurableSpace U] {k N : ℕ} {hk : k ≤ N} {σ : ℝ}
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W)
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M)
    (hσ : 0 ≤ σ) {ψ : (Fin k → Phase) → ℝ} (hψ : IsC3b ψ K)
    {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} (hCc : 0 ≤ Cc)
    (hcm : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2)
    (hcb : ∀ u p, |c u p| ≤ Cc)
    {A : ℝ≥0 → Samp U N → ℝ}
    (hAdef : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ),
      if live (ζ p) u then c u.toNNReal p else 0)
    (hAad : ∀ t, Measurable[filt (U := U) (N := N) t] (A t))
    {s t : ℝ≥0} (hst : s ≤ t)
    {G : Samp U N → ℝ} (hG : Measurable[filt (U := U) (N := N) s] G)
    {B : ℝ} (hB : ∀ p, |G p| ≤ B) :
    ∫ p, G p * (Real.exp (-A t p) * ψ (Z t p)) ∂(Pr ν W)
      - ∫ p, G p * (Real.exp (-A s p) * ψ (Z s p)) ∂(Pr ν W)
    = ∫ p, G p * (∫ u in (s : ℝ)..(t : ℝ),
        if live (ζ p) u then Real.exp (-A u.toNNReal p) *
          (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
            - c u.toNNReal p * ψ (Z u.toNNReal p)) else 0) ∂(Pr ν W) := by
  let P : Measure (Samp U N) := Pr ν W
  haveI hWprob : IsProbabilityMeasure W := hW.isProbabilityMeasure
  haveI hPprob : IsProbabilityMeasure P := by
    dsimp [P, Pr]
    infer_instance
  haveI hPfin : IsFiniteMeasure P := inferInstance
  let S : ℝ≥0 → Samp U N → ℝ := trkX2_stopClock hk hS
  have hSmeas : ∀ r, Measurable (S r) := fun r =>
    (trkX2_stopClock_adapted hk hS r).mono (Dynkin.filt_le r) le_rfl
  have hK0 : 0 ≤ K := le_trans (abs_nonneg (ψ 0)) (hψ.bound0 0)
  have hBabs : ∀ p, |G p| ≤ |B| := fun p => (hB p).trans (le_abs_self B)
  have hA_bound : ∀ r p, |A r p| ≤ Cc * (r : ℝ) := by
    intro r p
    rw [hAdef p r]
    have hg_bd : ∀ u : ℝ, |(if live (ζ p) u then c u.toNNReal p else 0)| ≤ Cc := by
      intro u
      split_ifs with h
      · exact hcb u.toNNReal p
      · simpa using hCc
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (r : ℝ)) (C := Cc)
      (f := fun u : ℝ => (if live (ζ p) u then c u.toNNReal p else 0))
      (fun u _ => by rw [Real.norm_eq_abs]; exact hg_bd u)
    simpa [Real.norm_eq_abs, sub_zero, abs_of_nonneg r.2] using hni
  -- joint measurability of `u ↦ A (u⁺)` and `u ↦ S (u⁺)`
  have hjoint_S : Measurable fun q : ℝ × Samp U N => S q.1.toNNReal q.2 := by
    have hζm : Measurable ζ := trkX2_measurable_stopTime' hS.stop
    have hfun : (fun q : ℝ × Samp U N => S q.1.toNNReal q.2)
        = fun q => (min ((q.1.toNNReal : ℝ≥0) : ℝ≥0∞) (ζ q.2)).toReal := by
      funext q
      exact trkX2_stopClock_eq_min hk hS q.1.toNNReal q.2
    rw [hfun]
    refine ENNReal.measurable_toReal.comp ?_
    exact ((measurable_real_toNNReal.comp measurable_fst).coe_nnreal_ennreal).min
      (hζm.comp measurable_snd)
  let x0 : ℝ := max Cc 0
  let κ := trkX2_killRate_shift hS hCc hcm hcb hAdef hAad (x := x0) le_rfl
  have hjoint_A' : Measurable fun q : ℝ × Samp U N =>
      (fun r p => A r p + x0 * S r p) q.1.toNNReal q.2 :=
    Dynkin.measurable_jointA κ
  have hjoint_A : Measurable fun q : ℝ × Samp U N => A q.1.toNNReal q.2 := by
    have h := hjoint_A'.sub (hjoint_S.const_mul x0)
    convert h using 1
    funext q
    simp only [Pi.sub_apply]
    ring
  have hjoint_c : Measurable fun q : ℝ × Samp U N => c q.1.toNNReal q.2 :=
    hcm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hjoint_Z : Measurable fun q : ℝ × Samp U N => Z q.1.toNNReal q.2 :=
    Dynkin.measurable_jointZ hS
  have hjoint_gen : Measurable fun q : ℝ × Samp U N =>
      genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2) :=
    Dynkin.measurable_jointGen hS hψ
  have hjoint_ψ : Measurable fun q : ℝ × Samp U N => ψ (Z q.1.toNNReal q.2) :=
    hψ.contDiff.continuous.measurable.comp hjoint_Z
  have hlive_joint : MeasurableSet {q : ℝ × Samp U N | live (ζ q.2) q.1} :=
    trkX2_measurableSet_live_real hS.stop
  have hInT_meas : MeasurableSet {q : ℝ × Samp U N | q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ)} :=
    measurable_fst measurableSet_Ioc
  have hGmeas : Measurable G := hG.mono (Dynkin.filt_le s) le_rfl
  -- real terms on the probability space
  let Lfun : ℝ≥0 → Samp U N → ℝ := fun r p =>
    G p * (Real.exp (-A r p) * ψ (Z r p))
  have hLmeas : ∀ r, Measurable (Lfun r) := by
    intro r
    have hAm : Measurable (A r) := (hAad r).mono (Dynkin.filt_le r) le_rfl
    have hZm : Measurable (Z r) := (hS.adapted r).mono (Dynkin.filt_le r) le_rfl
    exact hGmeas.mul ((Real.measurable_exp.comp hAm.neg).mul
      (hψ.contDiff.continuous.measurable.comp hZm))
  have hL_bound : ∀ r p, |Lfun r p| ≤ |B| * (Real.exp (Cc * (r : ℝ)) * K) := by
    intro r p
    have hAr := hA_bound r p
    have hAle : Real.exp (-A r p) ≤ Real.exp (Cc * (r : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h1 := (abs_le.mp hAr).1
      linarith
    have hψb := hψ.bound0 (Z r p)
    have hexp_pos : 0 < Real.exp (-A r p) := Real.exp_pos _
    calc |Lfun r p| = |G p| * (Real.exp (-A r p) * |ψ (Z r p)|) := by
          simp only [Lfun, abs_mul, abs_of_pos hexp_pos]
      _ ≤ |B| * (Real.exp (Cc * (r : ℝ)) * K) := by
          have h2 : Real.exp (-A r p) * |ψ (Z r p)| ≤
              Real.exp (Cc * (r : ℝ)) * K :=
            mul_le_mul hAle hψb (abs_nonneg _) (Real.exp_pos _).le
          exact mul_le_mul (hBabs p) h2 (by positivity) (abs_nonneg B)
  have hL_int : ∀ r, Integrable (fun p => ((Lfun r p : ℝ) : ℂ)) P := by
    intro r
    refine Integrable.of_bound
      ((Complex.continuous_ofReal.measurable.comp (hLmeas r)).aestronglyMeasurable)
      (|B| * (Real.exp (Cc * (r : ℝ)) * K)) (ae_of_all _ fun p => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hL_bound r p
  -- product space for time integrals
  let muT : Measure ℝ := volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))
  haveI hmuTfin : IsFiniteMeasure muT := by
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  let mu : Measure (ℝ × Samp U N) := muT.prod P
  haveI hmufin : IsFiniteMeasure mu := inferInstance
  let Sprod : ℝ × Samp U N → ℝ := fun q =>
    if q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) then S q.1.toNNReal q.2 else 0
  have hSprod_meas : Measurable Sprod := by
    unfold Sprod
    exact Measurable.ite hInT_meas hjoint_S measurable_const
  have hSprod_bd : ∀ q, |Sprod q| ≤ (t : ℝ) := by
    intro q
    unfold Sprod
    split_ifs with hIn
    · have h1 := trkX2_stopClock_le hk hS q.1.toNNReal q.2
      have h2 : (q.1.toNNReal : ℝ) ≤ (t : ℝ) := by
        have hle : q.1.toNNReal ≤ t := by
          rw [Real.toNNReal_le_iff_le_coe]
          exact hIn.2
        exact_mod_cast hle
      have hnn := trkX2_stopClock_nonneg hk hS q.1.toNNReal q.2
      rw [abs_of_nonneg hnn]
      exact h1.trans h2
    · simpa using t.2
  let realUmain : ℝ × Samp U N → ℝ := fun q =>
    if q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) then
      if live (ζ q.2) q.1 then
        G q.2 * Real.exp (-A q.1.toNNReal q.2) *
          (genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
            - c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2))
      else 0
    else 0
  let Umain : ℝ × Samp U N → ℂ := fun q => ((realUmain q : ℝ) : ℂ)
  let realUshift : ℝ × Samp U N → ℝ := fun q =>
    if q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) then
      if live (ζ q.2) q.1 then
        G q.2 * Real.exp (-A q.1.toNNReal q.2) * ψ (Z q.1.toNNReal q.2)
      else 0
    else 0
  let Ushift : ℝ × Samp U N → ℂ := fun q => ((realUshift q : ℝ) : ℂ)
  have hrealUmain_meas : Measurable realUmain := by
    unfold realUmain
    refine Measurable.ite hInT_meas ?_ measurable_const
    refine Measurable.ite hlive_joint ?_ measurable_const
    have hAexp : Measurable fun q : ℝ × Samp U N =>
        Real.exp (-A q.1.toNNReal q.2) := Real.measurable_exp.comp hjoint_A.neg
    have hinner : Measurable fun q : ℝ × Samp U N =>
        G q.2 * Real.exp (-A q.1.toNNReal q.2) *
          (genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
            - c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2)) :=
      ((hGmeas.comp measurable_snd).mul hAexp).mul
        (hjoint_gen.sub (hjoint_c.mul hjoint_ψ))
    exact hinner
  have hrealUshift_meas : Measurable realUshift := by
    unfold realUshift
    refine Measurable.ite hInT_meas ?_ measurable_const
    refine Measurable.ite hlive_joint ?_ measurable_const
    have hAexp : Measurable fun q : ℝ × Samp U N =>
        Real.exp (-A q.1.toNNReal q.2) := Real.measurable_exp.comp hjoint_A.neg
    have hinner : Measurable fun q : ℝ × Samp U N =>
        G q.2 * Real.exp (-A q.1.toNNReal q.2) * ψ (Z q.1.toNNReal q.2) :=
      ((hGmeas.comp measurable_snd).mul hAexp).mul hjoint_ψ
    exact hinner
  have hUmain_meas : Measurable Umain :=
    Complex.continuous_ofReal.measurable.comp hrealUmain_meas
  have hUshift_meas : Measurable Ushift :=
    Complex.continuous_ofReal.measurable.comp hrealUshift_meas
  let Cexp : ℝ := Real.exp (Cc * (t : ℝ))
  have hCexp_pos : 0 < Cexp := Real.exp_pos _
  let BoundMain : ℝ :=
    |B| * Cexp * ((k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K)
  let BoundShift : ℝ := |B| * (Cexp * K)
  have hBoundMain_nonneg : 0 ≤ BoundMain := by
    dsimp [BoundMain]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hM := hS.M_nonneg
    have hC := hS.C_nonneg
    positivity
  have hBoundShift_nonneg : 0 ≤ BoundShift := by
    dsimp [BoundShift]
    positivity
  have hUbound_exp : ∀ (q : ℝ × Samp U N),
      q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) →
      Real.exp (-A q.1.toNNReal q.2) ≤ Cexp := by
    intro q hIn
    apply Real.exp_le_exp.mpr
    have h1 := (abs_le.mp (hA_bound q.1.toNNReal q.2)).1
    have hle : q.1.toNNReal ≤ t := by
      rw [Real.toNNReal_le_iff_le_coe]
      exact hIn.2
    have hcast : ((q.1.toNNReal : ℝ≥0) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hle
    have hmul : Cc * ((q.1.toNNReal : ℝ≥0) : ℝ) ≤ Cc * (t : ℝ) :=
      mul_le_mul_of_nonneg_left hcast hCc
    linarith
  have hUmain_bound : ∀ q, ‖Umain q‖ ≤ BoundMain := by
    intro q
    rw [show Umain q = ((realUmain q : ℝ) : ℂ) from rfl,
      Complex.norm_real, Real.norm_eq_abs]
    unfold realUmain
    split_ifs with hIn hl
    · have hlive' : ((q.1.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ q.2 := hl
      have hz : ∀ i, ‖(Z q.1.toNNReal q.2 i).2‖ ≤ M :=
        fun i => hS.v_bdd q.2 q.1.toNNReal i hlive'
      have hβ : ∀ i, ‖b q.1.toNNReal q.2 i‖ ≤ C :=
        fun i => hS.b_bdd q.2 q.1.toNNReal i hlive'
      have hgen := Dynkin.abs_genK_le hψ σ (Z q.1.toNNReal q.2)
        (b q.1.toNNReal q.2) hz hβ
      have hψb := hψ.bound0 (Z q.1.toNNReal q.2)
      have hcψ : |c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2)| ≤ Cc * K := by
        rw [abs_mul]
        exact mul_le_mul (hcb _ _) hψb (abs_nonneg _) hCc
      have hdiff : |genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
          - c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2)|
          ≤ (k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K :=
        (abs_sub _ _).trans (add_le_add hgen hcψ)
      have hexp_le := hUbound_exp q hIn
      have hexp_pos : 0 < Real.exp (-A q.1.toNNReal q.2) := Real.exp_pos _
      have h1 : |G q.2 * Real.exp (-A q.1.toNNReal q.2) *
          (genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
            - c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2))|
          = |G q.2| * (Real.exp (-A q.1.toNNReal q.2) *
              |genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
                - c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2)|) := by
            rw [abs_mul, abs_mul, abs_of_pos hexp_pos, mul_assoc]
      rw [h1]
      dsimp [BoundMain]
      have h2 : Real.exp (-A q.1.toNNReal q.2) *
            |genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
              - c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2)|
          ≤ Cexp * ((k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K) :=
        mul_le_mul hexp_le hdiff (abs_nonneg _) hCexp_pos.le
      simpa [BoundMain, mul_assoc] using
        mul_le_mul (hBabs q.2) h2 (by positivity) (abs_nonneg B)
    · simp [BoundMain, hBoundMain_nonneg]
    · simp [BoundMain, hBoundMain_nonneg]
  have hUshift_bound : ∀ q, ‖Ushift q‖ ≤ BoundShift := by
    intro q
    rw [show Ushift q = ((realUshift q : ℝ) : ℂ) from rfl,
      Complex.norm_real, Real.norm_eq_abs]
    unfold realUshift
    split_ifs with hIn hl
    · have hψb := hψ.bound0 (Z q.1.toNNReal q.2)
      have hexp_le := hUbound_exp q hIn
      have hexp_pos : 0 < Real.exp (-A q.1.toNNReal q.2) := Real.exp_pos _
      have h1 : |G q.2 * Real.exp (-A q.1.toNNReal q.2) *
          ψ (Z q.1.toNNReal q.2)|
          = |G q.2| * (Real.exp (-A q.1.toNNReal q.2) * |ψ (Z q.1.toNNReal q.2)|) := by
        rw [abs_mul, abs_mul, abs_of_pos hexp_pos, mul_assoc]
      rw [h1]
      dsimp [BoundShift]
      have h2 : Real.exp (-A q.1.toNNReal q.2) * |ψ (Z q.1.toNNReal q.2)|
          ≤ Cexp * K := mul_le_mul hexp_le hψb (abs_nonneg _) hCexp_pos.le
      simpa [BoundShift, mul_assoc] using
        mul_le_mul (hBabs q.2) h2 (by positivity) (abs_nonneg B)
    · simp [BoundShift, hBoundShift_nonneg]
    · simp [BoundShift, hBoundShift_nonneg]
  have hUmain_int : Integrable Umain mu :=
    Integrable.of_bound hUmain_meas.aestronglyMeasurable BoundMain
      (ae_of_all _ fun q => hUmain_bound q)
  have hUshift_int : Integrable Ushift mu :=
    Integrable.of_bound hUshift_meas.aestronglyMeasurable BoundShift
      (ae_of_all _ fun q => hUshift_bound q)
  let IL : ℝ≥0 → ℂ → ℂ := fun r C =>
    ∫ p, ((Lfun r p : ℝ) : ℂ) * Complex.exp (-C * (S r p : ℂ)) ∂P
  let Rmain : ℂ → ℂ := fun C =>
    ∫ q, Umain q * Complex.exp (-C * (Sprod q : ℂ)) ∂mu
  let Rshift : ℂ → ℂ := fun C =>
    ∫ q, Ushift q * Complex.exp (-C * (Sprod q : ℂ)) ∂mu
  let Rfun : ℂ → ℂ := fun C => IL t C - IL s C - Rmain C + C * Rshift C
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

  have hIntFacts := trkX2_signed_integral_facts
    (A := A) (s := s) (t := t) (hst := hst) (G := G) (B := B) (Cc := Cc) (K := K)
    (BoundMain := BoundMain) (BoundShift := BoundShift)
    hW hS ψ c hBoundMain_nonneg hBoundShift_nonneg hK0
  dsimp only at hIntFacts
  obtain ⟨hFmain_int, hFshift_int, hRfun_diff, hIL_cast, hRmain_cast, hRshift_cast,
    hFmain_swap, hFshift_swap, hinner_main, hinner_shift⟩ :=
    hIntFacts hSmeas hLmeas hL_bound hL_int hSprod_meas hSprod_bd
      hrealUmain_meas hrealUshift_meas hUmain_meas hUshift_meas
      hUmain_bound hUshift_bound hUmain_int hUshift_int
  have hFFacts := trkX2_signed_F_facts
    (A := A) (s := s) (t := t) (hst := hst) (G := G) (hG := hG) (B := B) (hB := hB)
    (K := K) (hψ := hψ) hS hCc hcm hcb
  dsimp only at hFFacts
  obtain ⟨hF1j_meas, hF2j_meas, hF1j_int, hF2j_int, houter_main_eq, houter_shift_eq,
    hFmain_eq, hFshift_eq⟩ :=
    hFFacts hlive_joint hjoint_A hjoint_S hjoint_c hjoint_Z hjoint_gen hjoint_ψ
      hInT_meas hA_bound hFmain_int hFshift_int hFmain_swap hFshift_swap
  have hAnal := trkX2_signed_analytic_facts
    (A := A) (s := s) (t := t) (hst := hst) (G := G) (hG := hG) (B := B) (hB := hB)
    hW hS hσ hψ hCc hcm hcb hAdef hAad
  dsimp only at hAnal
  obtain ⟨hRfun_real_zero, hRfun_analytic, hRfun_zero⟩ :=
    hAnal hF1j_int hF2j_int hFmain_eq hFshift_eq houter_main_eq houter_shift_eq
      hFmain_int hFshift_int hRfun_diff hIL_cast hRmain_cast hRshift_cast
  have hIL_cast' : ∀ (x : ℝ) (r : ℝ≥0), IL r (x : ℂ) =
      ((∫ p, Lfun r p * Real.exp (-x * S r p) ∂P : ℝ) : ℂ) :=
    fun x r => hIL_cast x r
  have hRmain_cast' : ∀ x : ℝ, Rmain (x : ℂ) =
      ((∫ q, realUmain q * Real.exp (-x * Sprod q) ∂mu : ℝ) : ℂ) :=
    fun x => hRmain_cast x
  have hRshift_cast' : ∀ x : ℝ, Rshift (x : ℂ) =
      ((∫ q, realUshift q * Real.exp (-x * Sprod q) ∂mu : ℝ) : ℂ) :=
    fun x => hRshift_cast x
  have hFmain_eq' : ∀ x : ℝ, (∫ q, realUmain q * Real.exp (-x * Sprod q) ∂mu) =
      ∫ p, G p * (∫ u in Set.Ioc (s : ℝ) (t : ℝ), F1j x (u, p) ∂volume) ∂P :=
    fun x => hFmain_eq x
  have hRfun_zero' : ∀ C : ℂ, Rfun C = 0 := fun C => hRfun_zero C

  have hRmain0 : Rmain 0 =
      ((∫ p, G p * (∫ u in (s : ℝ)..(t : ℝ),
          if live (ζ p) u then Real.exp (-A u.toNNReal p) *
            (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
              - c u.toNNReal p * ψ (Z u.toNNReal p)) else 0 ∂volume) ∂P : ℝ) : ℂ) := by
    change Rmain ((0 : ℝ) : ℂ) = _
    rw [hRmain_cast' 0]
    congr 1
    have h := hFmain_eq' 0
    have hleft : (∫ q, realUmain q * Real.exp (-(0 : ℝ) * Sprod q) ∂mu)
        = ∫ q, realUmain q ∂mu := by simp
    rw [hleft] at h
    rw [hleft, h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    congr 1
    rw [intervalIntegral.integral_of_le (by exact_mod_cast hst)]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    dsimp only [F1j]
    by_cases hl : live (ζ p) u
    · rw [if_pos hl, if_pos hl]
      have hzero : A u.toNNReal p + (0 : ℝ) * S u.toNNReal p = A u.toNNReal p := by ring
      rw [hzero]
    · rw [if_neg hl, if_neg hl]
  let LHSreal : ℝ :=
    (∫ p, G p * (Real.exp (-A t p) * ψ (Z t p)) ∂P)
      - (∫ p, G p * (Real.exp (-A s p) * ψ (Z s p)) ∂P)
  let RHSreal : ℝ :=
    ∫ p, G p * (∫ u in (s : ℝ)..(t : ℝ),
        if live (ζ p) u then Real.exp (-A u.toNNReal p) *
          (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
            - c u.toNNReal p * ψ (Z u.toNNReal p)) else 0 ∂volume) ∂P
  have hIL0 : IL t (0 : ℂ) - IL s (0 : ℂ) = ((LHSreal : ℝ) : ℂ) := by
    change IL t ((0 : ℝ) : ℂ) - IL s ((0 : ℝ) : ℂ) = ((LHSreal : ℝ) : ℂ)
    rw [hIL_cast' 0 t, hIL_cast' 0 s]
    have ht0 : (∫ p, Lfun t p * Real.exp (-(0 : ℝ) * S t p) ∂P)
        = ∫ p, G p * (Real.exp (-A t p) * ψ (Z t p)) ∂P := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [Lfun]
      simp
    have hs0 : (∫ p, Lfun s p * Real.exp (-(0 : ℝ) * S s p) ∂P)
        = ∫ p, G p * (Real.exp (-A s p) * ψ (Z s p)) ∂P := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [Lfun]
      simp
    rw [ht0, hs0]
    dsimp only [LHSreal]
    push_cast
    ring
  have hcomplex_eq : ((LHSreal : ℝ) : ℂ) = ((RHSreal : ℝ) : ℂ) := by
    calc ((LHSreal : ℝ) : ℂ) = IL t (0 : ℂ) - IL s (0 : ℂ) := hIL0.symm
      _ = Rmain 0 := by
        have h := hRfun_zero' (0 : ℂ)
        unfold Rfun at h
        have h' : IL t (0 : ℂ) - IL s (0 : ℂ) - Rmain 0 = 0 := by
          simpa using h
        exact sub_eq_zero.mp h'
      _ = ((RHSreal : ℝ) : ℂ) := by
        dsimp only [RHSreal]
        exact hRmain0
  exact Complex.ofReal_injective hcomplex_eq

end VPFPChaos.Tracking.X2
