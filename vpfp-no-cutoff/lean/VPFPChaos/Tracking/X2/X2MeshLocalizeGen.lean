module

public import VPFPChaos.Tracking.X2.X2CondFatou
public import VPFPChaos.Tracking.X2.X2MeshPointwise
public import VPFPChaos.Tracking.X2.X2MeshCover
public import VPFPChaos.Tracking.X2.X2CutoffAlgebra

/-!
# X2: generic cutoff localization for a mesh window

This module generalises the localization argument of `X2MeshLocalizeH.lean` to a
level-dependent family of weight paths `ZW n` and a possibly different target path
`Z`.  On the good event at level `n` the two paths agree on the window `[s,t]`, so
the pointwise cutoff identity for `ZW n` transfers to the target martingale of `Z`.
The conclusion is both the conditional MGF bound and integrability of the target
exponential.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos VPFPChaos.Tracking VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory
  ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- Exponential of a `C3b` function has bounded value and inverse in terms of its
`C3b` constant. -/
lemma trkX2_gen_expCut_bounds {N : ℕ} {g : Config N → ℝ} {K : ℝ}
    (hK : VPFPChaos.Dynkin.IsC3b g K) (lam : ℝ) (z : Config N) :
    |trkX2_expCut g lam z| ≤ Real.exp (|lam| * |K|) ∧
      Real.exp (-(|lam| * |K|)) ≤ trkX2_expCut g lam z := by
  have hg := hK.bound0 z
  have habs : |lam * g z| ≤ |lam| * |K| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg.trans (le_abs_self K)) (abs_nonneg lam)
  have hsym : -( |lam| * |K|) ≤ lam * g z := neg_le_of_abs_le habs
  have hle : lam * g z ≤ |lam| * |K| := le_of_abs_le habs
  unfold trkX2_expCut
  constructor
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hle
  · exact Real.exp_le_exp.mpr hsym

/-- Inverse bound for the exponential cutoff. -/
lemma trkX2_gen_expCut_inv_bounds {N : ℕ} {g : Config N → ℝ} {K : ℝ}
    (hK : VPFPChaos.Dynkin.IsC3b g K) (lam : ℝ) (z : Config N) :
    |(trkX2_expCut g lam z)⁻¹| ≤ Real.exp (|lam| * |K|) := by
  obtain ⟨hup, hlow⟩ := trkX2_gen_expCut_bounds hK lam z
  have hpos : 0 < trkX2_expCut g lam z := Real.exp_pos _
  rw [abs_inv, abs_of_pos hpos, inv_le_comm₀ hpos (Real.exp_pos _)]
  rw [← Real.exp_neg]
  exact hlow

/-- Algebraic identity expressing the exponential of a window martingale increment
through the exponential cutoff weights and the carré-du-champ integral. -/
lemma trkX2_gen_martWin_identity {N : ℕ} {f g : Config N → ℝ} {ν lam : ℝ}
    {Z ZW : ℝ≥0 → (Config N × Noise N) → Fin N → Phase}
    {A : ℝ≥0 → (Config N × Noise N) → ℝ} {carre : Config N → ℝ} {s t : ℝ≥0}
    (hst : s ≤ t) {p : Config N × Noise N}
    (hgs : g (ZW s p) = f (Z s p)) (hgt : g (ZW t p) = f (Z t p))
    (hAdiff : A t p - A s p =
      lam * (∫ u in (s : ℝ)..(t : ℝ),
        VPFPChaos.Dynkin.genK ν f (Z (Real.toNNReal u) p)
          (forceC N (Z (Real.toNNReal u) p)))
      + ν * lam ^ 2 * (∫ u in (s : ℝ)..(t : ℝ),
          carre (Z (Real.toNNReal u) p))) :
    Real.exp (lam * trkX2_martWin ν f Z (s : ℝ) (t : ℝ) p)
      = ((Real.exp (-A t p) * trkX2_expCut g lam (ZW t p)) /
            (Real.exp (-A s p) * trkX2_expCut g lam (ZW s p))) *
          Real.exp (ν * lam ^ 2 * (∫ u in (s : ℝ)..(t : ℝ),
            carre (Z (Real.toNNReal u) p))) := by
  let IS : ℝ := ∫ u in (s : ℝ)..(t : ℝ), carre (Z (Real.toNNReal u) p)
  let If : ℝ := ∫ u in (s : ℝ)..(t : ℝ),
    VPFPChaos.Dynkin.genK ν f (Z (Real.toNNReal u) p)
      (forceC N (Z (Real.toNNReal u) p))
  have hratio : (Real.exp (-A t p) * trkX2_expCut g lam (ZW t p)) /
        (Real.exp (-A s p) * trkX2_expCut g lam (ZW s p))
      = Real.exp (-(A t p - A s p)) * Real.exp (lam * (f (Z t p) - f (Z s p))) := by
    unfold trkX2_expCut
    change (Real.exp (-A t p) * Real.exp (lam * g (ZW t p))) /
        (Real.exp (-A s p) * Real.exp (lam * g (ZW s p))) = _
    rw [show g (ZW t p) = f (Z t p) from hgt, show g (ZW s p) = f (Z s p) from hgs]
    have h1 : Real.exp (-A t p) / Real.exp (-A s p) =
        Real.exp (-(A t p - A s p)) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
      congr 1; ring
    have h2 : Real.exp (lam * f (Z t p)) / Real.exp (lam * f (Z s p)) =
        Real.exp (lam * (f (Z t p) - f (Z s p))) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
      congr 1; ring
    calc (Real.exp (-A t p) * Real.exp (lam * f (Z t p))) /
          (Real.exp (-A s p) * Real.exp (lam * f (Z s p)))
        = (Real.exp (-A t p) / Real.exp (-A s p)) *
            (Real.exp (lam * f (Z t p)) / Real.exp (lam * f (Z s p))) := by
          field_simp [Real.exp_ne_zero]
      _ = _ := by rw [h1, h2]
  rw [hratio]
  have hAdiff' : A t p - A s p = lam * If + ν * lam ^ 2 * IS := hAdiff
  rw [hAdiff']
  rw [show Real.exp (-(lam * If + ν * lam ^ 2 * IS)) *
        Real.exp (lam * (f (Z t p) - f (Z s p))) *
        Real.exp (ν * lam ^ 2 * IS)
      = Real.exp (lam * (f (Z t p) - f (Z s p) - If)) from ?_]
  · unfold trkX2_martWin
    rw [Real.toNNReal_coe, Real.toNNReal_coe]
  · rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

/-- Generic conditional MGF bound for a cutoff family on a window `[s,t]`, with
level-dependent weight paths `ZW n` agreeing with the target path `Z` on the good
event. -/
theorem trkX2_condExp_le_of_cutoffFamily
    {T C0 m κ ν : ℝ} (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {N : ℕ} {P : Measure (Config N × Noise N)} [IsProbabilityMeasure P]
    {Z : ℝ≥0 → (Config N × Noise N) → Fin N → Phase}
    {ZW : ℕ → ℝ≥0 → (Config N × Noise N) → Fin N → Phase}
    {A : ℕ → ℝ≥0 → (Config N × Noise N) → ℝ}
    (lam : ℝ) {f carre : Config N → ℝ} {Crate : ℝ}
    (hCrate0 : 0 ≤ Crate) (hcarre : ∀ z, 0 ≤ carre z ∧ carre z ≤ Crate)
    {g : ℕ → Config N → ℝ}
    (hg_cont : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n))
    (hg_cs : ∀ n, HasCompactSupport (g n))
    (hg_eq : ∀ n z, trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z →
      g n z = f z)
    {s t : ℝ≥0} (hst : s ≤ t) (htT : (t : ℝ) ≤ T)
    (hZWad : ∀ (n : ℕ) (u : ℝ≥0),
      Measurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N) u] (ZW n u))
    (hAad : ∀ (n : ℕ) (r : ℝ≥0),
      Measurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N) r] (A n r))
    (hAbdd : ∀ (n : ℕ) (r : ℝ≥0), ∃ C, ∀ p, |A n r p| ≤ C)
    (hXmeas : AEStronglyMeasurable (fun p : Config N × Noise N =>
      Real.exp (lam * trkX2_martWin ν f Z (s : ℝ) (t : ℝ) p)) P)
    {Ev : ℕ → Set (Config N × Noise N)}
    (hEv_meas : ∀ n, MeasurableSet (Ev n))
    (hEv_mono : ∀ n, Ev n ⊆ Ev (n + 1))
    (hEv_cover : ∀ᵐ p ∂P, ∃ n0, ∀ n ≥ n0, p ∈ Ev n)
    (hEv_open : ∀ n p, p ∈ Ev n → ∀ u ∈ Icc (s : ℝ) (t : ℝ),
      trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n)
        (Z (Real.toNNReal u) p))
    (hZeq : ∀ n, ∀ᵐ p ∂P, p ∈ Ev n → ∀ u ∈ Icc (s : ℝ) (t : ℝ),
      ZW n (Real.toNNReal u) p = Z (Real.toNNReal u) p)
    (hDyn : ∀ n (G : (Config N × Noise N) → ℝ),
      Measurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N) s] G →
      (∃ B, ∀ p, |G p| ≤ B) →
      ∫ p, G p * (Real.exp (-A n t p) * trkX2_expCut (g n) lam (ZW n t p)) ∂P
        = ∫ p, G p * (Real.exp (-A n s p) * trkX2_expCut (g n) lam (ZW n s p)) ∂P)
    (hAdiff : ∀ n, ∀ᵐ p ∂P, p ∈ Ev n → A n t p - A n s p =
      lam * (∫ u in (s : ℝ)..(t : ℝ),
        VPFPChaos.Dynkin.genK ν f (ZW n (Real.toNNReal u) p)
          (forceC N (ZW n (Real.toNNReal u) p)))
      + ν * lam ^ 2 * (∫ u in (s : ℝ)..(t : ℝ),
          carre (ZW n (Real.toNNReal u) p))) :
    Integrable (fun p : Config N × Noise N =>
      Real.exp (lam * trkX2_martWin ν f Z (s : ℝ) (t : ℝ) p)) P ∧
      ((P[fun p : Config N × Noise N =>
        Real.exp (lam * trkX2_martWin ν f Z (s : ℝ) (t : ℝ) p) |
        VPFPChaos.Dynkin.filt (U := Config N) (N := N) s]) ≤ᵐ[P] fun _ =>
          Real.exp (ν * lam ^ 2 * Crate * ((t : ℝ) - (s : ℝ)))) := by
  let K : ℝ := Real.exp (ν * lam ^ 2 * Crate * ((t : ℝ) - (s : ℝ)))
  have hKnn : 0 ≤ K := Real.exp_nonneg _
  let X : Config N × Noise N → ℝ := fun p =>
    Real.exp (lam * trkX2_martWin ν f Z (s : ℝ) (t : ℝ) p)
  have hXnn : 0 ≤ᵐ[P] X := ae_of_all _ fun p => Real.exp_nonneg _
  let Y : ℕ → Config N × Noise N → ℝ := fun n p =>
    Real.exp (-A n s p) * trkX2_expCut (g n) lam (ZW n s p)
  let Zp : ℕ → Config N × Noise N → ℝ := fun n p =>
    Real.exp (-A n t p) * trkX2_expCut (g n) lam (ZW n t p)
  have hψcont : ∀ n, Continuous (trkX2_expCut (g n) lam) := fun n =>
    (trkX2_expCut_contDiff (hg_cont n) lam).continuous
  have hYmeas : ∀ n, Measurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N) s]
      (Y n) := by
    intro n
    have hAmeas := hAad n s
    have hZm := hZWad n s
    have hψm : Measurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N) s]
        (fun p => trkX2_expCut (g n) lam (ZW n s p)) :=
      (hψcont n).measurable.comp hZm
    have hexpA : Measurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N) s]
        (fun p => Real.exp (-A n s p)) :=
      (Real.continuous_exp.measurable.comp hAmeas.neg)
    exact hexpA.mul hψm
  have hYpos : ∀ n p, 0 < Y n p := fun n p => by
    unfold Y trkX2_expCut
    positivity
  have hg_isC3b : ∀ n, ∃ K', VPFPChaos.Dynkin.IsC3b (g n) K' := fun n =>
    trkX2_isC3b_of_compactSupport (hg_cont n) (hg_cs n)
  let Kg : ℕ → ℝ := fun n => Classical.choose (hg_isC3b n)
  have hKg : ∀ n, VPFPChaos.Dynkin.IsC3b (g n) (Kg n) := fun n =>
    Classical.choose_spec (hg_isC3b n)
  have hexp_bdd : ∀ n z,
      |trkX2_expCut (g n) lam z| ≤ Real.exp (|lam| * |Kg n|) ∧
      |(trkX2_expCut (g n) lam z)⁻¹| ≤ Real.exp (|lam| * |Kg n|) := by
    intro n z
    have h1 := trkX2_gen_expCut_bounds (hKg n) lam z
    have h2 := trkX2_gen_expCut_inv_bounds (hKg n) lam z
    exact ⟨h1.1, h2⟩
  have hA_bdd : ∀ n r, ∃ C, 0 ≤ C ∧ ∀ p, |A n r p| ≤ C := by
    intro n r
    obtain ⟨C, hC⟩ := hAbdd n r
    exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩
  have hYbdd : ∀ n, ∃ C, ∀ p, |Y n p| ≤ C := by
    intro n
    obtain ⟨CA, hCA0, hCA⟩ := hA_bdd n s
    refine ⟨Real.exp (CA + |lam| * |Kg n|), fun p => ?_⟩
    have hAabs := hCA p
    have hYexp := (hexp_bdd n (ZW n s p)).1
    have hexpA : Real.exp (-A n s p) ≤ Real.exp CA := by
      rw [Real.exp_le_exp]
      have := (abs_le.mp hAabs).1
      linarith
    unfold Y
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-A n s p) * |trkX2_expCut (g n) lam (ZW n s p)|
        ≤ Real.exp CA * Real.exp (|lam| * |Kg n|) :=
          mul_le_mul hexpA hYexp (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (CA + |lam| * |Kg n|) := (Real.exp_add _ _).symm
  have hYinv_bdd : ∀ n, ∃ C, ∀ p, |(Y n p)⁻¹| ≤ C := by
    intro n
    obtain ⟨CA, hCA0, hCA⟩ := hA_bdd n s
    refine ⟨Real.exp (CA + |lam| * |Kg n|), fun p => ?_⟩
    have hAabs := hCA p
    have hYpos' := hYpos n p
    have h1 : Real.exp (A n s p) ≤ Real.exp CA := by
      rw [Real.exp_le_exp]
      exact (abs_le.mp hAabs).2
    have h2 := (hexp_bdd n (ZW n s p)).2
    have hval : |(Y n p)⁻¹| =
        Real.exp (A n s p) *
          |(trkX2_expCut (g n) lam (ZW n s p))⁻¹| := by
      unfold Y
      rw [mul_inv_rev, abs_mul]
      have hneg : |(Real.exp (-A n s p))⁻¹| = Real.exp (A n s p) := by
        rw [abs_inv, abs_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg]
      rw [hneg, mul_comm]
    rw [hval]
    calc Real.exp (A n s p) * |(trkX2_expCut (g n) lam (ZW n s p))⁻¹|
        ≤ Real.exp CA * Real.exp (|lam| * |Kg n|) :=
          mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (CA + |lam| * |Kg n|) := (Real.exp_add _ _).symm
  have hZpmeas : ∀ n, AEStronglyMeasurable (Zp n) P := by
    intro n
    have hAmeas : Measurable (A n t) :=
      (hAad n t).mono (VPFPChaos.Dynkin.filt_le (U := Config N) (N := N) t) le_rfl
    have hZm : Measurable (ZW n t) :=
      (hZWad n t).mono (VPFPChaos.Dynkin.filt_le (U := Config N) (N := N) t) le_rfl
    have hψm : Measurable (fun p => trkX2_expCut (g n) lam (ZW n t p)) :=
      (hψcont n).measurable.comp hZm
    have hmeas : Measurable (Zp n) :=
      (Real.continuous_exp.measurable.comp hAmeas.neg).mul hψm
    exact hmeas.aestronglyMeasurable
  have hZpnn : ∀ n, 0 ≤ᵐ[P] (Zp n) := fun n => ae_of_all _ fun p => by
    unfold Zp trkX2_expCut
    positivity
  have hZpbdd : ∀ n, ∃ C, ∀ p, |Zp n p| ≤ C := by
    intro n
    obtain ⟨CA, hCA0, hCA⟩ := hA_bdd n t
    refine ⟨Real.exp (CA + |lam| * |Kg n|), fun p => ?_⟩
    have hAabs := hCA p
    have hZexp := (hexp_bdd n (ZW n t p)).1
    have hexpA : Real.exp (-A n t p) ≤ Real.exp CA := by
      rw [Real.exp_le_exp]
      have := (abs_le.mp hAabs).1
      linarith
    unfold Zp
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-A n t p) * |trkX2_expCut (g n) lam (ZW n t p)|
        ≤ Real.exp CA * Real.exp (|lam| * |Kg n|) :=
          mul_le_mul hexpA hZexp (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (CA + |lam| * |Kg n|) := (Real.exp_add _ _).symm
  have hpoint : ∀ n, ∀ᵐ p ∂P, p ∈ Ev n → X p ≤ K * (Zp n p / Y n p) := by
    intro n
    filter_upwards [hZeq n, hAdiff n] with p hZeqp hAdiffp hp
    have hstR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    have hZs : ZW n s p = Z s p := by
      have h := hZeqp hp (s : ℝ) ⟨le_rfl, hstR⟩
      simpa using h
    have hZt : ZW n t p = Z t p := by
      have h := hZeqp hp (t : ℝ) ⟨hstR, le_rfl⟩
      simpa using h
    have hgs : g n (ZW n s p) = f (Z s p) := by
      rw [hZs]
      have hbox := hEv_open n p hp (s : ℝ) ⟨le_rfl, hstR⟩
      have hto : Real.toNNReal (s : ℝ) = s := Real.toNNReal_coe
      rw [hto] at hbox
      exact hg_eq n (Z s p) hbox
    have hgt : g n (ZW n t p) = f (Z t p) := by
      rw [hZt]
      have hbox := hEv_open n p hp (t : ℝ) ⟨hstR, le_rfl⟩
      have hto : Real.toNNReal (t : ℝ) = t := Real.toNNReal_coe
      rw [hto] at hbox
      exact hg_eq n (Z t p) hbox
    have hAdZ : A n t p - A n s p =
        lam * (∫ u in (s : ℝ)..(t : ℝ),
          VPFPChaos.Dynkin.genK ν f (Z (Real.toNNReal u) p)
            (forceC N (Z (Real.toNNReal u) p)))
        + ν * lam ^ 2 * (∫ u in (s : ℝ)..(t : ℝ),
            carre (Z (Real.toNNReal u) p)) := by
      rw [hAdiffp hp]
      have hI1 : (∫ u in (s : ℝ)..(t : ℝ),
          VPFPChaos.Dynkin.genK ν f (ZW n (Real.toNNReal u) p)
            (forceC N (ZW n (Real.toNNReal u) p)))
          = ∫ u in (s : ℝ)..(t : ℝ),
            VPFPChaos.Dynkin.genK ν f (Z (Real.toNNReal u) p)
              (forceC N (Z (Real.toNNReal u) p)) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hstR] at hu
        rw [hZeqp hp u hu]
      have hI2 : (∫ u in (s : ℝ)..(t : ℝ), carre (ZW n (Real.toNNReal u) p))
          = ∫ u in (s : ℝ)..(t : ℝ), carre (Z (Real.toNNReal u) p) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hstR] at hu
        rw [hZeqp hp u hu]
      rw [hI1, hI2]
    let IS : ℝ := ∫ u in (s : ℝ)..(t : ℝ), carre (Z (Real.toNNReal u) p)
    have hISle : IS ≤ Crate * ((t : ℝ) - (s : ℝ)) := by
      have hnn : 0 ≤ IS :=
        intervalIntegral.integral_nonneg hstR fun u _ => (hcarre _).1
      have hb : ∀ u ∈ Set.uIoc (s : ℝ) (t : ℝ),
          ‖carre (Z (Real.toNNReal u) p)‖ ≤ Crate := by
        intro u _
        rw [Real.norm_eq_abs, abs_of_nonneg (hcarre _).1]
        exact (hcarre _).2
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (s : ℝ)) (b := (t : ℝ)) (C := Crate)
        (f := fun u : ℝ => carre (Z (Real.toNNReal u) p)) hb
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hstR)] at hnorm
      simpa [IS, mul_comm] using hnorm
    have hExpLe : Real.exp (ν * lam ^ 2 * IS) ≤ K := by
      unfold K
      apply Real.exp_le_exp.mpr
      have hcoef : 0 ≤ ν * lam ^ 2 := mul_nonneg hν0 (sq_nonneg lam)
      have h1 : ν * lam ^ 2 * IS ≤ ν * lam ^ 2 * (Crate * ((t : ℝ) - (s : ℝ))) :=
        mul_le_mul_of_nonneg_left hISle hcoef
      convert h1 using 1 <;> ring
    have hid := trkX2_gen_martWin_identity (f := f) (g := g n) (ν := ν) (lam := lam)
      (Z := Z) (ZW := ZW n) (A := A n) (carre := carre) hst (p := p) hgs hgt hAdZ
    have hratio_nonneg : 0 ≤ Zp n p / Y n p :=
      div_nonneg (by unfold Zp trkX2_expCut; positivity) (le_of_lt (hYpos n p))
    calc X p = (Zp n p / Y n p) * Real.exp (ν * lam ^ 2 * IS) := by
          simpa [X, Zp, Y, IS] using hid
      _ ≤ (Zp n p / Y n p) * K := mul_le_mul_of_nonneg_left hExpLe hratio_nonneg
      _ = K * (Zp n p / Y n p) := by ring
  have hDyn' : ∀ n (h : Config N × Noise N → ℝ),
      Measurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N) s] h →
      (∃ C, ∀ ω, |h ω| ≤ C) →
      ∫ ω, h ω * Zp n ω ∂P = ∫ ω, h ω * Y n ω ∂P := by
    intro n h hh hb
    simpa [Zp, Y] using hDyn n h hh hb
  exact trkX2_condExp_le_of_localized_core
    (P := P)
    (m := VPFPChaos.Dynkin.filt (U := Config N) (N := N) s)
    (VPFPChaos.Dynkin.filt_le (U := Config N) (N := N) s)
    hXmeas hXnn hYmeas hYpos hYbdd hYinv_bdd hZpmeas hZpnn hZpbdd hDyn'
    hEv_meas hEv_mono hEv_cover hKnn hpoint

end VPFPChaos.Tracking.X2
