module

public import VPFPChaos.Tracking.Interface.H3
public import VPFPChaos.Tracking.Interface.H4
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Support library for H2--H4: passing between real `Y_k` and its `ENNReal` moment

The interfaces define `Y_k` by a real Bochner integral.  The repaired Hölder estimates
produce the corresponding lower Lebesgue integral.  For a nonnegative measurable
integrand with finite lower Lebesgue integral, the two agree.  These lemmas record
that bridge with the exact finiteness hypothesis; if the moment is infinite, the
Bochner integral is `0` by convention and no comparison is asserted.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Support

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- For a nonnegative measurable real function with finite lower Lebesgue integral,
`ENNReal.ofReal ((∫ f)^r) = (∫⁻ ofReal f)^r`. -/
lemma trkSupport_ofReal_integral_rpow_of_ne_top
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_meas : Measurable f)
    (hfin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal ((∫ x, f x ∂μ) ^ r) =
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ^ r := by
  have hfin_lt : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ⊤ := lt_top_iff_ne_top.mpr hfin
  have hint : Integrable f μ :=
    ⟨hf_meas.aestronglyMeasurable,
      (MeasureTheory.hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall hf_nn)).2 hfin_lt⟩
  have hlint : ENNReal.ofReal (∫ x, f x ∂μ) =
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall hf_nn)
  have hint_nn : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf_nn
  rw [← hlint, ← ENNReal.ofReal_rpow_of_nonneg hint_nn hr]

/-- For a nonnegative term with finite moment, `trkH3_Y` agrees with the `ENNReal`
moment used in the projection estimate. -/
lemma trkSupport_trkH3_Y_ofReal_eq
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (k : ℕ) (hk : k ≤ n) (q : ℕ) (hq : 0 < q) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t s : ℝ)
    (hmeas : Measurable fun w : Fin k → Phase =>
      (Real.exp (lam s * Interface.trkH3_Hk φ N k w) *
        Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
        Interface.trkH3_Wcal m q k w)
    (hfin : (∫⁻ w : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * Interface.trkH3_Hk φ N k w) *
        Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
        Interface.trkH3_Wcal m q k w) ∂(volume : Measure (Fin k → Phase))) ≠ ⊤) :
    ENNReal.ofReal (Interface.trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun
      fIn W Z lam t s) =
      (∫⁻ w : Fin k → Phase,
        (ENNReal.ofReal (Real.exp (lam s * Interface.trkH3_Hk φ N k w) *
          Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w)) ^ q *
          ENNReal.ofReal (Interface.trkH3_Wcal m q k w)
        ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ) := by
  let f : (Fin k → Phase) → ℝ := fun w =>
    (Real.exp (lam s * Interface.trkH3_Hk φ N k w) *
      Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
      Interface.trkH3_Wcal m q k w
  have hf_nn : ∀ w, 0 ≤ f w := by
    intro w
    have htv : 0 ≤ Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun
        fIn W Z t s w := ENNReal.toReal_nonneg
    have hW : 0 ≤ Interface.trkH3_Wcal m q k w := by
      unfold Interface.trkH3_Wcal
      exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
    exact mul_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le htv) q) hW
  have hY : Interface.trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun
      fIn W Z lam t s = (∫ w, f w) ^ (1 / (q : ℝ) : ℝ) := rfl
  have hcongr : (∫⁻ w : Fin k → Phase, ENNReal.ofReal (f w)
        ∂(volume : Measure (Fin k → Phase))) =
      (∫⁻ w : Fin k → Phase,
        (ENNReal.ofReal (Real.exp (lam s * Interface.trkH3_Hk φ N k w) *
          Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w)) ^ q *
          ENNReal.ofReal (Interface.trkH3_Wcal m q k w)
        ∂(volume : Measure (Fin k → Phase))) := by
    refine lintegral_congr fun w => ?_
    have hE : 0 ≤ Real.exp (lam s * Interface.trkH3_Hk φ N k w) *
        Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w :=
      mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
    have hW : 0 ≤ Interface.trkH3_Wcal m q k w := by
      unfold Interface.trkH3_Wcal
      exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
    simp only [f]
    rw [← ENNReal.ofReal_pow hE]
    rw [← ENNReal.ofReal_mul (pow_nonneg hE q)]
  have hfin' : (∫⁻ w : Fin k → Phase, ENNReal.ofReal (f w)
      ∂(volume : Measure (Fin k → Phase))) ≠ ⊤ := by
    simpa only [f] using hfin
  rw [hY]
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h := trkSupport_ofReal_integral_rpow_of_ne_top hf_nn hmeas hfin'
    (r := 1 / (q : ℝ)) (by positivity)
  rw [h, hcongr]

/-- For a nonnegative term with finite moment, `trkH4_Y` agrees with the `ENNReal`
moment used in the projection estimate. -/
lemma trkSupport_trkH4_Y_ofReal_eq
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (k : ℕ) (hk : k ≤ n) (q : ℕ) (hq : 0 < q) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t s : ℝ)
    (hmeas : Measurable fun w : Fin k → Phase =>
      (Real.exp (lam s * Interface.trkH4_Hk φ N k w) *
        Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
        Interface.trkH4_Wcal m q k w)
    (hfin : (∫⁻ w : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * Interface.trkH4_Hk φ N k w) *
        Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
        Interface.trkH4_Wcal m q k w) ∂(volume : Measure (Fin k → Phase))) ≠ ⊤) :
    ENNReal.ofReal (Interface.trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun
      fIn W Z lam t s) =
      (∫⁻ w : Fin k → Phase,
        (ENNReal.ofReal (Real.exp (lam s * Interface.trkH4_Hk φ N k w) *
          Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w)) ^ q *
          ENNReal.ofReal (Interface.trkH4_Wcal m q k w)
        ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ) := by
  let f : (Fin k → Phase) → ℝ := fun w =>
    (Real.exp (lam s * Interface.trkH4_Hk φ N k w) *
      Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
      Interface.trkH4_Wcal m q k w
  have hf_nn : ∀ w, 0 ≤ f w := by
    intro w
    have htv : 0 ≤ Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun
        fIn W Z t s w := ENNReal.toReal_nonneg
    have hW : 0 ≤ Interface.trkH4_Wcal m q k w := by
      unfold Interface.trkH4_Wcal
      exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
    exact mul_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le htv) q) hW
  have hY : Interface.trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun
      fIn W Z lam t s = (∫ w, f w) ^ (1 / (q : ℝ) : ℝ) := rfl
  have hcongr : (∫⁻ w : Fin k → Phase, ENNReal.ofReal (f w)
        ∂(volume : Measure (Fin k → Phase))) =
      (∫⁻ w : Fin k → Phase,
        (ENNReal.ofReal (Real.exp (lam s * Interface.trkH4_Hk φ N k w) *
          Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w)) ^ q *
          ENNReal.ofReal (Interface.trkH4_Wcal m q k w)
        ∂(volume : Measure (Fin k → Phase))) := by
    refine lintegral_congr fun w => ?_
    have hE : 0 ≤ Real.exp (lam s * Interface.trkH4_Hk φ N k w) *
        Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w :=
      mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
    have hW : 0 ≤ Interface.trkH4_Wcal m q k w := by
      unfold Interface.trkH4_Wcal
      exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
    simp only [f]
    rw [← ENNReal.ofReal_pow hE]
    rw [← ENNReal.ofReal_mul (pow_nonneg hE q)]
  have hfin' : (∫⁻ w : Fin k → Phase, ENNReal.ofReal (f w)
      ∂(volume : Measure (Fin k → Phase))) ≠ ⊤ := by
    simpa only [f] using hfin
  rw [hY]
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h := trkSupport_ofReal_integral_rpow_of_ne_top hf_nn hmeas hfin'
    (r := 1 / (q : ℝ)) (by positivity)
  rw [h, hcongr]

/-- If the lower Lebesgue integral of a nonnegative real function is infinite, its
Bochner integral is zero (Lean's default value for a non-integrable function). -/
lemma trkSupport_integral_eq_zero_of_lintegral_eq_top
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x)
    (hfin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ⊤) :
    ∫ x, f x ∂μ = 0 := by
  have hnot : ¬ Integrable f μ := by
    intro hint
    have hlt : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ⊤ :=
      (MeasureTheory.hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall hf_nn)).mp hint.hasFiniteIntegral
    rw [hfin] at hlt
    exact lt_irrefl _ hlt
  exact MeasureTheory.integral_undef hnot

/-- If the weighted `Y` moment is infinite, `trkH3_Y` is zero. -/
lemma trkSupport_trkH3_Y_eq_zero_of_lintegral_eq_top
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (k : ℕ) (hk : k ≤ n) (q : ℕ) (hq : 0 < q) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t s : ℝ)
    (_hmeas : Measurable fun w : Fin k → Phase =>
      (Real.exp (lam s * Interface.trkH3_Hk φ N k w) *
        Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
        Interface.trkH3_Wcal m q k w)
    (htop : (∫⁻ w : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * Interface.trkH3_Hk φ N k w) *
        Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
        Interface.trkH3_Wcal m q k w) ∂(volume : Measure (Fin k → Phase))) = ⊤) :
    Interface.trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s = 0 := by
  let f : (Fin k → Phase) → ℝ := fun w =>
    (Real.exp (lam s * Interface.trkH3_Hk φ N k w) *
      Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
      Interface.trkH3_Wcal m q k w
  have hf_nn : ∀ w, 0 ≤ f w := by
    intro w
    have htv : 0 ≤ Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun
        fIn W Z t s w := ENNReal.toReal_nonneg
    have hW : 0 ≤ Interface.trkH3_Wcal m q k w := by
      unfold Interface.trkH3_Wcal
      exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
    exact mul_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le htv) q) hW
  have htop' : (∫⁻ w : Fin k → Phase, ENNReal.ofReal (f w)
      ∂(volume : Measure (Fin k → Phase))) = ⊤ := by
    simpa only [f] using htop
  have hint0 : ∫ w : Fin k → Phase, f w = 0 :=
    trkSupport_integral_eq_zero_of_lintegral_eq_top hf_nn htop'
  have hY : Interface.trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun
      fIn W Z lam t s = (∫ w, f w) ^ (1 / (q : ℝ) : ℝ) := rfl
  rw [hY, hint0]
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  exact Real.zero_rpow (by positivity : (1 / (q : ℝ) : ℝ) ≠ 0)

/-- If the weighted `Y` moment is infinite, `trkH4_Y` is zero. -/
lemma trkSupport_trkH4_Y_eq_zero_of_lintegral_eq_top
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (k : ℕ) (hk : k ≤ n) (q : ℕ) (hq : 0 < q) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t s : ℝ)
    (_hmeas : Measurable fun w : Fin k → Phase =>
      (Real.exp (lam s * Interface.trkH4_Hk φ N k w) *
        Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
        Interface.trkH4_Wcal m q k w)
    (htop : (∫⁻ w : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * Interface.trkH4_Hk φ N k w) *
        Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
        Interface.trkH4_Wcal m q k w) ∂(volume : Measure (Fin k → Phase))) = ⊤) :
    Interface.trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s = 0 := by
  let f : (Fin k → Phase) → ℝ := fun w =>
    (Real.exp (lam s * Interface.trkH4_Hk φ N k w) *
      Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
      Interface.trkH4_Wcal m q k w
  have hf_nn : ∀ w, 0 ≤ f w := by
    intro w
    have htv : 0 ≤ Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun
        fIn W Z t s w := ENNReal.toReal_nonneg
    have hW : 0 ≤ Interface.trkH4_Wcal m q k w := by
      unfold Interface.trkH4_Wcal
      exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
    exact mul_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le htv) q) hW
  have htop' : (∫⁻ w : Fin k → Phase, ENNReal.ofReal (f w)
      ∂(volume : Measure (Fin k → Phase))) = ⊤ := by
    simpa only [f] using htop
  have hint0 : ∫ w : Fin k → Phase, f w = 0 :=
    trkSupport_integral_eq_zero_of_lintegral_eq_top hf_nn htop'
  have hY : Interface.trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun
      fIn W Z lam t s = (∫ w, f w) ^ (1 / (q : ℝ) : ℝ) := rfl
  rw [hY, hint0]
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  exact Real.zero_rpow (by positivity : (1 / (q : ℝ) : ℝ) ≠ 0)

/-- `trkH3_Y` is nonnegative. -/
lemma trkSupport_trkH3_Y_nonneg
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (k : ℕ) (hk : k ≤ n) (q : ℕ) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t s : ℝ) :
    0 ≤ Interface.trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s := by
  unfold Interface.trkH3_Y
  refine Real.rpow_nonneg ?_ _
  refine integral_nonneg fun z => ?_
  have hhd : 0 ≤ Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun
      fIn W Z t s z := ENNReal.toReal_nonneg
  have hW : 0 ≤ Interface.trkH3_Wcal m q k z := by
    unfold Interface.trkH3_Wcal
    exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
  exact mul_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le hhd) q) hW

/-- `trkH4_Y` is nonnegative. -/
lemma trkSupport_trkH4_Y_nonneg
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (k : ℕ) (hk : k ≤ n) (q : ℕ) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t s : ℝ) :
    0 ≤ Interface.trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s := by
  unfold Interface.trkH4_Y
  refine Real.rpow_nonneg ?_ _
  refine integral_nonneg fun z => ?_
  have hhd : 0 ≤ Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun
      fIn W Z t s z := ENNReal.toReal_nonneg
  have hW : 0 ≤ Interface.trkH4_Wcal m q k z := by
    unfold Interface.trkH4_Wcal
    exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
  exact mul_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le hhd) q) hW

/-- If the weighted `Y` moment vanishes, then `trkH3_Y` vanishes. -/
lemma trkSupport_trkH3_Y_eq_zero_of_lintegral_eq_zero
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (k : ℕ) (hk : k ≤ n) (q : ℕ) (hq : 0 < q) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t s : ℝ)
    (hmeas : Measurable fun w : Fin k → Phase =>
      (Real.exp (lam s * Interface.trkH3_Hk φ N k w) *
        Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
        Interface.trkH3_Wcal m q k w)
    (hzero : (∫⁻ w : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * Interface.trkH3_Hk φ N k w) *
        Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
        Interface.trkH3_Wcal m q k w) ∂(volume : Measure (Fin k → Phase))) = 0) :
    Interface.trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s = 0 := by
  let f : (Fin k → Phase) → ℝ := fun w =>
    (Real.exp (lam s * Interface.trkH3_Hk φ N k w) *
      Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
      Interface.trkH3_Wcal m q k w
  have hcongr : (∫⁻ w : Fin k → Phase, ENNReal.ofReal (f w)
        ∂(volume : Measure (Fin k → Phase))) =
      (∫⁻ w : Fin k → Phase,
        (ENNReal.ofReal (Real.exp (lam s * Interface.trkH3_Hk φ N k w) *
          Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w)) ^ q *
          ENNReal.ofReal (Interface.trkH3_Wcal m q k w)
        ∂(volume : Measure (Fin k → Phase))) := by
    refine lintegral_congr fun w => ?_
    have hE : 0 ≤ Real.exp (lam s * Interface.trkH3_Hk φ N k w) *
        Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w :=
      mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
    have hW : 0 ≤ Interface.trkH3_Wcal m q k w := by
      unfold Interface.trkH3_Wcal
      exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
    simp only [f]
    rw [← ENNReal.ofReal_pow hE]
    rw [← ENNReal.ofReal_mul (pow_nonneg hE q)]
  have hzero' : (∫⁻ w : Fin k → Phase,
      (ENNReal.ofReal (Real.exp (lam s * Interface.trkH3_Hk φ N k w) *
        Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w)) ^ q *
        ENNReal.ofReal (Interface.trkH3_Wcal m q k w)
      ∂(volume : Measure (Fin k → Phase))) = 0 := by
    rw [← hcongr]
    simpa only [f] using hzero
  have hne_orig : (∫⁻ w : Fin k → Phase, ENNReal.ofReal (f w)
      ∂(volume : Measure (Fin k → Phase))) ≠ ⊤ := by
    rw [show (∫⁻ w : Fin k → Phase, ENNReal.ofReal (f w)
        ∂(volume : Measure (Fin k → Phase))) = 0 from by
      rw [hcongr]; exact hzero']
    simp
  have h := trkSupport_trkH3_Y_ofReal_eq φ m N b M0 T E k hk q hq α u Gfun
    mfun fIn W Z lam t s hmeas hne_orig
  rw [hzero'] at h
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / (q : ℝ))] at h
  have hYnn := trkSupport_trkH3_Y_nonneg φ m N b M0 T E k hk q α u Gfun mfun
    fIn W Z lam t s
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp h) hYnn

/-- If the weighted `Y` moment vanishes, then `trkH4_Y` vanishes. -/
lemma trkSupport_trkH4_Y_eq_zero_of_lintegral_eq_zero
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (k : ℕ) (hk : k ≤ n) (q : ℕ) (hq : 0 < q) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t s : ℝ)
    (hmeas : Measurable fun w : Fin k → Phase =>
      (Real.exp (lam s * Interface.trkH4_Hk φ N k w) *
        Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
        Interface.trkH4_Wcal m q k w)
    (hzero : (∫⁻ w : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * Interface.trkH4_Hk φ N k w) *
        Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
        Interface.trkH4_Wcal m q k w) ∂(volume : Measure (Fin k → Phase))) = 0) :
    Interface.trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s = 0 := by
  let f : (Fin k → Phase) → ℝ := fun w =>
    (Real.exp (lam s * Interface.trkH4_Hk φ N k w) *
      Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
      Interface.trkH4_Wcal m q k w
  have hcongr : (∫⁻ w : Fin k → Phase, ENNReal.ofReal (f w)
        ∂(volume : Measure (Fin k → Phase))) =
      (∫⁻ w : Fin k → Phase,
        (ENNReal.ofReal (Real.exp (lam s * Interface.trkH4_Hk φ N k w) *
          Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w)) ^ q *
          ENNReal.ofReal (Interface.trkH4_Wcal m q k w)
        ∂(volume : Measure (Fin k → Phase))) := by
    refine lintegral_congr fun w => ?_
    have hE : 0 ≤ Real.exp (lam s * Interface.trkH4_Hk φ N k w) *
        Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w :=
      mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
    have hW : 0 ≤ Interface.trkH4_Wcal m q k w := by
      unfold Interface.trkH4_Wcal
      exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
    simp only [f]
    rw [← ENNReal.ofReal_pow hE]
    rw [← ENNReal.ofReal_mul (pow_nonneg hE q)]
  have hzero' : (∫⁻ w : Fin k → Phase,
      (ENNReal.ofReal (Real.exp (lam s * Interface.trkH4_Hk φ N k w) *
        Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w)) ^ q *
        ENNReal.ofReal (Interface.trkH4_Wcal m q k w)
      ∂(volume : Measure (Fin k → Phase))) = 0 := by
    rw [← hcongr]
    simpa only [f] using hzero
  have hne_orig : (∫⁻ w : Fin k → Phase, ENNReal.ofReal (f w)
      ∂(volume : Measure (Fin k → Phase))) ≠ ⊤ := by
    rw [show (∫⁻ w : Fin k → Phase, ENNReal.ofReal (f w)
        ∂(volume : Measure (Fin k → Phase))) = 0 from by
      rw [hcongr]; exact hzero']
    simp
  have h := trkSupport_trkH4_Y_ofReal_eq φ m N b M0 T E k hk q hq α u Gfun
    mfun fIn W Z lam t s hmeas hne_orig
  rw [hzero'] at h
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / (q : ℝ))] at h
  have hYnn := trkSupport_trkH4_Y_nonneg φ m N b M0 T E k hk q α u Gfun mfun
    fIn W Z lam t s
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp h) hYnn

end VPFPChaos.Tracking.Support
