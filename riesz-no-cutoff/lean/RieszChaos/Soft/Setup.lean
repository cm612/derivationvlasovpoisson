module

public import RieszChaos.Setting.Prelude
public import RieszChaos.Setting.Profile
public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Linearised
public import RieszChaos.ProofsB.RegularisedFlowAux
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Regularised Coulomb setup for `theo:soft` (B19, TeX 2986–3018)

This module records the regularised Coulomb setup used in Section 8 of
`Coulomb-subcritical-rev1.tex` (TeX 2986–3018):

* the scale `d_N = N^{-σ}` and `ℓ_N = log(1/d_N) = σ log N` of TeX 2992–2993;
* the kernel `K^d = K (1 - χ(|·|/d))` (the existing `regularisedKernel 2`
  of `RieszChaos.Setting.Prelude`, TeX 2992);
* a classical Vlasov solution predicate for an arbitrary kernel, used for
  both the limiting Coulomb profile `f_s` and the regularised profiles
  `f_s^{d_N}`;
* the regularity package of TeX 2986–2991: positivity, smoothness, uniform
  rapid decay through phase order two, and uniformly bounded Lipschitz
  fields and velocity scores (uniform in `N` for the regularised family so
  that the time `T` of `theo:soft` can be chosen before `N → ∞`), together
  with the explicit shared constants `SoftBounds` and bounded profile
  predicates used by `SoftSetup`;
* a global smooth particle-flow predicate for the regularised force and its
  existence node.

All definitions are total.  The scale lemmas below record explicitly the
degenerate values at `N = 0` (`d_0 = 0`, `ℓ_0 = 0` under `σ > 0`) and
`N = 1` (`d_1 = 1`, `ℓ_1 = 0`); the theorem works along `N → ∞`.
-/

@[expose] public section

open MeasureTheory

namespace RieszChaos

/-! ## Scales `d_N = N^{-σ}` and `ℓ_N = log (1/d_N)` (TeX 2992–2993) -/

/-- The time interval `[0,T]` used in Theorem 19 (TeX 3020–3039). -/
abbrev softTimeInterval (T : ℝ) : Set ℝ := Set.Icc 0 T

/-- The scale `d_N := N^{-σ}` of TeX 2992, total in `N` and `σ`.  At `N = 0`
and `σ > 0` Lean's real power convention gives `d_0 = 0`; at `N = 1` it gives
`d_1 = 1`. -/
noncomputable def softCutoffScale (σ : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ (-σ)

/-- The logarithmic parameter `ℓ_N := log(1/d_N)` of TeX 2993. -/
noncomputable def softLogScale (σ : ℝ) (N : ℕ) : ℝ :=
  Real.log (1 / softCutoffScale σ N)

lemma softTimeInterval_eq_Icc (T : ℝ) : softTimeInterval T = Set.Icc 0 T := rfl

@[simp] lemma mem_softTimeInterval {T t : ℝ} :
    t ∈ softTimeInterval T ↔ 0 ≤ t ∧ t ≤ T := Iff.rfl

lemma softCutoffScale_pos {σ : ℝ} {N : ℕ} (hN : 0 < N) :
    0 < softCutoffScale σ N := by
  unfold softCutoffScale
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _

/-- The scale `d_N = N^{-σ}` is nonnegative for every `N` and every `σ`. -/
lemma softCutoffScale_nonneg (σ : ℝ) (N : ℕ) :
    0 ≤ softCutoffScale σ N := by
  unfold softCutoffScale
  exact Real.rpow_nonneg (Nat.cast_nonneg N) _

/-- At `N = 0` and `σ > 0`, the scale is `d_0 = 0`. -/
lemma softCutoffScale_zero {σ : ℝ} (hσ : 0 < σ) :
    softCutoffScale σ 0 = 0 := by
  unfold softCutoffScale
  simp only [Nat.cast_zero]
  exact Real.zero_rpow (by linarith)

/-- At `N = 1`, the scale is `d_1 = 1` for every `σ`. -/
@[simp] lemma softCutoffScale_one (σ : ℝ) :
    softCutoffScale σ 1 = 1 := by
  unfold softCutoffScale
  simp [Real.one_rpow]

lemma softCutoffScale_lt_one {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : 1 < N) :
    softCutoffScale σ N < 1 := by
  unfold softCutoffScale
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hN) (by linarith)

lemma softCutoffScale_mem_Ioo {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : 1 < N) :
    softCutoffScale σ N ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨softCutoffScale_pos (by omega), softCutoffScale_lt_one hσ hN⟩

/-- For `N ≥ 1`, `ℓ_N = σ log N`. -/
lemma softLogScale_eq_mul_log {σ : ℝ} {N : ℕ} (hN : 0 < N) :
    softLogScale σ N = σ * Real.log (N : ℝ) := by
  unfold softLogScale softCutoffScale
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : 1 / ((N : ℝ) ^ (-σ)) = (N : ℝ) ^ σ := by
    rw [one_div, Real.rpow_neg hNpos.le σ, inv_inv]
  rw [h1, Real.log_rpow hNpos]

/-- At `N = 0` and `σ > 0`, `ℓ_0 = 0`. -/
lemma softLogScale_zero {σ : ℝ} (hσ : 0 < σ) :
    softLogScale σ 0 = 0 := by
  unfold softLogScale
  rw [softCutoffScale_zero hσ]
  simp

/-- At `N = 1`, `ℓ_1 = 0` for every `σ`. -/
@[simp] lemma softLogScale_one (σ : ℝ) :
    softLogScale σ 1 = 0 := by
  unfold softLogScale
  simp [softCutoffScale_one]

/-- For `N ≥ 2` and `σ > 0`, `ℓ_N > 0`. -/
lemma softLogScale_pos {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : 1 < N) :
    0 < softLogScale σ N := by
  rw [softLogScale_eq_mul_log (by omega)]
  exact mul_pos hσ (Real.log_pos (by exact_mod_cast hN))

/-- For `N ≥ 2` and `σ > 0`, `1 / d_N = N^σ > 1`. -/
lemma one_div_softCutoffScale_gt_one {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : 1 < N) :
    1 < 1 / softCutoffScale σ N := by
  have hd := softCutoffScale_mem_Ioo hσ hN
  rw [one_div, one_lt_inv_iff₀]
  exact ⟨hd.1, hd.2⟩

/-- For `N ≥ 2` and `σ > 0`, `0 < ℓ_N` and `d_N = exp(-ℓ_N)`. -/
lemma softCutoffScale_eq_exp_neg_logScale {σ : ℝ} {N : ℕ} (hN : 1 < N) :
    softCutoffScale σ N = Real.exp (- softLogScale σ N) := by
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  have hlog : Real.log (1 / softCutoffScale σ N) = -(Real.log (softCutoffScale σ N)) := by
    rw [one_div, Real.log_inv]
  rw [softLogScale, hlog, neg_neg, Real.exp_log hd]

/-! ## Vlasov solutions for a general force kernel -/

/-- The convolution field `E_t(x) = ∫ ρ_t(y) K(x - y) dy` associated with a
force kernel `K : Pos → Pos`.  For `K = rieszKernel α` this is `rieszField α`
of `RieszChaos.Setting.Profile`; for `K = regularisedKernel α χ d` it is the
regularised field `E_t^d` used in Section 8. -/
noncomputable def kernelRieszField (K : Pos → Pos) (f : ℝ → Phase → ℝ)
    (t : ℝ) (x : Pos) : Pos :=
  ∫ y : Pos, spatialDensity f t y • K (x - y)

/-- Classical Vlasov solution on `[0,T]` for the force kernel `K`, in the
same `fderivWithin` convention as `IsClassicalVlasovOnInterval` of
`RieszChaos.Setting.Profile` (TeX 88–92, 2986–2991). -/
structure IsClassicalVlasovWithKernelOnInterval (K : Pos → Pos) (T : ℝ)
    (f : ℝ → Phase → ℝ) : Prop where
  /-- Joint `C¹` regularity in `(t, z)` on `[0,T] × Phase`. -/
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2)
    ((softTimeInterval T) ×ˢ (Set.univ : Set Phase))
  /-- Phase integrability of `f_t` on `[0,T]`. -/
  integrable : ∀ t ∈ softTimeInterval T, Integrable (f t)
  /-- Integrability of each velocity slice. -/
  spatialDensity_integrable : ∀ t ∈ softTimeInterval T, ∀ x : Pos,
    Integrable (fun v : Pos => f t (x, v))
  /-- Integrability of the convolution defining the field. -/
  field_integrable : ∀ t ∈ softTimeInterval T, ∀ x : Pos,
    Integrable (fun y : Pos => spatialDensity f t y • K (x - y))
  /-- The Vlasov equation `∂_t f + v·∇_x f + E_t·∇_v f = 0` on `[0,T]`. -/
  equation : ∀ t ∈ softTimeInterval T, ∀ z : Phase,
    fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
      ((softTimeInterval T) ×ˢ (Set.univ : Set Phase)) (t, z)
      (1, (velocity z, kernelRieszField K f t (position z))) = 0

/-! ## Uniform regularity and bounded Lipschitz packages (TeX 2986–2991) -/

/-- Smoothness in the phase variable, joint `C¹` regularity in time and phase,
and uniform rapid decay through phase derivative order two (TeX 2896–2991).
`iteratedFDeriv ℝ j (g t) z` controls all multiindex derivatives of order
`j`; `j = 0` is the value itself. -/
structure SoftRegularity (T : ℝ) (g : ℝ → Phase → ℝ) : Prop where
  joint_contDiff : ContDiffOn ℝ 1 (fun p : ℝ × Phase => g p.1 p.2)
    ((softTimeInterval T) ×ˢ (Set.univ : Set Phase))
  slice_contDiff : ∀ t ∈ softTimeInterval T,
    ContDiff ℝ (⊤ : ℕ∞) (g t)
  rapid_decay : ∀ j : ℕ, j ≤ 2 → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ softTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k * ‖iteratedFDeriv ℝ j (g t) z‖ ≤ C

/-- Uniform-in-`N` version of `SoftRegularity` for the regularised profile
family `fd N`.  The constants are independent of `N`, matching the
"uniform rapid decay" assumption of TeX 2988–2989 so that `T` in
`theo:soft` is independent of `N`. -/
structure SoftUniformRegularity (T : ℝ) (g : ℕ → ℝ → Phase → ℝ) : Prop where
  joint_contDiff : ∀ N, ContDiffOn ℝ 1 (fun p : ℝ × Phase => g N p.1 p.2)
    ((softTimeInterval T) ×ˢ (Set.univ : Set Phase))
  slice_contDiff : ∀ N, ∀ t ∈ softTimeInterval T,
    ContDiff ℝ (⊤ : ℕ∞) (g N t)
  rapid_decay : ∀ j : ℕ, j ≤ 2 → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ N, ∀ t ∈ softTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k * ‖iteratedFDeriv ℝ j (g N t) z‖ ≤ C

/-- Uniform boundedness and Lipschitz continuity in the phase variable on
`[0,T]` (TeX 111–112 and 2988–2991), with respect to `phaseDist`. -/
structure SoftBoundedLipschitz (T : ℝ) (g : ℝ → Phase → Pos) : Prop where
  bounded : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ softTimeInterval T, ∀ z : Phase, ‖g t z‖ ≤ C
  lipschitz : ∃ L : ℝ, 0 ≤ L ∧
    ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
      ‖g t z - g t z'‖ ≤ L * phaseDist z z'

/-- Uniform-in-`N` version of `SoftBoundedLipschitz`. -/
structure SoftUniformBoundedLipschitz (T : ℝ) (g : ℕ → ℝ → Phase → Pos) : Prop where
  bounded : ∃ C : ℝ, 0 ≤ C ∧
    ∀ N, ∀ t ∈ softTimeInterval T, ∀ z : Phase, ‖g N t z‖ ≤ C
  lipschitz : ∃ L : ℝ, 0 ≤ L ∧
    ∀ N, ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
      ‖g N t z - g N t z'‖ ≤ L * phaseDist z z'

/-- Explicit numerical profile bounds of Theorem 19 (TeX 2986–2991), shared
by the limiting Coulomb profile `f` and the regularised family `f^{d_N}`.

* `decay j k` is the constant in the rapid-decay estimate of phase
  derivative order `j` against `⟨z⟩^k` (used for `j ≤ 2`);
* `field_bound`, `field_lipschitz` bound the Coulomb / regularised field
  and its phase Lipschitz constant on `[0,T0]`;
* `score_bound`, `score_lipschitz` bound the velocity score
  `ψ = ∇_v log f` and its phase Lipschitz constant on `[0,T0]`.

These are the only numerical constants on which the time `T` of
`theorem_soft` may depend, besides `σ`, `T0`, `χ` and the profile laws. -/
structure SoftBounds where
  decay : ℕ → ℕ → ℝ
  decay_nonneg : ∀ j k : ℕ, 0 ≤ decay j k
  field_bound : ℝ
  field_bound_nonneg : 0 ≤ field_bound
  field_lipschitz : ℝ
  field_lipschitz_nonneg : 0 ≤ field_lipschitz
  score_bound : ℝ
  score_bound_nonneg : 0 ≤ score_bound
  score_lipschitz : ℝ
  score_lipschitz_nonneg : 0 ≤ score_lipschitz

/-- The all-zero numerical bounds, showing that `SoftBounds` is inhabited. -/
def SoftBounds.zero : SoftBounds where
  decay := fun _ _ => 0
  decay_nonneg := fun _ _ => le_rfl
  field_bound := 0
  field_bound_nonneg := le_rfl
  field_lipschitz := 0
  field_lipschitz_nonneg := le_rfl
  score_bound := 0
  score_bound_nonneg := le_rfl
  score_lipschitz := 0
  score_lipschitz_nonneg := le_rfl

/-- The limiting Coulomb profile `f_s` of TeX 2986–2991: positive, initial
probability density, classical Vlasov solution for `K = K^2` on `[0,T0]`,
smooth with uniform rapid decay through phase order two, and with uniformly
bounded Lipschitz Coulomb field and velocity score.

SOURCE-FIDELITY NOTE FOR CHIEF REVIEW: TeX 2995–2996 states only that the
two Vlasov solutions share a *positive initial datum*; the field `positive`
below assumes `f t z > 0` for all `t ∈ [0,T0]` and all `z`.  Positivity at
later times is preserved by the Vlasov transport under the smooth flow
assumptions, but that preservation argument is not yet formalized in Lean,
so this is deliberately flagged as a stronger all-time hypothesis and not
silently treated as literal initial-data positivity. -/
structure SoftProfileCoulomb (T0 : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  positive : ∀ t ∈ softTimeInterval T0, ∀ z : Phase, 0 < f t z
  initial_mass_one : (∫ z : Phase, f 0 z ∂(volume : Measure Phase)) = 1
  classical : IsClassicalVlasovWithKernelOnInterval (rieszKernel 2) T0 f
  regularity : SoftRegularity T0 f
  field_boundedLipschitz : SoftBoundedLipschitz T0
    (fun t z => kernelRieszField (rieszKernel 2) f t (position z))
  score_boundedLipschitz : SoftBoundedLipschitz T0 (velocityScore f)

/-- The limiting Coulomb profile together with the explicit constants of
`SoftBounds`.  The inherited fields are the same profile laws as in
`SoftProfileCoulomb`; the additional fields state that the decay constants
and the field/score bounds and Lipschitz constants are bounded by `B`. -/
structure SoftProfileCoulombBounded (T0 : ℝ) (B : SoftBounds)
    (f : ℝ → Phase → ℝ) : Prop extends SoftProfileCoulomb T0 f where
  decay_bound : ∀ j : ℕ, j ≤ 2 → ∀ k : ℕ, ∀ t ∈ softTimeInterval T0,
    ∀ z : Phase,
      japaneseBracket z ^ k * ‖iteratedFDeriv ℝ j (f t) z‖ ≤ B.decay j k
  field_bound : ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
    ‖kernelRieszField (rieszKernel 2) f t (position z)‖ ≤ B.field_bound
  field_lipschitz : ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
    ‖kernelRieszField (rieszKernel 2) f t (position z) -
      kernelRieszField (rieszKernel 2) f t (position z')‖ ≤
        B.field_lipschitz * phaseDist z z'
  score_bound : ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
    ‖velocityScore f t z‖ ≤ B.score_bound
  score_lipschitz : ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
    ‖velocityScore f t z - velocityScore f t z'‖ ≤
      B.score_lipschitz * phaseDist z z'

/-- The regularised field `E_t^{d_N}(x)` for the family of profiles `fd`. -/
noncomputable def softRegularisedFieldFamily (σ : ℝ) (χ : ℝ → ℝ)
    (fd : ℕ → ℝ → Phase → ℝ) (N : ℕ) (t : ℝ) (z : Phase) : Pos :=
  regularisedRieszField 2 χ (softCutoffScale σ N) (fd N) t (position z)

/-- The regularised family `f_s^{d_N}` of TeX 2986–2991, uniformly in `N`.

SOURCE-FIDELITY NOTE FOR CHIEF REVIEW: as for `SoftProfileCoulomb`, the
field `positive` assumes positivity for all `t ∈ [0,T0]`, whereas TeX
2995–2996 states positivity only at the initial datum.  This is recorded as
a stronger all-time positivity hypothesis pending a transport-positivity
formalization. -/
structure SoftRegularisedFamily (σ : ℝ) (T0 : ℝ) (χ : ℝ → ℝ)
    (fd : ℕ → ℝ → Phase → ℝ) : Prop where
  positive : ∀ N, ∀ t ∈ softTimeInterval T0, ∀ z : Phase, 0 < fd N t z
  classical : ∀ N, IsClassicalVlasovWithKernelOnInterval
    (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N)
  regularity : SoftUniformRegularity T0 fd
  field_boundedLipschitz : SoftUniformBoundedLipschitz T0
    (softRegularisedFieldFamily σ χ fd)
  score_boundedLipschitz : SoftUniformBoundedLipschitz T0
    (fun N => velocityScore (fd N))

/-- The regularised family together with the shared constants of
`SoftBounds`, uniform in the regularisation parameter `N`. -/
structure SoftRegularisedFamilyBounded (σ T0 : ℝ) (χ : ℝ → ℝ)
    (B : SoftBounds) (fd : ℕ → ℝ → Phase → ℝ) : Prop
    extends SoftRegularisedFamily σ T0 χ fd where
  decay_bound : ∀ j : ℕ, j ≤ 2 → ∀ k : ℕ, ∀ N : ℕ,
    ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      japaneseBracket z ^ k * ‖iteratedFDeriv ℝ j (fd N t) z‖ ≤ B.decay j k
  field_bound : ∀ N : ℕ, ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
    ‖softRegularisedFieldFamily σ χ fd N t z‖ ≤ B.field_bound
  field_lipschitz : ∀ N : ℕ, ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
    ‖softRegularisedFieldFamily σ χ fd N t z -
      softRegularisedFieldFamily σ χ fd N t z'‖ ≤
        B.field_lipschitz * phaseDist z z'
  score_bound : ∀ N : ℕ, ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
    ‖velocityScore (fd N) t z‖ ≤ B.score_bound
  score_lipschitz : ∀ N : ℕ, ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
    ‖velocityScore (fd N) t z - velocityScore (fd N) t z'‖ ≤
      B.score_lipschitz * phaseDist z z'

/-- Full hypothesis package of `theo:soft` from TeX 2986–3018: a smooth
cutoff `χ`, `0 < σ < 1/3`, a common positivity interval `[0,T0]`, explicit
profile bounds `B`, a limiting Coulomb profile and a regularised family
with the same initial datum and constants bounded by `B`. -/
structure SoftSetup (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds)
    (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ) : Prop where
  hσ0 : 0 < σ
  hσ : σ < 1 / 3
  hT0 : 0 < T0
  cutoff : SmoothCutoff χ
  limiting : SoftProfileCoulombBounded T0 B f
  regularised : SoftRegularisedFamilyBounded σ T0 χ B fd
  same_initial : ∀ N, fd N 0 = f 0

/-- Forget the explicit constants `B`: the limiting profile of a `SoftSetup`
satisfies the original `SoftProfileCoulomb` predicate. -/
lemma SoftSetup.limitingLegacy {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) : SoftProfileCoulomb T0 f :=
  h.limiting.toSoftProfileCoulomb

/-- Forget the explicit constants `B`: the regularised family of a
`SoftSetup` satisfies the original `SoftRegularisedFamily` predicate. -/
lemma SoftSetup.regularisedLegacy {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) :
    SoftRegularisedFamily σ T0 χ fd :=
  h.regularised.toSoftRegularisedFamily

/-- Repackaging lemma: every pair of profiles satisfying the original
separate existential bounds admits a single `SoftBounds` record and hence
a `SoftSetup` in the bounded form.  Thus passing to a shared record does not
strengthen the hypotheses of `theorem_soft`.  The constants are the pointwise
maxima of the limiting and regularised witnesses. -/
theorem exists_softBounds_of_profiles {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (hσ0 : 0 < σ) (hσ : σ < 1 / 3) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ)
    (hf : SoftProfileCoulomb T0 f)
    (hfd : SoftRegularisedFamily σ T0 χ fd)
    (hsame : ∀ N, fd N 0 = f 0) :
    ∃ B : SoftBounds, SoftSetup σ T0 χ B f fd := by
  classical
  let decF : ℕ → ℕ → ℝ := fun j k =>
    if hj : j ≤ 2 then Classical.choose (hf.regularity.rapid_decay j hj k) else 0
  let decD : ℕ → ℕ → ℝ := fun j k =>
    if hj : j ≤ 2 then
      Classical.choose (hfd.regularity.rapid_decay j hj k) else 0
  have hdecF_nonneg : ∀ j k, 0 ≤ decF j k := by
    intro j k
    dsimp [decF]
    split_ifs with hj
    · exact (Classical.choose_spec (hf.regularity.rapid_decay j hj k)).1
    · exact le_rfl
  have hdecD_nonneg : ∀ j k, 0 ≤ decD j k := by
    intro j k
    dsimp [decD]
    split_ifs with hj
    · exact (Classical.choose_spec (hfd.regularity.rapid_decay j hj k)).1
    · exact le_rfl
  have hdecF_bound : ∀ j : ℕ, j ≤ 2 → ∀ k : ℕ,
      ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
        japaneseBracket z ^ k * ‖iteratedFDeriv ℝ j (f t) z‖ ≤ decF j k := by
    intro j hj k t ht z
    dsimp [decF]
    rw [dite_eq_left hj]
    exact (Classical.choose_spec (hf.regularity.rapid_decay j hj k)).2 t ht z
  have hdecD_bound : ∀ j : ℕ, j ≤ 2 → ∀ k : ℕ, ∀ N : ℕ,
      ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
        japaneseBracket z ^ k * ‖iteratedFDeriv ℝ j (fd N t) z‖ ≤ decD j k := by
    intro j hj k N t ht z
    dsimp [decD]
    rw [dite_eq_left hj]
    exact (Classical.choose_spec (hfd.regularity.rapid_decay j hj k)).2 N t ht z
  let fieldBoundF : ℝ := Classical.choose hf.field_boundedLipschitz.bounded
  let fieldBoundD : ℝ := Classical.choose hfd.field_boundedLipschitz.bounded
  have hfieldBoundF_nonneg : 0 ≤ fieldBoundF :=
    (Classical.choose_spec hf.field_boundedLipschitz.bounded).1
  have hfieldBoundD_nonneg : 0 ≤ fieldBoundD :=
    (Classical.choose_spec hfd.field_boundedLipschitz.bounded).1
  have hfieldBoundF_bound : ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖kernelRieszField (rieszKernel 2) f t (position z)‖ ≤ fieldBoundF :=
    (Classical.choose_spec hf.field_boundedLipschitz.bounded).2
  have hfieldBoundD_bound : ∀ N : ℕ, ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖softRegularisedFieldFamily σ χ fd N t z‖ ≤ fieldBoundD :=
    (Classical.choose_spec hfd.field_boundedLipschitz.bounded).2
  let fieldLipF : ℝ := Classical.choose hf.field_boundedLipschitz.lipschitz
  let fieldLipD : ℝ := Classical.choose hfd.field_boundedLipschitz.lipschitz
  have hfieldLipF_nonneg : 0 ≤ fieldLipF :=
    (Classical.choose_spec hf.field_boundedLipschitz.lipschitz).1
  have hfieldLipD_nonneg : 0 ≤ fieldLipD :=
    (Classical.choose_spec hfd.field_boundedLipschitz.lipschitz).1
  have hfieldLipF_bound : ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      ‖kernelRieszField (rieszKernel 2) f t (position z) -
        kernelRieszField (rieszKernel 2) f t (position z')‖ ≤
          fieldLipF * phaseDist z z' :=
    (Classical.choose_spec hf.field_boundedLipschitz.lipschitz).2
  have hfieldLipD_bound : ∀ N : ℕ, ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      ‖softRegularisedFieldFamily σ χ fd N t z -
        softRegularisedFieldFamily σ χ fd N t z'‖ ≤
          fieldLipD * phaseDist z z' :=
    (Classical.choose_spec hfd.field_boundedLipschitz.lipschitz).2
  let scoreBoundF : ℝ := Classical.choose hf.score_boundedLipschitz.bounded
  let scoreBoundD : ℝ := Classical.choose hfd.score_boundedLipschitz.bounded
  have hscoreBoundF_nonneg : 0 ≤ scoreBoundF :=
    (Classical.choose_spec hf.score_boundedLipschitz.bounded).1
  have hscoreBoundD_nonneg : 0 ≤ scoreBoundD :=
    (Classical.choose_spec hfd.score_boundedLipschitz.bounded).1
  have hscoreBoundF_bound : ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖velocityScore f t z‖ ≤ scoreBoundF :=
    (Classical.choose_spec hf.score_boundedLipschitz.bounded).2
  have hscoreBoundD_bound : ∀ N : ℕ, ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖velocityScore (fd N) t z‖ ≤ scoreBoundD :=
    (Classical.choose_spec hfd.score_boundedLipschitz.bounded).2
  let scoreLipF : ℝ := Classical.choose hf.score_boundedLipschitz.lipschitz
  let scoreLipD : ℝ := Classical.choose hfd.score_boundedLipschitz.lipschitz
  have hscoreLipF_nonneg : 0 ≤ scoreLipF :=
    (Classical.choose_spec hf.score_boundedLipschitz.lipschitz).1
  have hscoreLipD_nonneg : 0 ≤ scoreLipD :=
    (Classical.choose_spec hfd.score_boundedLipschitz.lipschitz).1
  have hscoreLipF_bound : ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      ‖velocityScore f t z - velocityScore f t z'‖ ≤
        scoreLipF * phaseDist z z' :=
    (Classical.choose_spec hf.score_boundedLipschitz.lipschitz).2
  have hscoreLipD_bound : ∀ N : ℕ, ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      ‖velocityScore (fd N) t z - velocityScore (fd N) t z'‖ ≤
        scoreLipD * phaseDist z z' :=
    (Classical.choose_spec hfd.score_boundedLipschitz.lipschitz).2
  let B : SoftBounds :=
    { decay := fun j k => max (decF j k) (decD j k)
      decay_nonneg := by
        intro j k
        exact (hdecF_nonneg j k).trans (le_max_left _ _)
      field_bound := max fieldBoundF fieldBoundD
      field_bound_nonneg :=
        hfieldBoundF_nonneg.trans (le_max_left _ _)
      field_lipschitz := max fieldLipF fieldLipD
      field_lipschitz_nonneg :=
        hfieldLipF_nonneg.trans (le_max_left _ _)
      score_bound := max scoreBoundF scoreBoundD
      score_bound_nonneg :=
        hscoreBoundF_nonneg.trans (le_max_left _ _)
      score_lipschitz := max scoreLipF scoreLipD
      score_lipschitz_nonneg :=
        hscoreLipF_nonneg.trans (le_max_left _ _) }
  refine ⟨B, hσ0, hσ, hT0, hχ, ?_, ?_, hsame⟩
  · refine ⟨hf, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj k t ht z
      exact (hdecF_bound j hj k t ht z).trans (le_max_left _ _)
    · intro t ht z
      exact (hfieldBoundF_bound t ht z).trans (le_max_left _ _)
    · intro t ht z z'
      exact (hfieldLipF_bound t ht z z').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (phaseDist_nonneg z z'))
    · intro t ht z
      exact (hscoreBoundF_bound t ht z).trans (le_max_left _ _)
    · intro t ht z z'
      exact (hscoreLipF_bound t ht z z').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (phaseDist_nonneg z z'))
  · refine ⟨hfd, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj k N t ht z
      exact (hdecD_bound j hj k N t ht z).trans (le_max_right _ _)
    · intro N t ht z
      exact (hfieldBoundD_bound N t ht z).trans (le_max_right _ _)
    · intro N t ht z z'
      exact (hfieldLipD_bound N t ht z z').trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (phaseDist_nonneg z z'))
    · intro N t ht z
      exact (hscoreBoundD_bound N t ht z).trans (le_max_right _ _)
    · intro N t ht z z'
      exact (hscoreLipD_bound N t ht z z').trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (phaseDist_nonneg z z'))

/-! ## Regularised particle flow -/

/-- The acceleration of particle `i` under the regularised kernel
`K^d = regularisedKernel 2 χ d`, namely
`N^{-1} ∑_{j ≠ i} K^d(x_i - x_j)`. -/
noncomputable def regularisedAcceleration {N : ℕ} (χ : ℝ → ℝ) (d : ℝ)
    (Z : Config N) (i : Fin N) : Pos :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
    regularisedKernel 2 χ d (configPosition Z i - configPosition Z j)

/-- The regularised particle vector field `(v_i, 𝔞_i^d)`. -/
noncomputable def regularisedParticleField {N : ℕ} (χ : ℝ → ℝ) (d : ℝ)
    (Z : Config N) : Config N :=
  fun i => (configVelocity Z i, regularisedAcceleration χ d Z i)

/-- A global smooth flow of the regularised particle system.  Unlike
`IsRieszParticleFlow`, the force `K^d` is smooth and bounded for `d > 0`
(and is the zero kernel at `d = 0`), so the flow is defined for every
configuration and preserves Lebesgue measure globally; collision-freeness is
not claimed pointwise. -/
structure IsRegularisedParticleFlow {N : ℕ} (χ : ℝ → ℝ) (d : ℝ)
    (S : ℝ → Config N → Config N) : Prop where
  zero : ∀ Z : Config N, S 0 Z = Z
  measurable : ∀ t : ℝ, Measurable (S t)
  deriv : ∀ (t : ℝ) (Z : Config N),
    HasDerivAt (fun s : ℝ => S s Z) (regularisedParticleField χ d (S t Z)) t
  flow_add : ∀ (s t : ℝ) (Z : Config N), S (s + t) Z = S s (S t Z)
  volume_preserving : ∀ t : ℝ,
    MeasurePreserving (S t) (volume : Measure (Config N)) (volume : Measure (Config N))

/-- **OPEN existence node (regularised particle flow, Phase 3).**  For a
smooth cutoff `χ` and `d ≥ 0`, the regularised particle system has a global
smooth volume-preserving flow in the sense of `IsRegularisedParticleFlow`.
At `d = 0` the kernel vanishes and the flow is free transport; for `d > 0`
the kernel `K^d` is smooth and bounded with bounded derivatives, so the
assertion is the standard global flow theorem for smooth bounded vector
fields, proved in `ProofsB/RegularisedFlowAux.lean`. -/
theorem exists_regularisedParticleFlow (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    {d : ℝ} (hd : 0 ≤ d) (N : ℕ) :
    ∃ S : ℝ → Config N → Config N, IsRegularisedParticleFlow χ d S := by
  obtain ⟨S, hflow, hmeas, hadd, hmp⟩ := ProofsB.exists_regularisedKernel_flow (χ := χ) hχ hd N
  exact ⟨S, hflow.zero, hmeas, (fun t Z => by
    change HasDerivAt (fun s => S s Z) (ProofsB.regField (regularisedKernel 2 χ d) (S t Z)) t
    exact hflow.deriv Z t), hadd, hmp⟩

/-! ## Immediate non-vacuity and probability facts -/

/-- The zero profile satisfies `SoftRegularity`, showing that the regularity
package itself is non-vacuous. -/
theorem exists_softRegularity (T : ℝ) :
    ∃ g : ℝ → Phase → ℝ, SoftRegularity T g := by
  refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
  · exact contDiffOn_const
  · intro t ht
    exact contDiff_const
  · intro j hj k
    refine ⟨0, le_rfl, ?_⟩
    intro t ht z
    simp

/-- The zero field satisfies `SoftBoundedLipschitz`, showing that the
bounded-Lipschitz package itself is non-vacuous. -/
theorem exists_softBoundedLipschitz (T : ℝ) :
    ∃ g : ℝ → Phase → Pos, SoftBoundedLipschitz T g := by
  refine ⟨fun _ _ => 0, ⟨0, le_rfl, ?_⟩, ⟨0, le_rfl, ?_⟩⟩
  · intro t ht z; simp
  · intro t ht z z'; simp

/-- Under `SoftSetup`, the initial product law `f_0^{⊗N}` is a probability
measure for every `N` (including `N = 0`). -/
lemma softInitialProductLaw_isProbability {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (N : ℕ) :
    IsProbabilityMeasure (initialProductLaw (f 0) N) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, h.hT0.le⟩
  apply isProbabilityMeasure_initialProductLaw
  apply isProbabilityMeasure_oneParticleMeasure
  · exact h.limiting.classical.integrable 0 h0
  · intro z
    exact le_of_lt (h.limiting.positive 0 h0 z)
  · exact h.limiting.initial_mass_one

end RieszChaos
