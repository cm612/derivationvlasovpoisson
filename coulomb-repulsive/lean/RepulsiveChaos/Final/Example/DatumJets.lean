module

public import RepulsiveChaos.Final.Example.RegDefs
public import CoulombCutoff.Infra.VP.BoundsParts.Chain

/-!
# Datum jets and the datum part of the example (stream D, plan `harness/blueprint/lean/ExampleSplit.lean`)

Statements D1--D4 (the datum `exampleDensity = e^{-s}/Z`, `s = exS`), `ex_isShortDatum` (B0),
`ex_setup` (B1), `ex_f_eq` (B2), `ex_ms_two` (B3), `ex_tail` (B4).

D1 is proved by an explicit homogeneity argument: `exS z = exN (1, z)` where `exN` is the
Euclidean-type norm on `ℝ × Phase`, which is smooth away from `0` and homogeneous of degree one.
The scaling identity for iterated derivatives is proved pointwise (`exN_iteratedFDeriv_scale`), the
sphere is compact, and the composition with the (non-linear) affine map `z ↦ (1,z)` is done through
`(1,0) + ·` and the linear inclusion `z ↦ (0,z)`.
-/

@[expose] public section

namespace RepulsiveChaos.ExampleSplit

open MeasureTheory Set RepulsiveChaos
open scoped ContDiff

/-- Homogeneous norm on `ℝ × Phase`. -/
noncomputable def exN (w : ℝ × Phase) : ℝ := Real.sqrt (w.1 ^ 2 + ‖w.2.1‖ ^ 2 + ‖w.2.2‖ ^ 2)

theorem exN_sq_pos {w : ℝ × Phase} (hw : w ≠ 0) :
    0 < w.1 ^ 2 + ‖w.2.1‖ ^ 2 + ‖w.2.2‖ ^ 2 := by
  by_contra h
  have h := not_lt.1 h
  apply hw
  have h1 : w.1 ^ 2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg ‖w.2.1‖, sq_nonneg ‖w.2.2‖]
  have h2 : ‖w.2.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg ‖w.2.1‖, sq_nonneg ‖w.2.2‖]
  have h3 : ‖w.2.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg ‖w.2.1‖, sq_nonneg ‖w.2.2‖]
  exact Prod.ext (by simpa using h1) (Prod.ext (by simpa using h2) (by simpa using h3))

theorem contDiff_exQ :
    ContDiff ℝ ∞ (fun w : ℝ × Phase => w.1 ^ 2 + ‖w.2.1‖ ^ 2 + ‖w.2.2‖ ^ 2) :=
  ((contDiff_fst.pow 2).add ((contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd))).add
    ((contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd))

theorem contDiffAt_exN {w : ℝ × Phase} (hw : w ≠ 0) : ContDiffAt ℝ ∞ exN w :=
  (contDiff_exQ.contDiffAt).sqrt (exN_sq_pos hw).ne'

theorem exN_smul {c : ℝ} (hc : 0 < c) (w : ℝ × Phase) : exN (c • w) = c * exN w := by
  unfold exN
  have e : (c • w).1 ^ 2 + ‖(c • w).2.1‖ ^ 2 + ‖(c • w).2.2‖ ^ 2
      = c ^ 2 * (w.1 ^ 2 + ‖w.2.1‖ ^ 2 + ‖w.2.2‖ ^ 2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc]
    ring
  rw [e, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

theorem exN_iteratedFDeriv_scale {c : ℝ} (hc : 0 < c) {x : ℝ × Phase} (hx : x ≠ 0) (j : ℕ) :
    c ^ j * ‖iteratedFDeriv ℝ j exN (c • x)‖ = c * ‖iteratedFDeriv ℝ j exN x‖ := by
  set g : (ℝ × Phase) ≃L[ℝ] (ℝ × Phase) :=
    (LinearEquiv.smulOfNeZero ℝ (ℝ × Phase) c hc.ne').toContinuousLinearEquiv with hg
  have hgx : ∀ y, g y = c • y := fun y => rfl
  have hfun : (exN ∘ g) = c • exN := by
    funext y
    simp only [Function.comp, hgx, Pi.smul_apply, smul_eq_mul, exN_smul hc]
  have h1 := g.iteratedFDerivWithin_comp_right exN uniqueDiffOn_univ (mem_univ (g x)) j
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at h1
  rw [hfun] at h1
  have hsm : ContDiffAt ℝ (j : ℕ∞ω) exN x := (contDiffAt_exN hx).of_le (by exact_mod_cast le_top)
  have h2 : iteratedFDeriv ℝ j (c • exN) x = c • iteratedFDeriv ℝ j exN x :=
    iteratedFDeriv_const_smul_apply hsm
  rw [h2] at h1
  have h3 : (iteratedFDeriv ℝ j exN (g x)).compContinuousLinearMap (fun _ => g)
      = c ^ j • iteratedFDeriv ℝ j exN (c • x) := by
    ext m
    have e : iteratedFDeriv ℝ j exN (c • x) (fun i => c • m i)
        = (∏ _i : Fin j, c) • iteratedFDeriv ℝ j exN (c • x) m := by
      simpa using (iteratedFDeriv ℝ j exN (c • x)).map_smul_univ (fun _ : Fin j => c) m
    have hgc : ∀ y, (g : (ℝ × Phase) →L[ℝ] (ℝ × Phase)) y = c • y := fun y => rfl
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hgc, hgx, e]
    simp [Finset.prod_const, smul_apply, smul_eq_mul]
  rw [h3] at h1
  have h4 := congrArg norm h1
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hc, abs_of_pos (pow_pos hc j)] at h4
  linarith

theorem exN_iteratedFDeriv_sphere (j : ℕ) :
    ∃ C : ℝ, ∀ v : ℝ × Phase, ‖v‖ = 1 → ‖iteratedFDeriv ℝ j exN v‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℝ × Phase) 1).exists_bound_of_continuousOn
    (f := fun v => iteratedFDeriv ℝ j exN v) (fun v hv => by
      have hv0 : v ≠ 0 := by
        rintro rfl
        simp at hv
      exact ((contDiffAt_exN hv0).continuousAt_iteratedFDeriv
        (by exact_mod_cast le_top)).continuousWithinAt)
  exact ⟨C, fun v hv => hC v (by simpa using hv)⟩

theorem exN_iteratedFDeriv_ge (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, ∀ w : ℝ × Phase, 1 ≤ ‖w‖ → ‖iteratedFDeriv ℝ j exN w‖ ≤ C := by
  obtain ⟨C, hC⟩ := exN_iteratedFDeriv_sphere j
  refine ⟨C, fun w hw => ?_⟩
  have hr : 0 < ‖w‖ := by linarith
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    linarith
  have hv : ‖‖w‖⁻¹ • w‖ = 1 := norm_smul_inv_norm hw0
  have key := exN_iteratedFDeriv_scale hr (x := ‖w‖⁻¹ • w) (by
    intro h
    rw [h, norm_zero] at hv
    norm_num at hv) j
  rw [smul_inv_smul₀ hr.ne'] at key
  have hD := hC _ hv
  have hrj : ‖w‖ ≤ ‖w‖ ^ j := le_self_pow₀ hw (by omega)
  have h1 : ‖w‖ * ‖iteratedFDeriv ℝ j exN w‖ ≤ ‖w‖ * C := by
    calc ‖w‖ * ‖iteratedFDeriv ℝ j exN w‖ ≤ ‖w‖ ^ j * ‖iteratedFDeriv ℝ j exN w‖ :=
          mul_le_mul_of_nonneg_right hrj (norm_nonneg _)
      _ = ‖w‖ * ‖iteratedFDeriv ℝ j exN (‖w‖⁻¹ • w)‖ := key
      _ ≤ ‖w‖ * C := mul_le_mul_of_nonneg_left hD hr.le
  exact le_of_mul_le_mul_left h1 hr

/-- The inclusion `z ↦ (0, z)`. -/
noncomputable def exInr : Phase →L[ℝ] (ℝ × Phase) := ContinuousLinearMap.inr ℝ ℝ Phase

theorem exInr_norm_le : ‖exInr‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ Phase

theorem exInr_shift_ne (z : Phase) : (1, (0 : Phase)) + exInr z ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  simp [exInr] at h1

theorem exS_eq_comp (z : Phase) : exS z = exN ((1, 0) + exInr z) := by
  simp [exS, exN, exInr]

theorem exS_contDiff : ContDiff ℝ ∞ exS := by
  have e : exS = fun z => exN ((1, (0 : Phase)) + exInr z) := funext exS_eq_comp
  rw [e]
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have hg : ContDiffAt ℝ ∞ exN ((1, (0 : Phase)) + exInr z) := contDiffAt_exN (exInr_shift_ne z)
  have hf : ContDiffAt ℝ ∞ (fun y => (1, (0 : Phase)) + exInr y) z :=
    (contDiff_const.add exInr.contDiff).contDiffAt
  exact ContDiffAt.comp (g := exN) z hg hf

theorem exS_iteratedFDeriv_bound (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, ∀ z : Phase, ‖iteratedFDeriv ℝ j exS z‖ ≤ C := by
  obtain ⟨C, hC⟩ := exN_iteratedFDeriv_ge j hj
  refine ⟨C, fun z => ?_⟩
  set s : Set (ℝ × Phase) := (fun w : ℝ × Phase => (1, (0 : Phase)) + w) ⁻¹' {0}ᶜ with hs_def
  have hsO : IsOpen s := isOpen_compl_singleton.preimage (continuous_const.add continuous_id)
  have hF : ContDiffOn ℝ ∞ (fun w : ℝ × Phase => exN ((1, (0 : Phase)) + w)) s := by
    intro w hw
    have hw' : (1, (0 : Phase)) + w ≠ 0 := hw
    exact ((contDiffAt_exN hw').comp w (contDiff_const.add contDiff_id).contDiffAt).contDiffWithinAt
  have hpre : exInr ⁻¹' s = univ := by
    ext y
    simp only [hs_def, Set.mem_preimage, Set.mem_univ, iff_true, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    exact exInr_shift_ne y
  have hxs : exInr z ∈ s := exInr_shift_ne z
  have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_right exInr hF hsO.uniqueDiffOn
    (by rw [hpre]; exact uniqueDiffOn_univ) hxs (i := j) (by exact_mod_cast le_top)
  have e : exS = (fun w : ℝ × Phase => exN ((1, (0 : Phase)) + w)) ∘ exInr :=
    funext fun y => exS_eq_comp y
  have hL : iteratedFDeriv ℝ j exS z
      = (iteratedFDeriv ℝ j (fun w : ℝ × Phase => exN ((1, (0 : Phase)) + w)) (exInr z)).compContinuousLinearMap
          (fun _ => exInr) := by
    rw [e, ← iteratedFDerivWithin_univ, ← hpre, hcomp, iteratedFDerivWithin_of_isOpen j hsO hxs]
  have hT : ‖iteratedFDeriv ℝ j (fun w : ℝ × Phase => exN ((1, (0 : Phase)) + w)) (exInr z)‖
      = ‖iteratedFDeriv ℝ j exN ((1, (0 : Phase)) + exInr z)‖ := by
    rw [iteratedFDeriv_comp_add_left]
  have hone : 1 ≤ ‖((1, (0 : Phase)) + exInr z)‖ := by
    have : (1, (0 : Phase)) + exInr z = (1, z) := by simp [exInr]
    rw [this]
    exact (by simp : (1:ℝ) ≤ ‖((1 : ℝ), z).1‖ ).trans (norm_fst_le ((1 : ℝ), z))
  have hb := hC _ hone
  rw [hL]
  have hnorm := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j (fun w : ℝ × Phase => exN ((1, (0 : Phase)) + w)) (exInr z))
    (fun _ : Fin j => exInr)
  have hprod : ∏ _i : Fin j, ‖exInr‖ ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) exInr_norm_le
  calc _ ≤ _ := hnorm
    _ ≤ ‖iteratedFDeriv ℝ j (fun w : ℝ × Phase => exN ((1, (0 : Phase)) + w)) (exInr z)‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ j exN ((1, (0 : Phase)) + exInr z)‖ := by rw [mul_one, hT]
    _ ≤ C := hb


/-- (D1) `s` is `C^∞`, `s ≥ 1`, `s(z) ≥ (‖z.1‖ + ‖z.2‖)/2` (since `(a+b)² ≤ 2(a²+b²)`), and ALL derivatives of order
`j ≥ 1` are bounded.  Route: `s(z) = ‖(1, z.1, z.2)‖` in the Euclidean space `ℝ × Pos × Pos` (`WithLp 2`); the
norm is smooth away from `0` (`contDiffAt_norm`) and homogeneous of degree one, so `D^j(norm)(λ w) = λ^{1-j} D^j(norm)(w)`
(`iteratedFDeriv_comp_smul`-type argument: differentiate `w ↦ ‖λ w‖ = λ ‖w‖` `j` times), bounded on `‖w‖ ≥ 1` by
compactness of the unit sphere; `z ↦ (1,z)` is affine with `D² = 0`, `‖(1,z)‖ ≥ 1`.  [~100 lines] -/
theorem exS_smooth_bounded :
    ContDiff ℝ ∞ exS ∧ (∀ z, 1 ≤ exS z) ∧ (∀ z, (‖z.1‖ + ‖z.2‖) / 2 ≤ exS z) ∧
      ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ j exS z‖ ≤ C := by
  refine ⟨exS_contDiff, fun z => ?_, fun z => ?_, fun j hj => exS_iteratedFDeriv_bound j hj⟩
  · have h1 : Real.sqrt 1 ≤ Real.sqrt (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖])
    simpa [exS] using h1
  · have h1 : Real.sqrt (((‖z.1‖ + ‖z.2‖) / 2) ^ 2) ≤ Real.sqrt (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖), sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖])
    rw [Real.sqrt_sq (by positivity)] at h1
    exact h1

/-- (D2) Normalisation: `exampleDensity = e^{-s}/Z` with `0 < Z < ∞` (integrability of `e^{-s} ≤ e^{1 - ‖z‖/2}`, i.e. of
`exp(-(‖z.1‖+‖z.2‖)/2)` on `Pos × Pos`, product of two radial integrals), so `exampleDensity > 0`, `C^∞`, and
`log exampleDensity = -s - log Z`.  [~50 lines] -/
theorem exampleDensity_formula :
    ∃ Z : ℝ, 0 < Z ∧ (∀ z, exampleDensity z = Real.exp (-exS z) / Z) ∧ (∀ z, 0 < exampleDensity z) ∧
      (∀ z, Real.log (exampleDensity z) = -exS z - Real.log Z) := by
  refine ⟨∫ y, RepulsiveChaos.exampleShape y, RepulsiveChaos.FinalProofs.exI_pos,
    fun z => rfl, RepulsiveChaos.FinalProofs.exampleDensity_pos, fun z => ?_⟩
  rw [RepulsiveChaos.FinalProofs.log_exampleDensity]
  have h : RepulsiveChaos.FinalProofs.exRoot z = exS z := rfl
  rw [h]
  ring

/-- Pointwise bound for `exp ∘ (-s)`: the derivatives of order `j ≤ 4` are `≤ j! D^j e^{-s z}`, where `D ≥ 1`
dominates the derivatives `1 … 4` of `s`. -/
theorem ex_exp_comp_bound {D : ℝ} (hD1 : 1 ≤ D) (j : ℕ) (hj : j ≤ 4)
    (hDi : ∀ i, 1 ≤ i → i ≤ 4 → ∀ z, ‖iteratedFDeriv ℝ i exS z‖ ≤ D) (z : Phase) :
    ‖iteratedFDeriv ℝ j (Real.exp ∘ fun z => -exS z) z‖ ≤ (j.factorial : ℝ) * Real.exp (-exS z) * D ^ j := by
  have hsm : ContDiff ℝ ∞ (fun z => -exS z) := exS_contDiff.neg
  have key := norm_iteratedFDeriv_comp_le' (𝕜 := ℝ) (g := Real.exp) (f := fun z => -exS z)
    (n := j) (N := ∞) (t := univ) (subset_univ _) uniqueDiffOn_univ
    Real.contDiff_exp.contDiffOn hsm (by exact_mod_cast le_top) z
    (C := Real.exp (-exS z)) (D := D)
    (by
      intro i _
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
        Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le])
    (by
      intro i h1 h2
      have hi := hDi i h1 (h2.trans hj) z
      show ‖iteratedFDeriv ℝ i (-exS) z‖ ≤ D ^ i
      rw [iteratedFDeriv_neg_apply, norm_neg]
      exact hi.trans (le_self_pow₀ hD1 (by omega)))
  exact key

/-- (D3) Derivatives of the datum: `C^∞` and `‖D^j f₀(z)‖ ≤ C e^{-c‖z‖}` for `j ≤ 4` (`‖z‖` = Phase sup norm,
`expW c z = e^{-c‖z‖}`).  Route: `f₀ = exp ∘ (-s) / Z`; `norm_iteratedFDeriv_comp_le` with `g = exp`, at the
single point `z`: `‖D^i exp (-s z)‖ = e^{-s z}` and `D^i(-s)` bounded by D1; `e^{-s z} ≤ e^{-‖z‖/2}` (as `s ≥ (‖z.1‖+‖z.2‖)/2 ≥ ‖z‖/2`).
Only `j ≤ 4` is needed (the ladder uses `j ≤ 4`).  [~70 lines] -/
theorem exampleDensity_derivs :
    ContDiff ℝ ∞ exampleDensity ∧
      ∃ C c : ℝ, 0 < c ∧ ∀ j ≤ 4, ∀ z : Phase, ‖iteratedFDeriv ℝ j exampleDensity z‖ ≤ C * expW c z := by
  obtain ⟨Z, hZ, hdens, -, -⟩ := exampleDensity_formula
  have hfun : exampleDensity = (1 / Z) • (fun z => Real.exp (-exS z)) := by
    funext z
    rw [hdens z, Pi.smul_apply, smul_eq_mul]
    ring
  have hsm : ContDiff ℝ ∞ (fun z => Real.exp (-exS z)) := Real.contDiff_exp.comp exS_contDiff.neg
  have hsm' : ContDiff ℝ ∞ exampleDensity := by
    rw [hfun]
    exact hsm.const_smul (1 / Z)
  obtain ⟨C1, hC1⟩ := exS_smooth_bounded.2.2.2 1 le_rfl
  obtain ⟨C2, hC2⟩ := exS_smooth_bounded.2.2.2 2 (by norm_num)
  obtain ⟨C3, hC3⟩ := exS_smooth_bounded.2.2.2 3 (by norm_num)
  obtain ⟨C4, hC4⟩ := exS_smooth_bounded.2.2.2 4 (by norm_num)
  set D : ℝ := 1 + |C1| + |C2| + |C3| + |C4| with hDdef
  have a1 := abs_nonneg C1
  have a2 := abs_nonneg C2
  have a3 := abs_nonneg C3
  have a4 := abs_nonneg C4
  have hD1 : 1 ≤ D := by rw [hDdef]; linarith
  have hDi : ∀ i, 1 ≤ i → i ≤ 4 → ∀ z, ‖iteratedFDeriv ℝ i exS z‖ ≤ D := by
    intro i h1 h4 z
    interval_cases i
    · have := hC1 z; rw [hDdef]; linarith [le_abs_self C1]
    · have := hC2 z; rw [hDdef]; linarith [le_abs_self C2]
    · have := hC3 z; rw [hDdef]; linarith [le_abs_self C3]
    · have := hC4 z; rw [hDdef]; linarith [le_abs_self C4]
  have hexp : ∀ z : Phase, Real.exp (-exS z) ≤ Real.exp (-(1 / 2) * ‖z‖) := by
    intro z
    apply Real.exp_le_exp.2
    have hn : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      rw [Prod.norm_def]
      exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])
    have := exS_smooth_bounded.2.2.1 z
    linarith
  have hZi : 0 < 1 / Z := by positivity
  refine ⟨hsm', 1 / Z * (24 * D ^ 4), 1 / 2, by norm_num, fun j hj4 z => ?_⟩
  have hjf : (j.factorial : ℝ) ≤ 24 := by
    have : j.factorial ≤ 24 := by
      interval_cases j <;> simp [Nat.factorial]
    exact_mod_cast this
  have hcont : ContDiffAt ℝ (j : ℕ∞ω) (fun z => Real.exp (-exS z)) z :=
    (hsm.contDiffAt).of_le (by exact_mod_cast le_top)
  have hT : iteratedFDeriv ℝ j exampleDensity z
      = (1 / Z) • iteratedFDeriv ℝ j (fun z => Real.exp (-exS z)) z := by
    rw [hfun]
    exact iteratedFDeriv_const_smul_apply hcont
  have hb : ‖iteratedFDeriv ℝ j (fun z => Real.exp (-exS z)) z‖
      ≤ (j.factorial : ℝ) * Real.exp (-exS z) * D ^ j :=
    ex_exp_comp_bound hD1 j hj4 hDi z
  rw [hT, norm_smul, Real.norm_of_nonneg hZi.le]
  have hDj : D ^ j ≤ D ^ 4 := pow_le_pow_right₀ hD1 hj4
  have hfac : (j.factorial : ℝ) * D ^ j ≤ 24 * D ^ 4 :=
    mul_le_mul hjf hDj (by positivity) (by norm_num)
  calc 1 / Z * ‖iteratedFDeriv ℝ j (fun z => Real.exp (-exS z)) z‖
      ≤ 1 / Z * ((j.factorial : ℝ) * Real.exp (-exS z) * D ^ j) :=
        mul_le_mul_of_nonneg_left hb hZi.le
    _ = 1 / Z * (((j.factorial : ℝ) * D ^ j) * Real.exp (-exS z)) := by ring
    _ ≤ 1 / Z * ((24 * D ^ 4) * Real.exp (-(1 / 2) * ‖z‖)) := by
        apply mul_le_mul_of_nonneg_left _ hZi.le
        exact mul_le_mul hfac (hexp z) (Real.exp_pos _).le (by positivity)
    _ = 1 / Z * (24 * D ^ 4) * expW (1 / 2) z := by unfold expW; ring

/-- (D4) `ℓ := log exampleDensity` is `C^∞` with all derivatives of order `1 … 4` bounded (`ℓ = -s - log Z`, D1, D2). [~25 lines] -/
theorem example_log_derivs :
    ContDiff ℝ ∞ (fun z : Phase => Real.log (exampleDensity z)) ∧
      ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ z : Phase,
        ‖iteratedFDeriv ℝ j (fun z : Phase => Real.log (exampleDensity z)) z‖ ≤ C := by
  obtain ⟨Z, -, -, -, hlog⟩ := exampleDensity_formula
  have e : (fun z : Phase => Real.log (exampleDensity z)) = fun z => (-exS) z + (-Real.log Z) := by
    funext z
    simp only [Pi.neg_apply]
    rw [hlog z]
    ring
  obtain ⟨C1, hC1⟩ := exS_smooth_bounded.2.2.2 1 le_rfl
  obtain ⟨C2, hC2⟩ := exS_smooth_bounded.2.2.2 2 (by norm_num)
  obtain ⟨C3, hC3⟩ := exS_smooth_bounded.2.2.2 3 (by norm_num)
  obtain ⟨C4, hC4⟩ := exS_smooth_bounded.2.2.2 4 (by norm_num)
  refine ⟨?_, |C1| + |C2| + |C3| + |C4|, fun j h1 h4 z => ?_⟩
  · rw [e]
    exact exS_contDiff.neg.add contDiff_const
  · rw [e, iteratedFDeriv_add_const h1, iteratedFDeriv_neg_apply, norm_neg]
    have a1 := abs_nonneg C1; have a2 := abs_nonneg C2; have a3 := abs_nonneg C3
    have a4 := abs_nonneg C4
    interval_cases j
    · have := hC1 z; linarith [le_abs_self C1]
    · have := hC2 z; linarith [le_abs_self C2]
    · have := hC3 z; linarith [le_abs_self C3]
    · have := hC4 z; linarith [le_abs_self C4]

/-- (B0) = FE4 of `FinalProofs.lean` (restated so that this file is self-contained; the writer proves FE4 once, there). -/
theorem ex_isShortDatum : ∃ M : ℝ, CoulombCutoff.IsShortDatum (1 / 2) M 3 exampleDensity :=
  RepulsiveChaos.FinalProofs.example_isShortDatum

/-- (B1) The standing setup exists: `φ` from `exists_vlasovCharacteristic`, `short` from B0.  [~10 lines] -/
theorem ex_setup {f : ℝ → Phase → ℝ} (hf : CoulombCutoff.IsClassicalVPSolution 1 f)
    (h0 : f 0 = exampleDensity) : ∃ φ : ℝ → ℝ → Phase → Phase, ExSetup f φ := by
  obtain ⟨φ, hφ⟩ := CoulombCutoff.exists_vlasovCharacteristic (Or.inl rfl) hf
  exact ⟨φ, ⟨hf, h0, hφ, ex_isShortDatum⟩⟩

/-- (B2) `f_t = f₀ ∘ φ_{0,t}`: `vpSolution_comp_characteristic` with `s = 0`.  [~5 lines] -/
theorem ex_f_eq {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) (t : ℝ) (z : Phase) :
    f t z = exampleDensity (φ 0 t z) := by
  rw [← hS.datum, CoulombCutoff.vpSolution_comp_characteristic (Or.inl rfl) hS.sol hS.char 0 t z]

/-- (B3) Part A's `vp_regularity_chain` (`T = 1`, `c = 1/2`, `B = 3`, `M` from `hS.short`) is `MS f φ 2`.
(`selfField 1 f t = E f t` by `rfl`; the bound is for `s,t ∈ [-1, 2]`.)  [~25 lines] -/
theorem ex_ms_two {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) : MS f φ 2 := by
  obtain ⟨M, hM⟩ := hS.short
  obtain ⟨α, C, -, -, -, hreg⟩ :=
    CoulombCutoff.vp_regularity_chain (Or.inl rfl) (by norm_num : (0 : ℝ) ≤ 1) (1 / 2) M 3
  have hr := hreg exampleDensity f φ hM hS.sol hS.datum hS.char
  have hI : ∀ x ∈ I2, x ∈ Icc (-1 : ℝ) (1 + 1) := fun x hx => by
    rw [one_add_one_eq_two]
    exact hx
  unfold MS
  refine ⟨C, fun t ht => ⟨?_, fun s hs => ?_⟩⟩
  · obtain ⟨-, -, -, hEc, hEb⟩ := hr 0 (hI 0 (by norm_num [I2])) t (hI t ht)
    exact ⟨hEc, hEb⟩
  · obtain ⟨-, hφc, hφb, -, -⟩ := hr s (hI s hs) t (hI t ht)
    refine ⟨hφc, fun j hj1 hj2 z => ?_⟩
    interval_cases j
    · rw [norm_iteratedFDeriv_one]
      exact (hφb z).1
    · exact (hφb z).2

/-- (B4) Tails of the characteristics: from `MS f φ 1` and `φ_{t,0} ∘ φ_{0,t} = id`:
`‖z‖ ≤ ‖φ_{t,0}(0)‖ + C ‖φ_{0,t}(z)‖` (mean value inequality for `φ_{t,0}`), and `sup_{t∈[-1,2]} ‖φ_{t,0}(0)‖ < ∞`
by `IsVlasovCharacteristic.continuous` on the compact `[-1,2]`.  [~40 lines] -/
theorem ex_tail {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) (hM : MS f φ 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t ∈ I2, ∀ z : Phase, ‖z‖ ≤ A * (‖φ 0 t z‖ + 1) := by
  obtain ⟨C, hC⟩ := hM
  have h0 : (0 : ℝ) ∈ I2 := by norm_num [I2]
  obtain ⟨-, hφ⟩ := hC 0 h0
  have hcont := CoulombCutoff.IsVlasovCharacteristic.continuous (Or.inl rfl) hS.sol hS.char
  have hg : Continuous (fun t : ℝ => φ t 0 0) :=
    hcont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨1 + |K| + |C|, ?_, fun t ht z => ?_⟩
  · have := abs_nonneg K
    have := abs_nonneg C
    linarith
  obtain ⟨hsm, hbd⟩ := hφ t ht
  have hlip : ∀ w, ‖φ t 0 w - φ t 0 0‖ ≤ C * ‖w - 0‖ := fun w =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (f := φ t 0) (s := univ)
      (fun x _ => (hsm.differentiable one_ne_zero) x)
      (fun x _ => by
        rw [← norm_iteratedFDeriv_one]
        exact hbd 1 le_rfl le_rfl x)
      convex_univ (mem_univ w) (mem_univ 0)
  have hz : φ t 0 (φ 0 t z) = z := by
    rw [CoulombCutoff.IsVlasovCharacteristic.comp (Or.inl rfl) hS.sol hS.char t 0 t z,
      hS.char.self]
  have h1 := hlip (φ 0 t z)
  rw [hz, sub_zero] at h1
  have hKt : ‖φ t 0 0‖ ≤ K := hK t ht
  have h2 : ‖z‖ ≤ ‖z - φ t 0 0‖ + ‖φ t 0 0‖ := by
    have := norm_add_le (z - φ t 0 0) (φ t 0 0)
    simpa using this
  have hw := norm_nonneg (φ 0 t z)
  have hCw : C * ‖φ 0 t z‖ ≤ |C| * ‖φ 0 t z‖ := mul_le_mul_of_nonneg_right (le_abs_self C) hw
  nlinarith [abs_nonneg K, abs_nonneg C, le_abs_self K, mul_nonneg (abs_nonneg K) hw,
    mul_nonneg (abs_nonneg C) hw]

end RepulsiveChaos.ExampleSplit
