module

public import CoulombCutoff.Infra.VP.Transport
public import CoulombCutoff.Infra.VP.BoundsParts.Chain
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The bounds `eq:bounds` for the classical solution

Realises rev4 `eq:bounds` (R4.2.1, L271--295; infrastructure I4; nodes A.I4.4--A.I4.7): for a
solution `f` on `ℝ` with `f 0 = f_in` of the short class `IsShortDatum c M B`, and every `T ≥ 0`,
there are `c' > 0` and `C`, depending only on `ω, T, c, M, B`, such that for all `t ∈ [-1, T+1]`
`f_t(x,v) ≤ C e^{-c'|v|}`, `‖∇ log f_t‖, ‖∇² log f_t‖ ≤ C`, `‖E_t‖, ‖∇E_t‖, ‖∇²E_t‖ ≤ C`,
together with `f_t > 0` and `f_t ∈ C²` (needed to state them). Intermediate regularity of the
characteristic flow (`C²`, bounded derivatives; Hölder from the log-Lipschitz modulus) is split off.
Norms: `‖∇^k g‖` is `‖iteratedFDeriv ℝ k g x‖` (operator norm of the multilinear map).
Proved from the pieces of `Infra/VP/BoundsParts/` (route and plan in `harness/notes/A.I4.md`):
the bootstrap `vp_regularity_chain`, the zeroth-order bounds `vp_zeroth_order`, Liouville
`IsVlasovCharacteristic.measurePreserving_of_classical` and `lintegral_exp_moment_le`; open
dependencies there and in I3 (A.I3.3 log-Lipschitz, A.I3.5 Hölder gradient).
Differs from the paper: explicit quantifier order; `T ≥ 0` hypothesis; the paper's "`≲`" is `≤ C`;
time interval `[-1, T+1]` is available because solutions are on `ℝ` (deviation D1).

Main declarations: `vp_mass_eq_one` (mass conservation, REVIEW_FINDINGS F10), `velocity_decay`,
`velocity_exp_moment`, `characteristic_hasFDerivAt`, `characteristic_contDiff_two`,
`characteristic_inverse_holder`, `vpSolution_contDiff_two`, `norm_logGrad_le`,
`norm_selfField_C2_le`, `vp_bounds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Mass conservation (REVIEW_FINDINGS F10; A.I4.3 with `φ_{0,t}` pushing `f_t dz` to `f_0 dz`):
`∫ f_t = 1` for all `t ∈ ℝ`, if `f 0 = f_in` with `∫ f_in = 1` (here a short datum). Feeds
`SlicedBounds.mass`. -/
theorem vp_mass_eq_one {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {c M B : ℝ} {fin : Phase → ℝ}
    (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    (hf0 : f 0 = fin) (t : ℝ) : ∫ z, f t z = 1 := by
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω hf
  have hcont : ∀ a b, Continuous (φ a b) := fun a b =>
    (IsVlasovCharacteristic.continuous hω hf hφ).comp
      (by fun_prop : Continuous fun z : Phase => (a, b, z))
  have hinv : ∀ a b z, φ b a (φ a b z) = z := fun a b z => by
    rw [IsVlasovCharacteristic.comp hω hf hφ b a b z, hφ.self]
  let e : Phase ≃ₜ Phase :=
    { toFun := φ 0 t, invFun := φ t 0, left_inv := hinv 0 t, right_inv := hinv t 0,
      continuous_toFun := hcont 0 t, continuous_invFun := hcont t 0 }
  calc ∫ z, f t z = ∫ z, fin (φ 0 t z) := by
        congr 1; funext z; rw [← hf0, vpSolution_comp_characteristic hω hf hφ 0 t z]
    _ = ∫ z, fin z := (IsVlasovCharacteristic.measurePreserving_of_classical hω hf hφ 0 t).integral_comp
        e.measurableEmbedding fin
    _ = 1 := hfin.integral_eq_one

/-- Velocity decay `f_t(x,v) ≲ e^{-c'|v|}` on `[-1, T+1]` (A.I4.4; first line of `eq:bounds`).
Depends on the uniform field bound `vp_field_apriori_bound` (F32; `Infra/VP/AprioriBound.lean`),
which gives `sup_{|t| ≤ T+1} ‖E_t‖_∞ ≤ C(ω, T, c, M, B)` for every classical solution. -/
theorem velocity_decay {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {T : ℝ} (hT : 0 ≤ T) (c M B : ℝ) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ),
      IsShortDatum c M B fin → IsClassicalVPSolution ω f → f 0 = fin →
      ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z : Phase, f t z ≤ C * Real.exp (-(c' * ‖z.2‖)) := by
  by_cases hc : 0 < c
  swap
  · exact ⟨1, one_pos, 0, fun fin f hfin => absurd hfin.c_pos hc⟩
  obtain ⟨CE, P, Cρ, A₁, -, -, -, -, hZ⟩ := vp_zeroth_order hω T c M B
  refine ⟨c, hc, A₁, fun fin f hfin hf hf0 t ht z => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω hf
  exact (hZ fin f φ hfin hf hf0 hφ t ⟨by linarith [ht.1], ht.2⟩).2.2.1 z

/-- Propagation of the exponential velocity moment on `[-1, T+1]` (A.I4.4; rev4 L284; used for
`max_i |v_i| ≲ p`, L637): `∫ e^{c'|v|} f_t ≤ C`. Route: `f_t = f_in ∘ φ_{0,t}` and the measure
preserving flow give `∫ e^{c'|v|} f_t = ∫ e^{c'|V(t;0,z)|} f_in(z) dz`, and
`|V(t;0,z)| ≤ |v| + |t| sup ‖E‖` (`vp_field_apriori_bound`), so `c' = c` works. -/
theorem velocity_exp_moment {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {T : ℝ} (hT : 0 ≤ T) (c M B : ℝ) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ),
      IsShortDatum c M B fin → IsClassicalVPSolution ω f → f 0 = fin →
      ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
        ∫⁻ z, ENNReal.ofReal (Real.exp (c' * ‖z.2‖) * f t z) ≤ ENNReal.ofReal C := by
  by_cases hc : 0 < c
  swap
  · exact ⟨1, one_pos, 0, fun fin f hfin => absurd hfin.c_pos hc⟩
  obtain ⟨CE, P, Cρ, A₁, -, -, -, -, hZ⟩ := vp_zeroth_order hω T c M B
  refine ⟨c, hc, Real.exp (c * P) * M, fun fin f hfin hf hf0 t ht => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω hf
  have h0 : (0 : ℝ) ∈ Set.Icc (-(T + 1)) (T + 1) := ⟨by linarith, by linarith⟩
  exact lintegral_exp_moment_le hω hfin hf hf0 hφ
    (fun z => (hZ fin f φ hfin hf hf0 hφ 0 h0).2.1 t ⟨by linarith [ht.1], ht.2⟩ z)

/-- The characteristic flow is differentiable with uniformly bounded derivative on `[-1, T+1]²`
(A.I4.5; variation equation, `E ∈ C¹_b` from A.I3.5). -/
theorem characteristic_hasFDerivAt {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {T : ℝ} (hT : 0 ≤ T)
    (c M B : ℝ) :
    ∃ C : ℝ, ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase),
      IsShortDatum c M B fin → IsClassicalVPSolution ω f → f 0 = fin →
      IsVlasovCharacteristic ω f φ →
      ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z : Phase,
        DifferentiableAt ℝ (φ s t) z ∧ ‖fderiv ℝ (φ s t) z‖ ≤ C := by
  obtain ⟨α, C, -, -, -, hch⟩ := vp_regularity_chain hω hT c M B
  refine ⟨C, fun fin f φ hfin hf hf0 hφ s hs t ht z => ?_⟩
  obtain ⟨-, h2, h3, -⟩ := hch fin f φ hfin hf hf0 hφ s hs t ht
  exact ⟨(h2.differentiable two_ne_zero) z, (h3 z).1⟩

/-- The characteristic flow is `C²` with bounded first and second derivatives on `[-1, T+1]²`
(A.I4.5; needs `∇²E ∈ L^∞`, A.I4.7/A.I3.6; used for the second derivatives of `log f_t`). -/
theorem characteristic_contDiff_two {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {T : ℝ} (hT : 0 ≤ T)
    (c M B : ℝ) :
    ∃ C : ℝ, ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase),
      IsShortDatum c M B fin → IsClassicalVPSolution ω f → f 0 = fin →
      IsVlasovCharacteristic ω f φ →
      ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
        ContDiff ℝ 2 (φ s t) ∧ ∀ z : Phase,
          ‖fderiv ℝ (φ s t) z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (φ s t) z‖ ≤ C := by
  obtain ⟨α, C, -, -, -, hch⟩ := vp_regularity_chain hω hT c M B
  refine ⟨C, fun fin f φ hfin hf hf0 hφ s hs t ht => ?_⟩
  obtain ⟨-, h2, h3, -⟩ := hch fin f φ hfin hf hf0 hφ s hs t ht
  exact ⟨h2, h3⟩

/-- Hölder continuity of the flow and of its inverse from the log-Lipschitz modulus
`C r (1 + |log r|)` of the field (A.I4.5; the intermediate step of the paper's sketch):
there are `α ∈ (0, 1]` and `C` with `|φ_{s,t} z - φ_{s,t} z'| ≤ C |z - z'|^α` for `|z - z'| ≤ 1`,
and `φ_{t,s}` is a left inverse of `φ_{s,t}` (so the bound applies to the inverse flow). -/
theorem characteristic_inverse_holder {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {T : ℝ} (hT : 0 ≤ T)
    (c M B : ℝ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ C : ℝ, ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ)
      (φ : ℝ → ℝ → Phase → Phase),
      IsShortDatum c M B fin → IsClassicalVPSolution ω f → f 0 = fin →
      IsVlasovCharacteristic ω f φ →
      ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
        Function.LeftInverse (φ t s) (φ s t) ∧
        ∀ z z' : Phase, ‖z - z'‖ ≤ 1 → ‖φ s t z - φ s t z'‖ ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, C, hα, hα1, -, hch⟩ := vp_regularity_chain hω hT c M B
  refine ⟨α, hα, hα1.le, C, fun fin f φ hfin hf hf0 hφ s hs t ht =>
    ⟨fun z => ?_, (hch fin f φ hfin hf hf0 hφ s hs t ht).1⟩⟩
  rw [IsVlasovCharacteristic.comp hω hf hφ t s t z, hφ.self]

/-- `f_t ∈ C²` on `[-1, T+1]` (A.I4.5/A.I4.6: regularity needed to state `eq:bounds`), by
`f_t = f_0 ∘ φ_{0,t}` and the regularity of the flow. -/
theorem vpSolution_contDiff_two {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {T : ℝ} (hT : 0 ≤ T)
    (c M B : ℝ) (fin : Phase → ℝ) (f : ℝ → Phase → ℝ) (hfin : IsShortDatum c M B fin)
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) :
    ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ContDiff ℝ 2 (f t) := by
  intro t ht
  obtain ⟨α, C, -, -, -, hch⟩ := vp_regularity_chain hω hT c M B
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω hf
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  have he : f t = fin ∘ φ 0 t := funext fun z => by
    rw [Function.comp_apply, ← hf0, vpSolution_comp_characteristic hω hf hφ 0 t z]
  rw [he]
  exact hfin.contDiff.comp (hch fin f φ hfin hf hf0 hφ 0 h0 t ht).2.1

/-- `‖∇ log f_t‖, ‖∇² log f_t‖ ≲ 1` on `[-1, T+1]` (A.I4.6; second line of `eq:bounds`, transport
of `log f` along the flow). -/
theorem norm_logGrad_le {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {T : ℝ} (hT : 0 ≤ T) (c M B : ℝ) :
    ∃ C : ℝ, ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ),
      IsShortDatum c M B fin → IsClassicalVPSolution ω f → f 0 = fin →
      ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z : Phase,
        ‖fderiv ℝ (fun z => Real.log (f t z)) z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 2 (fun z => Real.log (f t z)) z‖ ≤ C := by
  obtain ⟨α, C, -, -, hC0, hch⟩ := vp_regularity_chain hω hT c M B
  refine ⟨|B| * C + 2 * |B| * (C ^ 2 + C), fun fin f hfin hf hf0 t ht z => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω hf
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  obtain ⟨-, h2, h3, -⟩ := hch fin f φ hfin hf hf0 hφ 0 h0 t ht
  have he : (fun z => Real.log (f t z)) = (fun y => Real.log (fin y)) ∘ φ 0 t :=
    funext fun z => by
      simp only [Function.comp_apply]
      rw [← hf0, vpSolution_comp_characteristic hω hf hφ 0 t z]
  rw [he]
  have hg : ContDiff ℝ 2 (fun y => Real.log (fin y)) :=
    hfin.contDiff.log fun y => (hfin.pos y).ne'
  obtain ⟨k1, k2⟩ := norm_iteratedFDeriv_two_comp_le hg h2 hfin.grad_log_le hfin.hess_log_le
    (fun z => (h3 z).1) (fun z => (h3 z).2) z
  have hB : B ≤ |B| := le_abs_self B
  have hB0 : 0 ≤ |B| := abs_nonneg B
  have hC2 : 0 ≤ C ^ 2 + C := add_nonneg (sq_nonneg C) hC0
  constructor
  · refine k1.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hB hC0, mul_nonneg hB0 hC2]
  · refine k2.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hB hC2, mul_nonneg hB0 hC0]

/-- `E_t ∈ C²` with `‖E_t‖, ‖∇E_t‖, ‖∇²E_t‖ ≲ 1` on `[-1, T+1]` (A.I4.7; the `C_b²` bound of
`eq:bounds`; Poisson estimates for `ρ_t` Hölder, A.I3.5/A.I3.6). -/
theorem norm_selfField_C2_le {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {T : ℝ} (hT : 0 ≤ T) (c M B : ℝ) :
    ∃ C : ℝ, ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ),
      IsShortDatum c M B fin → IsClassicalVPSolution ω f → f 0 = fin →
      ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ContDiff ℝ 2 (selfField ω f t) ∧
        ∀ k ≤ 2, ∀ x : Pos, ‖iteratedFDeriv ℝ k (selfField ω f t) x‖ ≤ C := by
  obtain ⟨α, C, -, -, -, hch⟩ := vp_regularity_chain hω hT c M B
  refine ⟨C, fun fin f hfin hf hf0 t ht => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω hf
  obtain ⟨-, -, -, h4, h5⟩ := hch fin f φ hfin hf hf0 hφ t ht t ht
  exact ⟨h4, h5⟩

/-- **`eq:bounds` (R4.2.1)**, the precise statement (uniform constants rest on
`vp_field_apriori_bound`, F32, via `velocity_decay`): for every `ω = ±1`, `T ≥ 0` and
`c, M, B` there are `c' > 0` and `C` (depending only on these) such that for every short datum
and every classical solution `f` with `f 0 = f_in`, for `t ∈ [-1, T+1]`: `f_t > 0`, `f_t ∈ C²`,
`E_t ∈ C²`, `f_t(x,v) ≤ C e^{-c'|v|}`, `∫ e^{c'|v|} f_t ≤ C`, `‖∇ log f_t‖, ‖∇² log f_t‖ ≤ C` and
`‖E_t‖, ‖∇E_t‖, ‖∇²E_t‖ ≤ C`. -/
theorem vp_bounds {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {T : ℝ} (hT : 0 ≤ T) (c M B : ℝ) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ),
      IsShortDatum c M B fin → IsClassicalVPSolution ω f → f 0 = fin →
      ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
        (∀ z, 0 < f t z) ∧ ContDiff ℝ 2 (f t) ∧ ContDiff ℝ 2 (selfField ω f t) ∧
        (∀ z : Phase, f t z ≤ C * Real.exp (-(c' * ‖z.2‖))) ∧
        ∫⁻ z, ENNReal.ofReal (Real.exp (c' * ‖z.2‖) * f t z) ≤ ENNReal.ofReal C ∧
        (∀ z : Phase, ‖fderiv ℝ (fun z => Real.log (f t z)) z‖ ≤ C ∧
          ‖iteratedFDeriv ℝ 2 (fun z => Real.log (f t z)) z‖ ≤ C) ∧
        ∀ k ≤ 2, ∀ x : Pos, ‖iteratedFDeriv ℝ k (selfField ω f t) x‖ ≤ C := by
  by_cases hc : 0 < c
  swap
  · exact ⟨1, one_pos, 0, fun fin f hfin => absurd hfin.c_pos hc⟩
  obtain ⟨CE, P, Cρ, A₁, -, -, -, -, hZ⟩ := vp_zeroth_order hω T c M B
  obtain ⟨Cl, hCl⟩ := norm_logGrad_le hω hT c M B
  obtain ⟨Ce, hCe⟩ := norm_selfField_C2_le hω hT c M B
  obtain ⟨C, hA, hM, hl, he⟩ : ∃ C : ℝ, A₁ ≤ C ∧ Real.exp (c * P) * M ≤ C ∧ Cl ≤ C ∧ Ce ≤ C :=
    ⟨max (max A₁ (Real.exp (c * P) * M)) (max Cl Ce), by simp [le_max_iff]⟩
  refine ⟨c, hc, C, fun fin f hfin hf hf0 t ht => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω hf
  have hJ : t ∈ Set.Icc (-(T + 1)) (T + 1) := ⟨by linarith [ht.1], ht.2⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-(T + 1)) (T + 1) := ⟨by linarith, by linarith⟩
  obtain ⟨hE2, hEk⟩ := hCe fin f hfin hf hf0 t ht
  refine ⟨vpSolution_pos hω hfin hf hf0 t, vpSolution_contDiff_two hω hT c M B fin f hfin hf hf0 t ht,
    hE2, fun z => ((hZ fin f φ hfin hf hf0 hφ t hJ).2.2.1 z).trans
      (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le),
    (lintegral_exp_moment_le hω hfin hf hf0 hφ
      (fun z => (hZ fin f φ hfin hf hf0 hφ 0 h0).2.1 t hJ z)).trans (ENNReal.ofReal_le_ofReal hM),
    fun z => ⟨(hCl fin f hfin hf hf0 t ht z).1.trans hl, (hCl fin f hfin hf hf0 t ht z).2.trans hl⟩,
    fun k hk x => (hEk k hk x).trans he⟩

end CoulombCutoff
