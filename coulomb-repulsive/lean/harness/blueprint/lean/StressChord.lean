import RepulsiveChaos.Stress.Correction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Blueprint statements: D4 (second conjunct of `stress_chord_bound`) and D5 (`pair_correction_bound`)

Statements only (`sorry` proofs). Proof sketches, sizes and the order of coding are in
`harness/blueprint/STRESS-CHORD.md`. Everything is stated for arbitrary `n`, `d` (so `n = 0, 1` and
`d = 0` are included), for `s ∈ [0, T]` (so `s = 0` is included) and for `H` a speed scale
(`speedScale p H`, so `1 ≤ H`). Constants are chosen before all data.

Parts: A generic absolutely continuous calculus; B elementary functions and frame sums;
C regularity of the paths; D the chord gap and the pointwise Jensen inequality;
E D4 (weighted integration by parts, assembly); F D5 (the correction functional).
-/

namespace RepulsiveChaos.StressChord

open MeasureTheory Set
open scoped ENNReal

/-! ## Part A. Absolutely continuous calculus (Mathlib has `AbsolutelyContinuousOnInterval`, its
FTC and integration by parts for real functions; vector-valued AC and a.e. derivatives from an
integral representation are not in Mathlib). -/

/-- (A1) A function with an integral representation `g t = g α + ∫_α^t γ` is absolutely continuous
(vector valued; `‖g x - g y‖ ≤ |G x - G y|` with `G = ∫ ‖γ‖` and `G` real AC). -/
theorem ac_of_integral_repr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g γ : ℝ → E} {α β : ℝ} (hαβ : α ≤ β) (hγ : IntervalIntegrable γ volume α β)
    (hg : ∀ t ∈ Icc α β, g t = g α + ∫ s in α..t, γ s) :
    AbsolutelyContinuousOnInterval g α β := by
  sorry

/-- (A2) Same hypotheses: `g' = γ` almost everywhere in the interior (Lebesgue differentiation,
`IntervalIntegrable.ae_hasDerivAt_integral`, and `g` agrees with the integral near interior points). -/
theorem hasDerivAt_ae_of_integral_repr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g γ : ℝ → E} {α β : ℝ} (hγ : IntervalIntegrable γ volume α β)
    (hg : ∀ t ∈ Icc α β, g t = g α + ∫ s in α..t, γ s) :
    ∀ᵐ t, t ∈ Ioo α β → HasDerivAt g (γ t) t := by
  sorry

/-- (A3) `C¹` function of an AC curve with values in the open set where it is `C¹`: AC
(`LocallyLipschitzOn.exists_lipschitzOnWith_of_compact` on the compact image, then
`LipschitzOnWith.comp_absolutelyContinuousOnInterval`). -/
theorem ac_comp_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {g : ℝ → E} {α β : ℝ} (hαβ : α ≤ β)
    (hg : AbsolutelyContinuousOnInterval g α β) (hmaps : ∀ t ∈ Icc α β, g t ∈ U) :
    AbsolutelyContinuousOnInterval (f ∘ g) α β := by
  sorry

/-- (A4) FTC with an explicit a.e. derivative (`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`
and `deriv f = f'` a.e.). -/
theorem ac_ftc {f f' : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hf : AbsolutelyContinuousOnInterval f α β)
    (hd : ∀ᵐ t, t ∈ Ioo α β → HasDerivAt f (f' t) t) :
    IntervalIntegrable f' volume α β ∧ ∫ t in α..β, f' t = f β - f α := by
  sorry

/-- (A5) Integration by parts for two AC functions with explicit a.e. derivatives. -/
theorem ac_ibp {f g f' g' : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hf : AbsolutelyContinuousOnInterval f α β) (hg : AbsolutelyContinuousOnInterval g α β)
    (hfd : ∀ᵐ t, t ∈ Ioo α β → HasDerivAt f (f' t) t)
    (hgd : ∀ᵐ t, t ∈ Ioo α β → HasDerivAt g (g' t) t) :
    IntervalIntegrable f' volume α β ∧ IntervalIntegrable g' volume α β ∧
      ∫ t in α..β, f t * g' t = f β * g β - f α * g α - ∫ t in α..β, f' t * g t := by
  sorry

/-- (A6) The double integration by parts of TeX L1586: `m = μ`, `D` the weight, `z` the gap.
`∫ m D z'' = [m D z' - m' D z] + ∫ (m'' D z + m' D' z - m D' z')`. -/
theorem double_ibp {m m1 m2 D D1 z z1 z2 : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hm : AbsolutelyContinuousOnInterval m α β) (hm1 : AbsolutelyContinuousOnInterval m1 α β)
    (hD : AbsolutelyContinuousOnInterval D α β) (hz : AbsolutelyContinuousOnInterval z α β)
    (hz1 : AbsolutelyContinuousOnInterval z1 α β)
    (hmd : ∀ᵐ t, t ∈ Ioo α β → HasDerivAt m (m1 t) t)
    (hm1d : ∀ᵐ t, t ∈ Ioo α β → HasDerivAt m1 (m2 t) t)
    (hDd : ∀ᵐ t, t ∈ Ioo α β → HasDerivAt D (D1 t) t)
    (hzd : ∀ᵐ t, t ∈ Ioo α β → HasDerivAt z (z1 t) t)
    (hz1d : ∀ᵐ t, t ∈ Ioo α β → HasDerivAt z1 (z2 t) t) :
    ∫ t in α..β, m t * D t * z2 t =
      (m β * D β * z1 β - m α * D α * z1 α) - (m1 β * D β * z β - m1 α * D α * z α)
        + ∫ t in α..β, (m2 t * D t * z t + m1 t * D1 t * z t - m t * D1 t * z1 t) := by
  sorry

/-! ## Part B. Elementary functions, frame sums, projections -/

/-- (B1) The weight `μ`: `μ = 1` and `μ' = μ'' = 0` for `r ≤ 1`, `1/(1+r) ≤ μ`, `r μ ≤ 2`,
`|μ'| ≤ C μ²`, `|μ''| ≤ C μ³`. -/
theorem stressMu_facts :
    ContDiff ℝ (⊤ : ℕ∞) stressMu ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      (r ≤ 1 → stressMu r = 1 ∧ deriv stressMu r = 0 ∧ deriv (deriv stressMu) r = 0) ∧
      1 / (1 + r) ≤ stressMu r ∧ r * stressMu r ≤ 2 ∧
      |deriv stressMu r| ≤ C * stressMu r ^ 2 ∧ |deriv (deriv stressMu) r| ≤ C * stressMu r ^ 3 := by
  sorry

/-- (B2) The cutoff `ψ`: smooth, `0 ≤ ψ ≤ 1`, `= 1` through speed `10`, `= 0` from `11`, bounded
gradient, which vanishes where `ψ` vanishes identically nearby and at `‖w‖ = 11`. -/
theorem stressPsi_facts :
    ContDiff ℝ (⊤ : ℕ∞) stressPsi ∧ (∀ w, 0 ≤ stressPsi w ∧ stressPsi w ≤ 1) ∧
      (∀ w : Pos, ‖w‖ ≤ 10 → stressPsi w = 1) ∧ (∀ w : Pos, 11 ≤ ‖w‖ → stressPsi w = 0) ∧
      (∀ w : Pos, 11 ≤ ‖w‖ → fderiv ℝ stressPsi w = 0) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖fderiv ℝ stressPsi w‖ ≤ C := by
  sorry

/-- (B3) The velocity weight `χ`: smooth, `0 < χ ≤ 1`, `|Dχ| ≤ χ`, `|D²χ| ≤ C χ`, `|D³χ| ≤ C χ`,
and the Harnack inequality `χ(w + δ) ≤ e^{‖δ‖} χ(w)`. -/
theorem velocityWeight_facts :
    ContDiff ℝ (⊤ : ℕ∞) velocityWeight ∧ (∀ w, 0 < velocityWeight w ∧ velocityWeight w ≤ 1) ∧
      (∀ w, ‖fderiv ℝ velocityWeight w‖ ≤ velocityWeight w) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖iteratedFDeriv ℝ 2 velocityWeight w‖ ≤ C * velocityWeight w ∧
        ‖iteratedFDeriv ℝ 3 velocityWeight w‖ ≤ C * velocityWeight w) ∧
      ∀ w δ : Pos, velocityWeight (w + δ) ≤ Real.exp ‖δ‖ * velocityWeight w := by
  sorry

/-- (B4) Frame sums (item (5)): `∑_b (1+|V-b|)^m χ(V-b) ≤ C_m` uniformly in the finite set of frames and
in `V` (a sum over all of `ℤ³` of a product of one-dimensional geometric bounds). Includes the empty set. -/
theorem frame_sum (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Finset Frame) (V : Pos),
      ∑ b ∈ F, (1 + ‖V - frameVec b‖) ^ m * velocityWeight (V - frameVec b) ≤ C := by
  sorry

/-- (B5) Strength of the force and stress against `μ`: `S_H ≤ 2 ℓ μ`, `ℓ μ² ≤ 4 F_H` for `r ≥ 1`,
and `ℓ ≤ λ`, `ℓ > 0` (for `1 ≤ H`). -/
theorem force_vs_mu {p : StressParams} (hp : p.Valid) {H : ℝ} (hH : 1 ≤ H) :
    ell p H ≤ p.lam ∧ 0 < ell p H ∧
      (∀ r : ℝ, 0 < r → dimStress p r / H ^ 2 ≤ 2 * ell p H * stressMu r) ∧
      ∀ r : ℝ, 1 ≤ r → ell p H * stressMu r ^ 2 ≤ 4 * (dimForce p r / H ^ 2) := by
  sorry

/-- (B6) Projections and space-time vectors have norm at most one (`‖(0,P x)‖ ≤ ‖x‖`,
`‖(1,P x)‖ ≤ 1 + ‖x‖`), for every `d` (including `d = 0`). -/
theorem projection_norms {d : ℕ} (P : CoordinateProj d) (x : Pos) (t : ℝ) :
    ‖projection P x‖ ≤ ‖x‖ ∧ ‖spaceTimeVector 0 (projection P x)‖ ≤ ‖x‖ ∧
      ‖spaceTimeVector t (projection P x)‖ ≤ |t| + ‖x‖ := by
  sorry

/-- (B7) `spaceTimeVector` is additive and linear in the space argument, and `(0,P ·)` is a
bounded linear map: `chord`, differences and `u`-derivatives commute with it. -/
theorem spaceTimeVector_linear {d : ℕ} (P : CoordinateProj d) (u : ℝ) (x y : Pos) :
    spaceTimeVector 0 (projection P (chord u x y)) =
      chord u (spaceTimeVector 0 (projection P x)) (spaceTimeVector 0 (projection P y)) ∧
    spaceTimeVector 1 (projection P (chord u x y)) =
      chord u (spaceTimeVector 1 (projection P x)) (spaceTimeVector 1 (projection P y)) := by
  sorry

/-- (B8) Cauchy-Schwarz for the Hessian of an admissible test: the Hessian is symmetric positive
semidefinite, so `|⟨Q x, y⟩| ≤ √(quad φ z x * quad φ z y)`, and `quad ≥ 0`. -/
theorem hessian_cauchy {m : ℕ} {φ : Space m → ℝ} (hφ : AdmissibleTest φ) (z x y : Space m) :
    0 ≤ quad φ z x ∧ |inner ℝ (fderiv ℝ (gradient φ) z x) y| ≤ Real.sqrt (quad φ z x * quad φ z y) := by
  sorry

/-- (B9) A convex 1-Lipschitz function has gradient of norm at most one (`‖gradient φ z‖ ≤ 1`
for `φ` differentiable); used for every `G`. -/
theorem norm_gradient_le {m : ℕ} {φ : Space m → ℝ} (hφ : AdmissibleTest φ) (z : Space m) :
    ‖gradient φ z‖ ≤ 1 := by
  sorry

/-! ## Part C. Regularity of the paths (item (1)).

Best form for the library: the integral representation `vel_ode` is turned once into
`scaledV a H τ i = scaledV a H 0 i + ∫_0^τ scaledAccel`; then (A1) gives AC, (A2) the a.e. derivative and
(A3) gives AC of every smooth function of the state. No `AbsolutelyContinuousOnInterval` fact about `v` is
assumed in `StressData`; no Fubini is needed. -/

/-- (C1) The scaled acceleration is interval integrable on `[0, H s]` (`‖dimAccel‖ ≤ n λ + ‖f‖`,
measurability from continuity of the positions and `ext_meas`). Here `n ≤ k` finite sums. -/
theorem scaledAccel_intervalIntegrable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    IntervalIntegrable (fun τ => scaledAccel p a H τ i) volume 0 (H * s) := by
  sorry

/-- (C2) Integral representation in the scaled time (`vel_ode` and `integral_comp_div`). -/
theorem scaledV_repr {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    ∀ τ ∈ Icc 0 (H * s),
      scaledV a H τ i = scaledV a H 0 i + ∫ σ in (0 : ℝ)..τ, scaledAccel p a H σ i := by
  sorry

/-- (C3) `scaledV` is AC, with a.e. derivative `scaledAccel` (A1, A2, C1, C2); `scaledX τ = x(τ/H)` is
`C¹` in the interior with derivative `scaledV` and Lipschitz (hence AC) on `[0, H s]`. -/
theorem path_regularity {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    AbsolutelyContinuousOnInterval (fun τ => scaledV a H τ i) 0 (H * s) ∧
    (∀ᵐ τ, τ ∈ Ioo 0 (H * s) →
      HasDerivAt (fun τ => scaledV a H τ i) (scaledAccel p a H τ i) τ) ∧
    AbsolutelyContinuousOnInterval (fun τ => a.x (τ / H) i) 0 (H * s) ∧
    (∀ τ ∈ Ioo 0 (H * s), HasDerivAt (fun τ => a.x (τ / H) i) (scaledV a H τ i) τ) ∧
    ContinuousOn (fun τ => scaledV a H τ i) (Icc 0 (H * s)) := by
  sorry

/-- (C4) The pair radius: `C¹` with `r' = ⟨n, W⟩`, `r' ` AC with a.e. derivative
`(‖W‖² - ⟨n,W⟩²)/r + ⟨n, W'⟩`, hence `r |r''| ≤ ‖W‖² + r ‖W'‖`; `n' = W^⊥ / r`. -/
theorem pair_radius_regularity {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) {i j : Fin n} (hij : i ≠ j) :
    (∀ τ ∈ Icc 0 (H * s), 0 < scaledR a H τ i j) ∧
    (∀ τ ∈ Ioo 0 (H * s), HasDerivAt (fun τ => scaledR a H τ i j)
      (inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)) τ) ∧
    AbsolutelyContinuousOnInterval (fun τ => inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)) 0 (H * s) ∧
    (∀ᵐ τ, τ ∈ Ioo 0 (H * s) → HasDerivAt (fun τ => inner ℝ (scaledN a H τ i j) (scaledW a H τ i j))
      ((‖scaledW a H τ i j‖ ^ 2 - inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) ^ 2) /
          scaledR a H τ i j +
        inner ℝ (scaledN a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j)) τ) ∧
    (∀ τ ∈ Ioo 0 (H * s), HasDerivAt (fun τ => scaledN a H τ i j)
      ((scaledR a H τ i j)⁻¹ • (scaledW a H τ i j -
        inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) • scaledN a H τ i j)) τ) := by
  sorry

/-! ## Part C'. Weights along the paths (item (2)) -/

/-- `V_u = (1-u) V_j + u V_i`. -/
noncomputable def Vu {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) (u : ℝ) : Pos :=
  chord u (scaledV a H τ i) (scaledV a H τ j)

/-- `χ_u = χ(V_u - b)`. -/
noncomputable def chiU {n : ℕ} (a : StressPaths n) (H : ℝ) (b : Frame) (i j : Fin n) (u τ : ℝ) : ℝ :=
  velocityWeight (Vu a H τ i j u - frameVec b)

/-- `|V_i'| + |V_j'|`. -/
noncomputable def accelSum {n : ℕ} (p : StressParams) (a : StressPaths n) (H τ : ℝ) (i j : Fin n) : ℝ :=
  ‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖

/-- Indicator of `‖W‖ ≤ 11` (the support of `ψ` and of its derivative). -/
noncomputable def ind11 {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) : ℝ :=
  if ‖scaledW a H τ i j‖ ≤ 11 then 1 else 0

/-- The weight `μ ψ χ_u`. -/
noncomputable def pairWt {n : ℕ} (a : StressPaths n) (H : ℝ) (b : Frame) (i j : Fin n) (u τ : ℝ) : ℝ :=
  stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) * chiU a H b i j u τ

/-- The majorant weight `μ 1_{‖W‖≤11} χ_u`. -/
noncomputable def pairInd {n : ℕ} (a : StressPaths n) (H : ℝ) (b : Frame) (i j : Fin n) (u τ : ℝ) : ℝ :=
  stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ

/-- (C5) Along a pair: `m = μ(r)` is `C¹`/AC with `m' = μ'(r) r'`, `m'` is AC with the explicit a.e.
derivative `m''`, and `r |m'| ≤ C μ ‖W‖`, `r |m''| ≤ C (1_{r ≥ 1} μ² ‖W‖² + μ ‖W'‖)`. -/
theorem mu_path :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
    ∀ {H s : ℝ}, speedScale p H → s ∈ Icc 0 p.T → ∀ {i j : Fin n}, i ≠ j →
    (∀ τ ∈ Ioo 0 (H * s), HasDerivAt (fun τ => stressMu (scaledR a H τ i j))
      (deriv stressMu (scaledR a H τ i j) * inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)) τ) ∧
    AbsolutelyContinuousOnInterval (fun τ => stressMu (scaledR a H τ i j)) 0 (H * s) ∧
    AbsolutelyContinuousOnInterval
      (fun τ => deriv stressMu (scaledR a H τ i j) * inner ℝ (scaledN a H τ i j) (scaledW a H τ i j))
      0 (H * s) ∧
    (∀ᵐ τ, τ ∈ Ioo 0 (H * s) → HasDerivAt
      (fun τ => deriv stressMu (scaledR a H τ i j) * inner ℝ (scaledN a H τ i j) (scaledW a H τ i j))
      (deriv (deriv stressMu) (scaledR a H τ i j) *
          inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) ^ 2 +
        deriv stressMu (scaledR a H τ i j) *
          ((‖scaledW a H τ i j‖ ^ 2 - inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) ^ 2) /
              scaledR a H τ i j +
            inner ℝ (scaledN a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j))) τ) ∧
    (∀ τ ∈ Ioo 0 (H * s), scaledR a H τ i j *
        |deriv stressMu (scaledR a H τ i j) * inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)| ≤
      C * stressMu (scaledR a H τ i j) * ‖scaledW a H τ i j‖) ∧
    (∀ τ ∈ Ioo 0 (H * s), scaledR a H τ i j *
        |deriv (deriv stressMu) (scaledR a H τ i j) *
            inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) ^ 2 +
          deriv stressMu (scaledR a H τ i j) *
            ((‖scaledW a H τ i j‖ ^ 2 - inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) ^ 2) /
                scaledR a H τ i j +
              inner ℝ (scaledN a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j))| ≤
      C * ((if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 * ‖scaledW a H τ i j‖ ^ 2
            else 0) + stressMu (scaledR a H τ i j) * accelSum p a H τ i j)) := by
  sorry

/-- (C6) The weight `D_u = ψ(W) χ_u` along a pair: AC with a.e. derivative
`D' = ψ'(W)[W'] χ_u + ψ(W) χ'(V_u - b)[V_u']`, and `|D'| ≤ C 1_{‖W‖≤11} χ_u (|V_i'|+|V_j'|)`. -/
theorem weight_path :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
    ∀ {H s : ℝ}, speedScale p H → s ∈ Icc 0 p.T → ∀ (b : Frame) (i j : Fin n), ∀ u ∈ Icc (0 : ℝ) 1,
    AbsolutelyContinuousOnInterval (fun τ => stressPsi (scaledW a H τ i j) * chiU a H b i j u τ)
      0 (H * s) ∧
    (∀ᵐ τ, τ ∈ Ioo 0 (H * s) → HasDerivAt
      (fun τ => stressPsi (scaledW a H τ i j) * chiU a H b i j u τ)
      (fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j) *
          chiU a H b i j u τ +
        stressPsi (scaledW a H τ i j) *
          fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b)
            (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j))) τ) ∧
    (∀ τ, |fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j) *
          chiU a H b i j u τ +
        stressPsi (scaledW a H τ i j) *
          fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b)
            (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j))| ≤
      C * ind11 a H τ i j * chiU a H b i j u τ * accelSum p a H τ i j) := by
  sorry

/-! ## Part D. The chord gap and the pointwise Jensen inequality (item (3), (4)) -/

section chord
variable {n d : ℕ}

/-- `Z_u = (1-u) Z_j + u Z_i`. -/
noncomputable def Zu (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame) (i j : Fin n)
    (u : ℝ) : Space (d + 1) :=
  chord u (frameZ a P H τ b i) (frameZ a P H τ b j)

/-- `h_u = Z_u' = (1-u) h_j + u h_i`. -/
noncomputable def Hu (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame) (i j : Fin n)
    (u : ℝ) : Space (d + 1) :=
  chord u (frameH a P H τ b i) (frameH a P H τ b j)

/-- `(0, P A)` for an acceleration `A` (the derivative of `h`). -/
noncomputable def accelVec (P : CoordinateProj d) (A : Pos) : Space (d + 1) :=
  spaceTimeVector 0 (projection P A)

/-- The Jensen gap `z = (1-u) φ(Z_j) + u φ(Z_i) - φ(Z_u)`. -/
noncomputable def chordGap (φ : Space (d + 1) → ℝ) (a : StressPaths n) (P : CoordinateProj d)
    (H : ℝ) (b : Frame) (i j : Fin n) (u τ : ℝ) : ℝ :=
  (1 - u) * φ (frameZ a P H τ b j) + u * φ (frameZ a P H τ b i) - φ (Zu a P H τ b i j u)

/-- `z'` as an explicit formula (defined for all `τ`, continuous on `[0, H s]`). -/
noncomputable def chordGap1 (φ : Space (d + 1) → ℝ) (a : StressPaths n) (P : CoordinateProj d)
    (H : ℝ) (b : Frame) (i j : Fin n) (u τ : ℝ) : ℝ :=
  (1 - u) * inner ℝ (gradient φ (frameZ a P H τ b j)) (frameH a P H τ b j) +
    u * inner ℝ (gradient φ (frameZ a P H τ b i)) (frameH a P H τ b i) -
    inner ℝ (gradient φ (Zu a P H τ b i j u)) (Hu a P H τ b i j u)

/-- `z''` as an explicit a.e. formula. -/
noncomputable def chordGap2 (p : StressParams) (φ : Space (d + 1) → ℝ) (a : StressPaths n)
    (P : CoordinateProj d) (H : ℝ) (b : Frame) (i j : Fin n) (u τ : ℝ) : ℝ :=
  (1 - u) * (quad φ (frameZ a P H τ b j) (frameH a P H τ b j) +
      inner ℝ (gradient φ (frameZ a P H τ b j)) (accelVec P (scaledAccel p a H τ j))) +
    u * (quad φ (frameZ a P H τ b i) (frameH a P H τ b i) +
      inner ℝ (gradient φ (frameZ a P H τ b i)) (accelVec P (scaledAccel p a H τ i))) -
    (chordK a P H τ b φ i j u +
      inner ℝ (gradient φ (Zu a P H τ b i j u))
        (chord u (accelVec P (scaledAccel p a H τ i)) (accelVec P (scaledAccel p a H τ j))))

/-- (D1) Bounds `0 ≤ z ≤ 2 r` (even `z ≤ 2u(1-u) r`), `|z'| ≤ 3 (1 + ‖V_u - b‖ + ‖W‖)` and
`‖Z_i - Z_j‖ ≤ r`, for a convex 1-Lipschitz `φ`; every `τ`, every `u ∈ [0,1]`. -/
theorem chordGap_bounds {φ : Space (d + 1) → ℝ} (hφ : ConvexLip φ) (hφd : Differentiable ℝ φ)
    (a : StressPaths n) (P : CoordinateProj d) (H : ℝ) (b : Frame) (i j : Fin n) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    ‖frameZ a P H τ b i - frameZ a P H τ b j‖ ≤ scaledR a H τ i j ∧
    0 ≤ chordGap φ a P H b i j u τ ∧
    chordGap φ a P H b i j u τ ≤ 2 * scaledR a H τ i j ∧
    |chordGap1 φ a P H b i j u τ| ≤
      3 * (1 + ‖Vu a H τ i j u - frameVec b‖ + ‖scaledW a H τ i j‖) := by
  sorry

/-- (D2) `z` is `C¹` in the interior with `z' = chordGap1` (chain rule for `φ ∘ Z_u`,
`Z_u` has derivative `h_u` by `hasDerivAt_frameZ`), and `z'` is AC with the a.e. derivative `chordGap2`
(A3 with the state `(V_i, V_j, x_i, x_j, τ)`, `φ` smooth, then product with the AC `h`'s). -/
theorem chordGap_derivatives (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d)
    {φ : Space (d + 1) → ℝ} (hφ : AdmissibleTest φ) (b : Frame) (i j : Fin n) (u : ℝ) :
    AbsolutelyContinuousOnInterval (chordGap φ a P H b i j u) 0 (H * s) ∧
    (∀ τ ∈ Ioo 0 (H * s), HasDerivAt (chordGap φ a P H b i j u) (chordGap1 φ a P H b i j u τ) τ) ∧
    AbsolutelyContinuousOnInterval (chordGap1 φ a P H b i j u) 0 (H * s) ∧
    (∀ᵐ τ, τ ∈ Ioo 0 (H * s) →
      HasDerivAt (chordGap1 φ a P H b i j u) (chordGap2 p φ a P H b i j u τ) τ) ∧
    ContinuousOn (fun τ => chordK a P H τ b φ i j u) (Icc 0 (H * s)) := by
  sorry

/-- (D3) The pointwise Jensen inequality (item (4)), an algebraic identity once `‖∇φ‖ ≤ 1`:
`K_u ≤ (1-u) K_j + u K_i - z'' + 2 (|V_i'| + |V_j'|)`, for every `τ`. -/
theorem chord_jensen (p : StressParams) {φ : Space (d + 1) → ℝ} (hφ : AdmissibleTest φ)
    (a : StressPaths n) (P : CoordinateProj d) (H : ℝ) (b : Frame) (i j : Fin n) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    chordK a P H τ b φ i j u ≤
      (1 - u) * quad φ (frameZ a P H τ b j) (frameH a P H τ b j) +
        u * quad φ (frameZ a P H τ b i) (frameH a P H τ b i) -
        chordGap2 p φ a P H b i j u τ + 2 * accelSum p a H τ i j := by
  sorry

end chord

/-! ## Part E. D4: the second conjunct of `stress_chord_bound` -/

section D4

/-- (E1) The weighted integration by parts for one frame, pair and `u` (item (6)):
`∫ μ ψ χ_u K_u ≤ e^{11} ∫ μ ψ (kin_i + kin_j) + C (end terms) + C ∫ pairInd (1+‖V_u-b‖) (|V_i'|+|V_j'|)
  + C ∫ 1_{r≥1,‖W‖≤11} μ² ‖W‖² χ_u`.
Proof: `chord_jensen`, `double_ibp` with `m = μ(r)` (C5), `D = ψ χ_u` (C6), `z` (D2), the bounds
`0 ≤ z ≤ 2r`, `|z'| ≤ 3(1+‖V_u-b‖+‖W‖)` (D1), B1-B3 (Harnack for the kinetic majorant). -/
theorem pair_chord_ibp :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ (P : CoordinateProj d) (H s : ℝ), speedScale p H → s ∈ Icc 0 p.T →
      ∀ (φ : Space (d + 1) → ℝ), AdmissibleTest φ → ∀ (b : Frame) (i j : Fin n), i ≠ j →
      ∀ u ∈ Icc (0 : ℝ) 1,
      ∫ τ in Icc 0 (H * s), pairWt a H b i j u τ * chordK a P H τ b φ i j u ≤
        Real.exp 11 * (∫ τ in Icc 0 (H * s), stressMu (scaledR a H τ i j) *
            stressPsi (scaledW a H τ i j) *
            (kineticTerm a P H τ b φ i + kineticTerm a P H τ b φ j)) +
          C * (pairInd a H b i j u 0 * (1 + ‖Vu a H 0 i j u - frameVec b‖) +
            pairInd a H b i j u (H * s) * (1 + ‖Vu a H (H * s) i j u - frameVec b‖)) +
          C * (∫ τ in Icc 0 (H * s), pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) *
              accelSum p a H τ i j) +
          C * (∫ τ in Icc 0 (H * s),
            (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
              ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j * chiU a H b i j u τ *
              (1 + ‖Vu a H τ i j u - frameVec b‖)) := by
  sorry

/-- (E2) The large-radius term (item (7)): `ℓ ∫_{r≥1, ‖W‖≤11} μ² ‖W‖² ≤ C 𝓦` in the scaled time, summed
over ordered pairs `i < j`; the weights `χ_u (1+‖V_u-b‖)` are removed by `frame_sum` before. -/
theorem large_radius_budgetW :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ (H s : ℝ), speedScale p H → s ∈ Icc 0 p.T →
      ell p H * ∫ τ in Icc 0 (H * s), ∑ i, ∑ j ∈ Finset.Ioi i,
          (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
            ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j ≤ C * budgetW p a s := by
  sorry

/-- (E3) Frame-summed weights (item (5) applied to the majorants): for a finite set of frames,
every `u ∈ [0,1]` and `τ`, `∑_b pairInd (1 + ‖V_u - b‖) ≤ C μ(r)` and `∑_b pairInd ≤ C μ(r)`,
with `pairInd ≤ μ ≤ 1`. -/
theorem pairInd_frame_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (a : StressPaths n) (H : ℝ) (F : Finset Frame) (i j : Fin n) (u τ : ℝ),
      ∑ b ∈ F, pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) ≤
        C * stressMu (scaledR a H τ i j) := by
  sorry

/-- (E4) The kinetic majorant (item (4), endpoint kinetic terms): with `μ ψ ≤ 1` and at most `n - 1 ≤ k`
partners, `∑_{i<j} μψ (kin_i + kin_j) ≤ k ∑_i kin_i`, and `∑_b ∫ ∑_i kin_i ≤ (actionFamily).toReal`
(`action_facts`: the action density is nonnegative and integrable and `actionFamily < ⊤`, so `toReal` is faithful; kinetic part ≤ density since the pressure part is `≥ 0`). -/
theorem kinetic_le_action {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d)
    (hc : c.Valid) :
    ∑ b ∈ c.frames, ∫ τ in Icc 0 (H * s), ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
          (kineticTerm a P H τ b (c.test b) i + kineticTerm a P H τ b (c.test b) j) ≤
      p.k * (actionFamily p a P H s c).toReal := by
  sorry

/-- (E5) Fubini form of `chordBudgetU`: `ℓ ∑_b ∑_{i<j} ∫_0^1 ∫_τ μ ψ χ_u K_u du`, all integrands continuous on the
compact rectangle `[0, H s] × [0, 1]` (`pressure_chord_kernel_integral_cont`-type facts), so the
`τ`-integral of the finite sum of `u`-integrals can be exchanged; nonnegative integrands, so no
integrability hypothesis is hidden. -/
theorem chordBudgetU_eq {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d)
    (hc : c.Valid) :
    chordBudgetU p a P H s c =
      ell p H * ∑ b ∈ c.frames, ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∫ u in Icc (0 : ℝ) 1,
        ∫ τ in Icc 0 (H * s), pairWt a H b i j u τ * chordK a P H τ b (c.test b) i j u := by
  sorry

/-- (E6) **Second conjunct of D4** (item (8), the assembly). Constants absolute. From `chordBudgetU_eq`,
`pair_chord_ibp` for every `(b,i,j,u)`, summation over `b` by `pairInd_frame_sum`, over pairs
(at most `k²` pairs for the boundary terms, `ℓ ≤ λ`), `stress_chord_first` for the acceleration term
(`∑_b` first), `large_radius_budgetW`, and `kinetic_le_action`. -/
theorem chord_budget_second :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      StressData p a → ∀ (P : CoordinateProj d) H s, speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      chordBudgetU p a P H s c ≤
        C * (p.lam * p.k * (actionFamily p a P H s c).toReal +
          p.lam * ((p.k : ℝ) ^ 2 + budgetB p a s + p.k * budgetE a s) + budgetW p a s) := by
  sorry

/-- (E7) `stress_chord_bound` from `stress_chord_first` (constant `1`, so any `C ≥ 1`) and
`chord_budget_second`. -/
theorem stress_chord_bound_of :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      StressData p a → ∀ (P : CoordinateProj d) H s, speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      (∫ τ in Icc 0 (H*s), ∑ i, ∑ j ∈ Finset.Ioi i,
        stressMu (scaledR a H τ i j)*(‖scaledAccel p a H τ i‖+‖scaledAccel p a H τ j‖)) ≤
        C/H*(budgetB p a s+p.k*budgetE a s) ∧
      chordBudgetU p a P H s c ≤
        C*(p.lam*p.k*(actionFamily p a P H s c).toReal +
          p.lam*((p.k:ℝ)^2+budgetB p a s+p.k*budgetE a s)+budgetW p a s) := by
  sorry

end D4


/-! ## Part F. D5: `pair_correction_bound`

The correction functional, for each frame `b` with test `φ = c.test b`, is
`Φ_b = Φ1 + Φ2`, `Φ1 = ∑_i ⟨A_b(V_i), ∇φ(Z_i)⟩`, `Φ2 = ∑_{i<j} c(r_ij) ci_ij`
with `ci_ij = ψ(W) ∫_0^1 ⟨D²A_b(V_u)[n,n], ∇φ(Z_u)⟩ du` (`correctionIntegrand`).
Then `density_b = Φ_b' - transition - (errors)` and the errors are bounded by the explicit
remainders `remA ... remE` below.  The test `φ` enters only through `‖∇φ‖ ≤ 1`, `Q ≥ 0` symmetric
and (qualitatively, never quantitatively) the bounded Hessian: no constant depends on `φ`.
-/

section D5
variable {n d : ℕ}

/-- `D²A_b(v)[x, y]` (second derivative of the local field `A_b`; `locSecond P b v x = locSecond2 P b v x x`). -/
noncomputable def locSecond2 (P : CoordinateProj d) (b : Frame) (v x y : Pos) : Space (d + 1) :=
  fderiv ℝ (fun w : Pos => fderiv ℝ (locA P b) w x) v y

/-- `n' = r⁻¹ (W - ⟨n, W⟩ n)`, the derivative of the unit vector `n_ij`. -/
noncomputable def nDot (a : StressPaths n) (H τ : ℝ) (i j : Fin n) : Pos :=
  (scaledR a H τ i j)⁻¹ • (scaledW a H τ i j -
    inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) • scaledN a H τ i j)

/-- The transverse relative velocity `W^⊥ = W - ⟨n, W⟩ n`. -/
noncomputable def perpW (a : StressPaths n) (H τ : ℝ) (i j : Fin n) : Pos :=
  scaledW a H τ i j - inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) • scaledN a H τ i j

/-- `⟨D²A(V_u)[n,n], ∇φ(Z_u)⟩`; `correctionIntegrand = ψ(W) ∫_0^1 ciInner du` (rfl). -/
noncomputable def ciInner (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (φ : Space (d + 1) → ℝ) (b : Frame) (i j : Fin n) (u : ℝ) : ℝ :=
  inner ℝ (locSecond P b (Vu a H τ i j u) (scaledN a H τ i j))
    (gradient φ (Zu a P H τ b i j u))

/-- The explicit `τ`-derivative of `ciInner` (chain rule: `V_u' = (1-u)V_j' + u V_i'`, `n'`, `Z_u' = h_u`). -/
noncomputable def ciInnerDeriv (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (φ : Space (d + 1) → ℝ) (b : Frame) (i j : Fin n) (u : ℝ) : ℝ :=
  inner ℝ (fderiv ℝ (fun v : Pos => locSecond P b v (scaledN a H τ i j)) (Vu a H τ i j u)
      (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j)))
      (gradient φ (Zu a P H τ b i j u)) +
    inner ℝ (locSecond2 P b (Vu a H τ i j u) (nDot a H τ i j) (scaledN a H τ i j) +
        locSecond2 P b (Vu a H τ i j u) (scaledN a H τ i j) (nDot a H τ i j))
      (gradient φ (Zu a P H τ b i j u)) +
    inner ℝ (locSecond P b (Vu a H τ i j u) (scaledN a H τ i j))
      (fderiv ℝ (gradient φ) (Zu a P H τ b i j u) (Hu a P H τ b i j u))

/-- Derivative of `τ ↦ correctionIntegrand`: `ψ'(W)[W'] ∫ ciInner + ψ(W) ∫ ciInnerDeriv`. -/
noncomputable def ciDeriv (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (φ : Space (d + 1) → ℝ) (b : Frame) (i j : Fin n) : ℝ :=
  fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j) *
      (∫ u in Icc (0 : ℝ) 1, ciInner a P H τ φ b i j u) +
    stressPsi (scaledW a H τ i j) * ∫ u in Icc (0 : ℝ) 1, ciInnerDeriv p a P H τ φ b i j u

/-- `Φ1 = ∑_i ⟨A_b(V_i), ∇φ(Z_i)⟩`. -/
noncomputable def corrPhi1 (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (φ : Space (d + 1) → ℝ) : ℝ :=
  ∑ i, inner ℝ (locA P b (scaledV a H τ i)) (gradient φ (frameZ a P H τ b i))

/-- `Φ2 = ∑_{i<j} c(r_ij) ci_ij`. -/
noncomputable def corrPhi2 (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (c : FrameTests d) (b : Frame) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, correctionC p H (scaledR a H τ i j) * correctionIntegrand a P H τ c b i j

/-- `Φ_b = Φ1 + Φ2`. -/
noncomputable def corrPhi (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (c : FrameTests d) (b : Frame) : ℝ :=
  corrPhi1 a P H τ b (c.test b) + corrPhi2 p a P H τ c b

/-- The pair part of `Φ_b'`: force term, `c' r' ci`, `c ci'`. -/
noncomputable def pairDeriv (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (c : FrameTests d) (b : Frame) (i j : Fin n) : ℝ :=
  scaledForce p a H τ i j *
      (inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledN a H τ i j))
          (gradient (c.test b) (frameZ a P H τ b i)) -
        inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ j) (scaledN a H τ i j))
          (gradient (c.test b) (frameZ a P H τ b j))) +
    deriv (correctionC p H) (scaledR a H τ i j) *
        inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) * correctionIntegrand a P H τ c b i j +
      correctionC p H (scaledR a H τ i j) * ciDeriv p a P H τ (c.test b) b i j

/-- The external-force part of `Φ1'`. -/
noncomputable def extDeriv (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (c : FrameTests d) (b : Frame) : ℝ :=
  ∑ i, inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) ((H ^ 2)⁻¹ • a.f (τ / H) i))
    (gradient (c.test b) (frameZ a P H τ b i))

/-- The explicit derivative of `Φ_b`. -/
noncomputable def corrDeriv (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (c : FrameTests d) (b : Frame) : ℝ :=
  (∑ i, kineticTerm a P H τ b (c.test b) i) + extDeriv p a P H τ c b +
    ∑ i, ∑ j ∈ Finset.Ioi i, pairDeriv p a P H τ c b i j

/-- One summand of the integrand of `transitionIntegral`. -/
noncomputable def transitionIntegrand (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (c : FrameTests d) (b : Frame) (i j : Fin n) : ℝ :=
  (1 + 1 / (2 - p.sigma)) * ell p H *
    (deriv stressTheta (scaledR a H τ i j) * inner ℝ (scaledW a H τ i j) (scaledN a H τ i j) *
      correctionIntegrand a P H τ c b i j)

/-- Weights `χ_i (1 + ‖V_i - b‖)` and `Θ_ij = ∫_0^1 χ_u (1 + ‖V_u - b‖) du`. -/
noncomputable def wtI (a : StressPaths n) (H : ℝ) (b : Frame) (i : Fin n) (τ : ℝ) : ℝ :=
  frameChi a H τ b i * (1 + ‖scaledV a H τ i - frameVec b‖)

/-- `Θ_ij`. -/
noncomputable def thetaW (a : StressPaths n) (H : ℝ) (b : Frame) (i j : Fin n) (τ : ℝ) : ℝ :=
  ∫ u in Icc (0 : ℝ) 1, chiU a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖)

/-- Remainder A: `ℓ μ ψ ∫ χ_u K_u du` (exactly the integrand of `chordBudgetU`). -/
noncomputable def remA (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (φ : Space (d + 1) → ℝ) (b : Frame) (i j : Fin n) : ℝ :=
  ell p H * (stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
    ∫ u in Icc (0 : ℝ) 1, chiU a H b i j u τ * chordK a P H τ b φ i j u)

/-- Remainder B: acceleration terms `ℓ μ 1_{‖W‖≤11} (|V_i'|+|V_j'|) Θ`. -/
noncomputable def remB (p : StressParams) (a : StressPaths n) (H τ : ℝ) (b : Frame) (i j : Fin n) : ℝ :=
  ell p H * stressMu (scaledR a H τ i j) * ind11 a H τ i j * accelSum p a H τ i j *
    thetaW a H b i j τ

/-- Remainder C: transverse velocity `F_H ‖W^⊥‖ 1_{‖W‖≤11} Θ`. -/
noncomputable def remC (p : StressParams) (a : StressPaths n) (H τ : ℝ) (b : Frame) (i j : Fin n) : ℝ :=
  scaledForce p a H τ i j * ‖perpW a H τ i j‖ * ind11 a H τ i j * thetaW a H b i j τ

/-- Remainder D: fast pairs `F_H ‖W‖ 1_{‖W‖≥10} (wt_i + wt_j)`. -/
noncomputable def remD (p : StressParams) (a : StressPaths n) (H τ : ℝ) (b : Frame) (i j : Fin n) : ℝ :=
  scaledForce p a H τ i j * ‖scaledW a H τ i j‖ * (if 10 ≤ ‖scaledW a H τ i j‖ then 1 else 0) *
    (wtI a H b i τ + wtI a H b j τ)

/-- Remainder E: external forces `wt_i ‖f_i‖ / H²`. -/
noncomputable def remE (a : StressPaths n) (H : ℝ) (b : Frame) (i : Fin n) (τ : ℝ) : ℝ :=
  wtI a H b i τ * ‖a.f (τ / H) i‖ / H ^ 2

/-! ### F-I. The local field `A_b` -/

/-- (F1) Exact formulas and uniform bounds for `A_b(v) = χ(v-b) (1, P(v-b))`:
`DA[x] = Dχ[x] h + χ (0,Px)`, `D²A[x,y] = D²χ[y,x] h + Dχ[x] (0,Py) + Dχ[y] (0,Px)`, `A` is `C^∞`,
and for `k = 1,2,3`, `‖D^k A(v)‖ ≤ C χ(v-b) (1+‖v-b‖)` with `C` independent of `d, P, b`. -/
theorem locA_facts :
    (∀ {d : ℕ} (P : CoordinateProj d) (b : Frame), ContDiff ℝ (⊤ : ℕ∞) (locA P b)) ∧
    (∀ {d : ℕ} (P : CoordinateProj d) (b : Frame) (v x : Pos),
      fderiv ℝ (locA P b) v x =
        fderiv ℝ velocityWeight (v - frameVec b) x •
            spaceTimeVector 1 (projection P (v - frameVec b)) +
          velocityWeight (v - frameVec b) • spaceTimeVector 0 (projection P x)) ∧
    (∀ {d : ℕ} (P : CoordinateProj d) (b : Frame) (v x y : Pos),
      locSecond2 P b v x y =
        fderiv ℝ (fderiv ℝ velocityWeight) (v - frameVec b) y x •
            spaceTimeVector 1 (projection P (v - frameVec b)) +
          fderiv ℝ velocityWeight (v - frameVec b) x • spaceTimeVector 0 (projection P y) +
          fderiv ℝ velocityWeight (v - frameVec b) y • spaceTimeVector 0 (projection P x)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℕ} (P : CoordinateProj d) (b : Frame) (v x y z : Pos),
      ‖locA P b v‖ ≤ velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) ∧
      ‖fderiv ℝ (locA P b) v x‖ ≤ C * velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) * ‖x‖ ∧
      ‖locSecond2 P b v x y‖ ≤ C * velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) * ‖x‖ * ‖y‖ ∧
      ‖fderiv ℝ (fun w : Pos => locSecond2 P b w x y) v z‖ ≤
        C * velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) * ‖x‖ * ‖y‖ * ‖z‖ := by
  sorry

/-- (F2) The Hessian `Q = D(∇φ)` of an admissible test is symmetric: `⟨Q x, y⟩ = ⟨Q y, x⟩`
(`ContDiffAt.isSymmSndFDerivAt`, `gradient` via `toDual`), and `quad φ z x = ⟨Q x, x⟩`. -/
theorem hessian_symm {m : ℕ} {φ : Space m → ℝ} (hφ : AdmissibleTest φ) (z x y : Space m) :
    inner ℝ (fderiv ℝ (gradient φ) z x) y = inner ℝ (fderiv ℝ (gradient φ) z y) x := by
  sorry

/-- (F3) The interpolation identity (the `u`-derivative of `⟨DA(V_u)[n], ∇φ(Z_u)⟩`, `V_i - V_j = W`,
`Z_i - Z_j = r (0, P n)`, `frameP = (0, P n)`): for `i ≠ j` with `r > 0`,
`⟨DA(V_i)[n],G_i⟩ - ⟨DA(V_j)[n],G_j⟩ = ∫_0^1 (D²A(V_u)[n,W]·G_u + r DA(V_u)[n]·Q_u p) du`. -/
theorem force_interpolation (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    {φ : Space (d + 1) → ℝ} (hφ : AdmissibleTest φ) {i j : Fin n} (hr : 0 < scaledR a H τ i j) :
    inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledN a H τ i j))
          (gradient φ (frameZ a P H τ b i)) -
        inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ j) (scaledN a H τ i j))
          (gradient φ (frameZ a P H τ b j)) =
      ∫ u in Icc (0 : ℝ) 1,
        (inner ℝ (locSecond2 P b (Vu a H τ i j u) (scaledN a H τ i j) (scaledW a H τ i j))
            (gradient φ (Zu a P H τ b i j u)) +
          scaledR a H τ i j * inner ℝ (fderiv ℝ (locA P b) (Vu a H τ i j u) (scaledN a H τ i j))
            (fderiv ℝ (gradient φ) (Zu a P H τ b i j u) (frameP a P H τ i j))) := by
  sorry

/-- (F4) Exact decomposition of the pair term of `Φ_b'` (for `i ≠ j`, `r > 0`, `1 ≤ H`, `p.Valid`):
`pairDeriv = transitionIntegrand + pressureTerm + E1 + E2 + E3 + E4` with the four error terms
below.  Proof: `force_interpolation` on the `ψ` part, bilinearity `D²A[n,W] = ⟨n,W⟩ D²A[n,n] + D²A[n,W^⊥]`,
radial cancellation `c' + F_H = (1+1/(2-σ)) ℓ θ'` (`correction_primitive_facts`), the formula for `DA[n]`
(F1) and `scaledStress = r scaledForce`, symmetry (F2), and `frameP = (0,P n)`, `chord u V_i V_j = Vu`. -/
theorem pair_decomp (p : StressParams) (hp : p.Valid) (a : StressPaths n) (P : CoordinateProj d)
    {H : ℝ} (hH : 1 ≤ H) (τ : ℝ) (c : FrameTests d) (hc : c.Valid) {b : Frame} (hb : b ∈ c.frames)
    {i j : Fin n} (hij : i ≠ j) (hr : 0 < scaledR a H τ i j) :
    pairDeriv p a P H τ c b i j =
      transitionIntegrand p a P H τ c b i j + pressureTerm p a P H τ b (c.test b) i j +
        -- E1: transverse part of the interpolated force
        stressPsi (scaledW a H τ i j) * scaledForce p a H τ i j *
          (∫ u in Icc (0 : ℝ) 1, inner ℝ
            (locSecond2 P b (Vu a H τ i j u) (scaledN a H τ i j) (perpW a H τ i j))
            (gradient (c.test b) (Zu a P H τ b i j u))) +
        -- E2: the `Dχ` part of `DA[n]` against `Q p`
        stressPsi (scaledW a H τ i j) * scaledStress p a H τ i j *
          (∫ u in Icc (0 : ℝ) 1,
            fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b) (scaledN a H τ i j) *
              inner ℝ (Hu a P H τ b i j u)
                (fderiv ℝ (gradient (c.test b)) (Zu a P H τ b i j u) (frameP a P H τ i j))) +
        -- E3: the force term where `ψ < 1`
        (1 - stressPsi (scaledW a H τ i j)) * scaledForce p a H τ i j *
          (inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledN a H τ i j))
              (gradient (c.test b) (frameZ a P H τ b i)) -
            inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ j) (scaledN a H τ i j))
              (gradient (c.test b) (frameZ a P H τ b j))) +
        -- E4: the derivative of the correction
        correctionC p H (scaledR a H τ i j) * ciDeriv p a P H τ (c.test b) b i j := by
  sorry

/-- (F5) Bounds of `E1`, `E3` (`‖∇φ‖ ≤ 1`, F1, `0 ≤ ψ ≤ 1`, `ψ = 0` for `‖W‖ ≥ 11`, `(1-ψ) = 0` for
`‖W‖ ≤ 10`, `F_H ≤ F_H ‖W‖ / 10` there): `|E1| ≤ C remC`, `|E3| ≤ C remD`. -/
theorem E1_E3_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n d : ℕ} (p : StressParams) (hp : p.Valid) (a : StressPaths n)
      (P : CoordinateProj d) {H : ℝ} (hH : 1 ≤ H) (τ : ℝ) (c : FrameTests d) (hc : c.Valid)
      {b : Frame} (hb : b ∈ c.frames) {i j : Fin n} (hr : 0 < scaledR a H τ i j),
      |stressPsi (scaledW a H τ i j) * scaledForce p a H τ i j *
          (∫ u in Icc (0 : ℝ) 1, inner ℝ
            (locSecond2 P b (Vu a H τ i j u) (scaledN a H τ i j) (perpW a H τ i j))
            (gradient (c.test b) (Zu a P H τ b i j u)))| ≤ C * remC p a H τ b i j ∧
      |(1 - stressPsi (scaledW a H τ i j)) * scaledForce p a H τ i j *
          (inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledN a H τ i j))
              (gradient (c.test b) (frameZ a P H τ b i)) -
            inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ j) (scaledN a H τ i j))
              (gradient (c.test b) (frameZ a P H τ b j)))| ≤ C * remD p a H τ b i j := by
  sorry

/-- (F6) The Cauchy-Schwarz/absorption step: for every `α > 0` there are `C` and `Cα` (absolute, resp.
depending on `α`) with `|E2| + |E4| ≤ α · pressureTerm + Cα remA + C (remB + remC)`.
Proof: `|c| ≤ 12 S_H ≤ 24 ℓ μ` (`correction_primitive_facts`, B5); `D²A[n,n] = D²χ[n,n] h_u + 2 Dχ[n] p` (F1)
so `⟨D²A[n,n], Q_u h_u⟩ ≤ C χ_u K_u + 2 χ_u √(pQp) √K_u` (`hessian_cauchy`, `|Dχ| ≤ χ`), and similarly for
`E2`; `2 xy ≤ ε x² + y²/ε`; the `ψ'`, `D³A`, `n'` terms are bounded by `remB`, `remC` using `|n'| = ‖W^⊥‖ / r`,
`|c| ≤ 12 r F_H`, `‖V_u'‖ ≤ |V_i'|+|V_j'|`, `‖Dψ‖ ≤ C 1_{‖W‖≤11}`. -/
theorem E2_E4_bound (alpha : ℝ) (halpha : 0 < alpha) :
    ∃ Ca C : ℝ, 0 ≤ Ca ∧ 0 ≤ C ∧ ∀ {n d : ℕ} (p : StressParams) (hp : p.Valid) (a : StressPaths n)
      (P : CoordinateProj d) {H : ℝ} (hH : 1 ≤ H) (τ : ℝ) (c : FrameTests d) (hc : c.Valid)
      {b : Frame} (hb : b ∈ c.frames) {i j : Fin n} (hr : 0 < scaledR a H τ i j),
      |stressPsi (scaledW a H τ i j) * scaledStress p a H τ i j *
          (∫ u in Icc (0 : ℝ) 1,
            fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b) (scaledN a H τ i j) *
              inner ℝ (Hu a P H τ b i j u)
                (fderiv ℝ (gradient (c.test b)) (Zu a P H τ b i j u) (frameP a P H τ i j)))| +
        |correctionC p H (scaledR a H τ i j) * ciDeriv p a P H τ (c.test b) b i j| ≤
      alpha * pressureTerm p a P H τ b (c.test b) i j + Ca * remA p a P H τ (c.test b) b i j +
        C * (remB p a H τ b i j + remC p a H τ b i j) := by
  sorry

/-- (F7) The pointwise inequality (F4-F6): for `α > 0` there are absolute-in-data constants with
`pressureTerm ≤ pairDeriv - transitionIntegrand + α pressureTerm + Cα remA + C (remB + remC + remD)`. -/
theorem pair_pressure_le (alpha : ℝ) (halpha : 0 < alpha) :
    ∃ Ca C : ℝ, 0 ≤ Ca ∧ 0 ≤ C ∧ ∀ {n d : ℕ} (p : StressParams) (hp : p.Valid) (a : StressPaths n)
      (P : CoordinateProj d) {H : ℝ} (hH : 1 ≤ H) (τ : ℝ) (c : FrameTests d) (hc : c.Valid)
      {b : Frame} (hb : b ∈ c.frames) {i j : Fin n} (hij : i ≠ j) (hr : 0 < scaledR a H τ i j),
      pressureTerm p a P H τ b (c.test b) i j ≤
        pairDeriv p a P H τ c b i j - transitionIntegrand p a P H τ c b i j +
          alpha * pressureTerm p a P H τ b (c.test b) i j +
          Ca * remA p a P H τ (c.test b) b i j + C * (remB p a H τ b i j + remC p a H τ b i j +
            remD p a H τ b i j) := by
  sorry

/-- (F8) Splitting the velocity derivative: `∑_i ⟨DA(V_i)[V_i'], G_i⟩ = extDeriv +
∑_{i<j} F_H (⟨DA(V_i)[n],G_i⟩ - ⟨DA(V_j)[n],G_j⟩)`, with `V_i' = scaledAccel`, `dimAccel = ∑_{j≠i} F n_ij + f_i`,
`n_ji = -n_ij` (all pairs `r > 0`), `sum_pairs_reindex`. -/
theorem phi1_velocity_split (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) {H : ℝ}
    (hH : 1 ≤ H) (τ : ℝ) (c : FrameTests d) (b : Frame)
    (hd : ∀ i j, i ≠ j → 0 < scaledR a H τ i j) :
    (∑ i, inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledAccel p a H τ i))
        (gradient (c.test b) (frameZ a P H τ b i))) =
      extDeriv p a P H τ c b +
        ∑ i, ∑ j ∈ Finset.Ioi i, scaledForce p a H τ i j *
          (inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledN a H τ i j))
              (gradient (c.test b) (frameZ a P H τ b i)) -
            inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ j) (scaledN a H τ i j))
              (gradient (c.test b) (frameZ a P H τ b j))) := by
  sorry

/-! ### F-II. Regularity of `Φ_b` -/

/-- (F9) `Φ1` is AC with a.e. derivative `∑_i kin_i + ∑_i ⟨DA(V_i)[V_i'], G_i⟩` (A3, A4, C3, `locA_facts`;
`⟨A(V_i), Q_i h_i⟩ = χ_i ⟨h_i, Q_i h_i⟩ = kin_i`). -/
theorem phi1_ac_deriv (p : StressParams) (a : StressPaths n) (ha : StressData p a) (P : CoordinateProj d)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) {φ : Space (d + 1) → ℝ}
    (hφ : AdmissibleTest φ) (b : Frame) :
    AbsolutelyContinuousOnInterval (fun τ => corrPhi1 a P H τ b φ) 0 (H * s) ∧
    ∀ᵐ τ, τ ∈ Ioo 0 (H * s) → HasDerivAt (fun τ => corrPhi1 a P H τ b φ)
      ((∑ i, kineticTerm a P H τ b φ i) +
        ∑ i, inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledAccel p a H τ i))
          (gradient φ (frameZ a P H τ b i))) τ := by
  sorry

/-- (F10) `τ ↦ correctionIntegrand` is AC with a.e. derivative `ciDeriv` (the inner state is
`(V_i, V_j, n, Z_i, Z_j)` and the integrand is `C^1` in it jointly with `u`, so the `u`-integral is `C^1` in
the state by `ContDiff.parametric_intervalIntegral`; chain rule with the AC path; `n` is `C¹` on `r > 0`). -/
theorem ci_ac_deriv (p : StressParams) (a : StressPaths n) (ha : StressData p a) (P : CoordinateProj d)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d) (hc : c.Valid)
    {b : Frame} (hb : b ∈ c.frames) {i j : Fin n} (hij : i ≠ j) :
    AbsolutelyContinuousOnInterval (fun τ => correctionIntegrand a P H τ c b i j) 0 (H * s) ∧
    ∀ᵐ τ, τ ∈ Ioo 0 (H * s) → HasDerivAt (fun τ => correctionIntegrand a P H τ c b i j)
      (ciDeriv p a P H τ (c.test b) b i j) τ := by
  sorry

/-- (F11) `Φ2` is AC with a.e. derivative `∑_{i<j} (c'(r) ⟨n,W⟩ ci + c ci')` (product of the AC functions
`c(r)` (A3, `c ∈ C¹(0,∞)`) and `ci` (F10)). -/
theorem phi2_ac_deriv (p : StressParams) (a : StressPaths n) (ha : StressData p a) (P : CoordinateProj d)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d) (hc : c.Valid)
    {b : Frame} (hb : b ∈ c.frames) :
    AbsolutelyContinuousOnInterval (fun τ => corrPhi2 p a P H τ c b) 0 (H * s) ∧
    ∀ᵐ τ, τ ∈ Ioo 0 (H * s) → HasDerivAt (fun τ => corrPhi2 p a P H τ c b)
      (∑ i, ∑ j ∈ Finset.Ioi i,
        (deriv (correctionC p H) (scaledR a H τ i j) *
            inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) * correctionIntegrand a P H τ c b i j +
          correctionC p H (scaledR a H τ i j) * ciDeriv p a P H τ (c.test b) b i j)) τ := by
  sorry

/-- (F12) `Φ_b` is AC and `Φ_b' = corrDeriv` a.e. (F8, F9, F11, `Finset.sum_add_distrib`). -/
theorem corrPhi_ac_deriv (p : StressParams) (a : StressPaths n) (ha : StressData p a) (P : CoordinateProj d)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d) (hc : c.Valid)
    {b : Frame} (hb : b ∈ c.frames) :
    AbsolutelyContinuousOnInterval (fun τ => corrPhi p a P H τ c b) 0 (H * s) ∧
    ∀ᵐ τ, τ ∈ Ioo 0 (H * s) →
      HasDerivAt (fun τ => corrPhi p a P H τ c b) (corrDeriv p a P H τ c b) τ := by
  sorry

/-! ### F-III. Budgets of the remainders and of the boundary terms -/

/-- (F13) Frame sum of `Θ` and `wt`: `∑_b Θ_ij ≤ C`, `∑_b wt_i ≤ C` (`frame_sum`, exchange of a finite sum and
the `u`-integral of a continuous function). -/
theorem theta_frame_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (a : StressPaths n) (H : ℝ) (F : Finset Frame) (i j : Fin n) (τ : ℝ),
      ∑ b ∈ F, thetaW a H b i j τ ≤ C ∧ ∑ b ∈ F, wtI a H b i τ ≤ C := by
  sorry

/-- (F14) Boundary terms: `∑_b |Φ_b(τ)| ≤ C (k + λ k²)` for `τ ∈ [0, H s]`
(`|Φ1| ≤ ∑_i wt_i`, `|Φ2| ≤ ∑_{i<j} 12 S_H ψ ‖D²A‖ ... ≤ C ℓ μ Θ_ij`, `ℓ ≤ λ`, F13, `n ≤ k`). -/
theorem phi_boundary :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ (P : CoordinateProj d) {H s : ℝ}, speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid → ∀ τ ∈ Icc 0 (H * s),
      ∑ b ∈ c.frames, |corrPhi p a P H τ c b| ≤ C * (p.k + p.lam * (p.k : ℝ) ^ 2) := by
  sorry

/-- (F15) `remB`: `∫ ∑_b ∑_{i<j} remB ≤ C λ (𝓑 + k E)` (F13, `ℓ μ ≤ λ μ`, `stress_chord_first`, `1/H ≤ 1`),
with integrability of the integrand (`accelSum` integrable by C1, rest bounded measurable). -/
theorem remB_budget :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ {H s : ℝ}, speedScale p H → s ∈ Icc 0 p.T → ∀ c : FrameTests d,
      IntegrableOn (fun τ => ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, remB p a H τ b i j)
        (Icc 0 (H * s)) ∧
      ∫ τ in Icc 0 (H * s), ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, remB p a H τ b i j ≤
        C * p.lam * (budgetB p a s + p.k * budgetE a s) := by
  sorry

/-- (F16) `remC`, `remD`: `∫ ∑_b ∑_{i<j} (remC + remD) ≤ C (budgetT + budgetW)`.  Proof: `F_H dτ = (F/H) dt`;
for `‖w‖ ≤ 1`: `F_H ‖W^⊥‖ dτ = F ‖w^⊥‖ dt / H² ≤ F ‖w^⊥‖ dt`; for `1 < ‖w‖`: `F_H ‖W‖ dτ = F ‖w‖ dt / H²
≤ F ‖w‖ min(1,‖w‖) dt`; `‖W^⊥‖ ≤ ‖W‖`; `‖W‖ ≥ 10 ⇒ ‖w‖ ≥ 10 H ≥ 1`; `‖W‖ ≤ 11` (`ind11`); frames by F13;
`integral_scale_div`. -/
theorem remCD_budget :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ {H s : ℝ}, speedScale p H → s ∈ Icc 0 p.T → ∀ c : FrameTests d,
      IntegrableOn (fun τ => ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
          (remC p a H τ b i j + remD p a H τ b i j)) (Icc 0 (H * s)) ∧
      ∫ τ in Icc 0 (H * s), ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
          (remC p a H τ b i j + remD p a H τ b i j) ≤ C * (budgetT p a s + budgetW p a s) := by
  sorry

/-- (F17) `remE`: `∫ ∑_b ∑_i remE ≤ C B k` for `p.extBound = B` (F13, `∫_0^{Hs} ‖f(τ/H)‖ dτ / H² = E(s)/H ≤ E(T)`,
`ext_sum`). -/
theorem remE_budget (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), p.extBound = B →
      StressData p a → ∀ {H s : ℝ}, speedScale p H → s ∈ Icc 0 p.T → ∀ c : FrameTests d,
      IntegrableOn (fun τ => ∑ b ∈ c.frames, ∑ i, remE a H b i τ) (Icc 0 (H * s)) ∧
      ∫ τ in Icc 0 (H * s), ∑ b ∈ c.frames, ∑ i, remE a H b i τ ≤ C * p.k := by
  sorry

/-- (F18) The transition integrand is continuous on `[0, H s]` (so integrable) and
`transitionIntegral = ∫ ∑_b ∑_{i<j} transitionIntegrand` (pull `(1+1/(2-σ)) ℓ` inside). -/
theorem transition_eq (p : StressParams) (a : StressPaths n) (ha : StressData p a) (P : CoordinateProj d)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d) (hc : c.Valid) :
    IntegrableOn (fun τ => ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
      transitionIntegrand p a P H τ c b i j) (Icc 0 (H * s)) ∧
    transitionIntegral p a P H s c =
      ∫ τ in Icc 0 (H * s), ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
        transitionIntegrand p a P H τ c b i j := by
  sorry

/-- (F19) Pressure is part of the action: `∑_b ∫ ∑_{i<j} pressureTerm ≤ (actionFamily).toReal`, and
`(actionFamily).toReal = ∑_b ∫ density_b` (`action_facts`, `kinetic_nonneg`, `pressure_nonneg`,
`ofReal_integral_eq_lintegral_ofReal`). -/
theorem action_eq_and_pressure_le (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d)
    (hc : c.Valid) :
    (actionFamily p a P H s c).toReal =
      ∑ b ∈ c.frames, ∫ τ in Icc 0 (H * s), actionDensity p a P H τ b (c.test b) ∧
    ∑ b ∈ c.frames, ∫ τ in Icc 0 (H * s), ∑ i, ∑ j ∈ Finset.Ioi i,
        pressureTerm p a P H τ b (c.test b) i j ≤ (actionFamily p a P H s c).toReal := by
  sorry

/-- (F20) The integrated inequality (F7 summed, FTC (A4) for `Φ_b` by F12): for `α > 0`,
`A ≤ ∑_b (Φ_b(Hs) - Φ_b(0)) + |transitionIntegral| + α A + Cα 𝒰 + C(∫remB + ∫remC+remD + ∫remE)`,
with `A = actionFamily.toReal`, `𝒰 = chordBudgetU` (`∑ remA` is, by definition, the integrand of
`chordBudgetU`, up to the factor `ℓ` carried by `remA`). -/
theorem family_integral_le (alpha : ℝ) (halpha : 0 < alpha) :
    ∃ Ca C : ℝ, 0 ≤ Ca ∧ 0 ≤ C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      StressData p a → ∀ (P : CoordinateProj d) {H s : ℝ}, speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      (actionFamily p a P H s c).toReal ≤
        ∑ b ∈ c.frames, (corrPhi p a P H (H * s) c b - corrPhi p a P H 0 c b) +
          |transitionIntegral p a P H s c| + alpha * (actionFamily p a P H s c).toReal +
          Ca * chordBudgetU p a P H s c +
          C * ((∫ τ in Icc 0 (H * s), ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, remB p a H τ b i j) +
            (∫ τ in Icc 0 (H * s), ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
              (remC p a H τ b i j + remD p a H τ b i j)) +
            (∫ τ in Icc 0 (H * s), ∑ b ∈ c.frames, ∑ i, remE a H b i τ)) := by
  sorry

/-- (F21) **D5**, the assembly (`pair_correction_bound`): `family_integral_le` with the budgets F14-F17,
`k + λ k² ≤` the right side, constants chosen from `(σ, B, α)` only. -/
theorem pair_correction_bound_of (sigma B alpha : ℝ)
    (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) (halpha : 0 < alpha) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      p.sigma = sigma → p.extBound = B → StressData p a →
      ∀ (P : CoordinateProj d) H s, speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      (actionFamily p a P H s c).toReal ≤
      C * (p.k + p.lam * (p.k : ℝ) ^ 2 + budgetW p a s + budgetT p a s +
        p.lam * budgetB p a s + chordBudgetU p a P H s c) +
        alpha * (actionFamily p a P H s c).toReal + |transitionIntegral p a P H s c| := by
  sorry

end D5

end RepulsiveChaos.StressChord
