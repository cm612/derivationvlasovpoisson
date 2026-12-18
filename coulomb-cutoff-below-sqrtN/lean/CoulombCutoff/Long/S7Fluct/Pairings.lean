module

public import CoulombCutoff.Long.S7Fluct.Repeat
public import CoulombCutoff.Infra.Fluct.Hoeffding
public import CoulombCutoff.Infra.Fluct.Sobolev
public import CoulombCutoff.Long.S7Fluct.AdjointShear
public import CoulombCutoff.Long.S7Fluct.PairingsAux

/-!
# Fourier pairings in the shear coordinates (rev3 §7)

Realises the Fourier-pairing step of the proof of Theorem 4 (rev3 L2254-2281; node B.7.4, R3.7.4):
with the shear `S_t(x, v) = (x - t v, v)` (`xShear (-t)`, B.I7.1) and the test functions
`φ_{t,ξ}(z) = e^{-i ξ·S_t z}`, put `Z^♯(t, ξ) = ⟨𝒵_N(t), φ_{t,ξ}⟩`, `Y^♯(t, ξ) = ⟨𝒴_N(t), φ_{t,ξ}⟩`.
The printed claims:
* "these are Fourier transforms of finite measures": `b_0^{t,ζ}(z)` is `∫ ζ dm_{t,z}` for a
  finite signed measure of total variation `≲ 1` (`adjoint_signed_kernel`; `𝓛_s` acts by a signed
  kernel after integration by parts, iterated kernels summed by the exponential series);
* `‖b_0^{t,φ_{t,ξ}} - b_0^{s,φ_{s,ξ}}‖_∞ ≲ |t - s| ⟨ξ⟩` (`adjoint_shear_lipschitz`);
* both pairings are bounded by `C√N` and Lipschitz in time with constant
  `C√N (1 + ε^{-2}) ⟨ξ⟩` (`pairing_bounds_sqrtN`);
* for `|ξ| ≤ 2N^a`, `a > 1`: `E sup_t |Z^♯ - Y^♯|² ≲_a p² ⟨ξ⟩⁴/N` and `E sup_t |Y^♯|² ≲_a log N`
  (`pairing_sup_bounds`; by a mesh of step `N^{-4-a}`, `Zn_sub_Yn_bound` for the real and imaginary
  parts divided by `C_T ⟨ξ⟩²`, and Hoeffding's inequality, `hoeffding_sum`, B.I7.6).

Lean form: `Z^♯`, `Y^♯` are complex-valued (`zSharp`, `ySharp`), `e^{-i θ} = cos θ - i sin θ`, via the
real test functions `shearCos`, `shearSin` (`C²_b` with norm `≲ ⟨ξ⟩²`); `⟨ξ⟩ = √(1 + |ξ|²)`
(`phaseBr`); the sup over `t` of the lower integral is `⨆ t ∈ [0,T]` in `ℝ≥0∞`; the expectation
is the `initialLaw`-lower integral.

Proofs of the last two items. `pairing_bounds_sqrtN`: `|cos|, |sin| ≤ 1` and `|b_0^{t,ζ}| ≤ C`
(total mass of the representing measures) give the sizes; for the time derivative of `Z^♯`, the
particle term moves with `d/du S_u Z_i(u) = (-u a_i, a_i)`, `|a_i| ≤ max(1, C₀) ε^{-2}`
(`PairingsAux.norm_cutoffKernel_le`), and the mean `∫ φ_{u,ξ} f_u = ∫ φ_{u,ξ} ∘ φ_{u,0} f_0`
moves with `|E| ≤ C` (`PairingsAux.integral_vlasovMeasure_eq_char`); `Y^♯` is Lipschitz by
`adjoint_shear_lipschitz`. `pairing_sup_bounds`: on a mesh of `M + 1 ≲ N^{3+a}` points with step
`≤ (N (1 + ε^{-2}) ⟨ξ⟩)^{-1}` the Lipschitz bound costs `O(N^{-1/2})`; at each mesh point
`Zn_sub_Yn_bound` (with `D = 5 + a`) is applied to `φ_{t,ξ} / ((3 + 2T)² ⟨ξ⟩²)` (a `C²_b` function of
norm `≤ 1`; `b_0^{t,·}` is linear by the measure representation), and Hoeffding
(`PairingsAux.initialLaw_hoeffding`) at level `θ² = 2 C² (5 + a) log N` to the `Y^♯` parts; the
expected supremum is bounded by its value off the union of the bad events plus `C N` times the
probability `≲ N^{-2}` of that union (`PairingsAux.lintegral_iSup_le_of_good`).

Differs from the paper: the measure representation is for the real-valued adjoint family on
`C²_b` data (as a pair of finite positive measures, whose total mass dominates the total
variation); constants `C` depend on `a` (not on `ξ, N`) and on `ω, T, β, c, κ, C₀`, the datum.
The mesh step is `T/M`, `M = ⌈T N (1 + ε^{-2}) ⟨ξ⟩⌉ + 1`, instead of `N^{-4-a}`; the expectations
of the suprema are bounded through "good event plus uniform bound times the probability of the
bad event" rather than through tail integrals; `Zn_sub_Yn_bound` is used with `D = 5 + a`.

Main declarations: `shearCos`, `shearSin`, `phaseBr`, `zSharp`, `ySharp`, `adjoint_signed_kernel`,
`adjoint_shear_lipschitz`, `PairingsAux.isC2Bounded_shear`, `PairingsAux.adjoint_data_facts`,
`pairing_bounds_sqrtN`, `pairing_sup_bounds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `⟨ξ⟩ = (1 + |ξ|²)^{1/2}` on phase space (B.7.4). -/
noncomputable def phaseBr (ξ : Phase) : ℝ := Real.sqrt (1 + phaseNormSq ξ)

/-- `z ↦ cos(ξ · S_t z)`, `S_t(x,v) = (x - t v, v)` (rev3 L2254-2256; B.7.4). -/
noncomputable def shearCos (t : ℝ) (ξ : Phase) (z : Phase) : ℝ := cosTest ξ (xShear (-t) z)

/-- `z ↦ sin(ξ · S_t z)` (B.7.4). -/
noncomputable def shearSin (t : ℝ) (ξ : Phase) (z : Phase) : ℝ := sinTest ξ (xShear (-t) z)

/-- `Z^♯(t, ξ) = ⟨𝒵_N(t), φ_{t,ξ}⟩`, `φ_{t,ξ}(z) = e^{-iξ·S_t z} = cos - i sin`, for the
configuration `Z = Z(t)` (rev3 L2256-2257; B.7.4). -/
noncomputable def zSharp (f : ℝ → Phase → ℝ) {N : ℕ} (t : ℝ) (Z : Config N) (ξ : Phase) : ℂ :=
  (fluctPairing f (shearCos t ξ) t Z : ℂ) - Complex.I * (fluctPairing f (shearSin t ξ) t Z : ℂ)

/-- `Y^♯(t, ξ) = ⟨𝒴_N(t), φ_{t,ξ}⟩ = ⟨𝒵_N(0), b_0^{t,φ_{t,ξ}}⟩` for the initial configuration `Z₀`
(rev3 L2256-2257; B.7.4). -/
noncomputable def ySharp (f : ℝ → Phase → ℝ) (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ) (t : ℝ)
    {N : ℕ} (Z₀ : Config N) (ξ : Phase) : ℂ :=
  (linFluctPairing f b t (shearCos t ξ) Z₀ : ℂ) -
    Complex.I * (linFluctPairing f b t (shearSin t ξ) Z₀ : ℂ)

/-- **`Y^♯` is the Fourier transform of a finite measure** (rev3 L2258-2263, R3.7.4; B.7.4):
`b_0^{t,ζ}(z) = ∫ ζ dμ⁺_{t,z} - ∫ ζ dμ⁻_{t,z}` for all `ζ ∈ C²_b`, with finite positive measures of
total mass `≤ C` (so the total variation is `≤ C`), uniformly in `t ∈ [0,T]`, `z`. -/
theorem adjoint_signed_kernel :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∃ C : ℝ, 0 < C ∧
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase, ∃ μp μn : Measure Phase, IsFiniteMeasure μp ∧
        IsFiniteMeasure μn ∧ μp Set.univ + μn Set.univ ≤ ENNReal.ofReal C ∧
        ∀ ζ : Phase → ℝ, (∃ Λ : ℝ, IsC2Bounded Λ ζ) →
          b t ζ 0 z = ∫ w, ζ w ∂μp - ∫ w, ζ w ∂μn := by
  intro ω hω T hT W n fin hD
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨CA, Cχ, C0, CE, hI⟩ := adjointInput_long ω hω T hT W n fin hD
  obtain ⟨Ck, hCk0, hk⟩ := adjointKernel_integrable_long ω hω T hT W n fin hD
  refine ⟨Real.exp (Ck * T), Real.exp_pos _, fun f hf h0 b hb t ht z => ?_⟩
  obtain ⟨χ, hχ⟩ := exists_vlasovCharacteristic hω' hf
  have H := hI f hf h0 χ hχ
  obtain ⟨hkm, hkr⟩ := hk f hf h0
  have icc : ∀ u ∈ Set.Icc (0 : ℝ) T, u ∈ Set.Icc (-1 : ℝ) (T + 1) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have win : ∀ u ∈ Set.Icc (0 : ℝ) T, u ∈ Set.Ioo (-1 : ℝ) (T + 1) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨μp, μn, hp, hn, hmass, hrep⟩ := mild_kernel_measure hT hCk0 H.cont_char hkm
    (fun r hr x => (hkr r (icc r hr) x).1) (fun r hr x => (hkr r (icc r hr) x).2) ht z
  refine ⟨μp, μn, hp, hn, hmass, fun ζ hζ => ?_⟩
  obtain ⟨hsol, Λ, hbC⟩ := hb t ht ζ hζ
  obtain ⟨Λζ, hΛζ⟩ := hζ
  refine hrep ζ (b t ζ) (max Λ Λζ) hΛζ.1.continuous (fun y => ?_) ?_ (fun s hs y => ?_)
    (fun s hs y => ?_)
  · have h1 := hΛζ.2 0 (by norm_num) y
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    exact h1.trans (le_max_right _ _)
  · exact hsol.contDiffOn.continuousOn.mono (Set.prod_mono (fun u hu => win u hu) le_rfl)
  · have h1 := hbC.bound s (icc s hs) 0 (by norm_num) y
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  · obtain ⟨-, hm⟩ := H.mild_window hsol.toIsAdjointEquation hbC (win s hs) (win t ht) y
    rw [hm, hsol.terminal]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hr' := icc r (Set.uIcc_subset_Icc hs ht hr)
    exact adjointSource_eq_kernel_long ω hω T hT W n fin hD f hf h0 r hr' (b t ζ) Λ
      (hbC.isC2Bounded hr') _

/-- **Lipschitz dependence on the time of the shear test** (rev3 L2265-2268, R3.7.4; B.7.4):
`‖b_0^{t,φ_{t,ξ}} - b_0^{s,φ_{s,ξ}}‖_∞ ≲ |t - s| ⟨ξ⟩`, for the cosine and the sine tests. -/
theorem adjoint_shear_lipschitz :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∃ C : ℝ, 0 < C ∧
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ ξ z : Phase,
        |b t (shearCos t ξ) 0 z - b s (shearCos s ξ) 0 z| ≤ C * |t - s| * phaseBr ξ ∧
        |b t (shearSin t ξ) 0 z - b s (shearSin s ξ) 0 z| ≤ C * |t - s| * phaseBr ξ := by
  intro ω hω T hT W n fin hD
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨CA, Cχ, C0, CE, hI⟩ := adjointInput_long ω hω T hT W n fin hD
  refine ⟨Real.exp (|C0| * T) * (|C0| * Real.exp (|C0| * (T + 2)) + (T + 1) * |CE|) + 1,
    by positivity, fun f hf h0 b hb t ht s hs ξ z => ?_⟩
  obtain ⟨χ, hχ⟩ := exists_vlasovCharacteristic hω' hf
  have H := hI f hf h0 χ hχ
  have hC0 := H.C0_nonneg
  have hCE := H.CE_nonneg
  rw [abs_of_nonneg hC0, abs_of_nonneg hCE]
  have hq : 0 ≤ phaseNormSq ξ := by unfold phaseNormSq; positivity
  have hP1 : 1 ≤ phaseBr ξ :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + phaseNormSq ξ) := Real.sqrt_le_sqrt (by linarith)
  have hξ1 : ‖ξ.1‖ ≤ phaseBr ξ :=
    calc ‖ξ.1‖ = Real.sqrt (‖ξ.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ phaseBr ξ := Real.sqrt_le_sqrt (by unfold phaseNormSq; nlinarith [sq_nonneg ‖ξ.2‖])
  have hξ2 : ‖ξ.2‖ ≤ phaseBr ξ :=
    calc ‖ξ.2‖ = Real.sqrt (‖ξ.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ phaseBr ξ := Real.sqrt_le_sqrt (by unfold phaseNormSq; nlinarith [sq_nonneg ‖ξ.1‖])
  set P := phaseBr ξ with hP
  set L := (T + 1) * P * CE with hL
  have hderL : ∀ (d u : ℝ), u ∈ Set.Icc (0 : ℝ) T → ∀ (s' : ℝ) (z' : Phase),
      |d| ≤ (|u| * ‖ξ.1‖ + ‖ξ.2‖) * ‖selfField ω f u (χ u s' z').1‖ → |d| ≤ L := by
    intro d u hu s' z' hd
    have hE := H.field_le u ⟨by linarith [hu.1], by linarith [hu.2]⟩ (χ u s' z').1
    have hu' : |u| ≤ T := by rw [abs_of_nonneg hu.1]; exact hu.2
    have h1 : |u| * ‖ξ.1‖ + ‖ξ.2‖ ≤ (T + 1) * P := by
      nlinarith [mul_le_mul hu' hξ1 (norm_nonneg _) hT.le, abs_nonneg u]
    have h2 : 0 ≤ |u| * ‖ξ.1‖ + ‖ξ.2‖ := by positivity
    calc |d| ≤ (|u| * ‖ξ.1‖ + ‖ξ.2‖) * ‖selfField ω f u (χ u s' z').1‖ := hd
      _ ≤ ((T + 1) * P) * CE := mul_le_mul h1 hE (norm_nonneg _) (by positivity)
      _ = L := by rw [hL]
  have hfin : ∀ X : ℝ,
      X ≤ Real.exp (C0 * T) * (|t - s| * (C0 * Real.exp (C0 * (T + 2)) + L)) →
      X ≤ (Real.exp (C0 * T) * (C0 * Real.exp (C0 * (T + 2)) + (T + 1) * CE) + 1) *
        |t - s| * P := by
    intro X hX
    have hM : 0 ≤ C0 * Real.exp (C0 * (T + 2)) := by positivity
    have hts := abs_nonneg (t - s)
    have he := (Real.exp_pos (C0 * T)).le
    have h1 : C0 * Real.exp (C0 * (T + 2)) + L ≤
        P * (C0 * Real.exp (C0 * (T + 2)) + (T + 1) * CE) := by
      rw [hL]; nlinarith
    have h2 : 0 ≤ |t - s| * P := by positivity
    calc X ≤ Real.exp (C0 * T) * (|t - s| * (C0 * Real.exp (C0 * (T + 2)) + L)) := hX
      _ ≤ Real.exp (C0 * T) * (|t - s| *
            (P * (C0 * Real.exp (C0 * (T + 2)) + (T + 1) * CE))) := by gcongr
      _ = (Real.exp (C0 * T) * (C0 * Real.exp (C0 * (T + 2)) + (T + 1) * CE)) *
            (|t - s| * P) := by ring
      _ ≤ (Real.exp (C0 * T) * (C0 * Real.exp (C0 * (T + 2)) + (T + 1) * CE) + 1) *
            (|t - s| * P) := by nlinarith
      _ = _ := by ring
  constructor
  · refine hfin _ (H.shear_lipschitz_aux hb (φ := fun u => shearCos u ξ)
      (fun u => isC2Bounded_cosTest_xShear u ξ) (fun u y => Real.abs_cos_le_one _)
      (fun s' z' u hu => ?_) ht hs z)
    obtain ⟨d, hd, hdb⟩ := exists_hasDerivAt_cosTest_xShear_along hχ ξ s' z' u
    exact ⟨d, hd, hderL d u hu s' z' hdb⟩
  · refine hfin _ (H.shear_lipschitz_aux hb (φ := fun u => shearSin u ξ)
      (fun u => isC2Bounded_sinTest_xShear u ξ) (fun u y => Real.abs_sin_le_one _)
      (fun s' z' u hu => ?_) ht hs z)
    obtain ⟨d, hd, hdb⟩ := exists_hasDerivAt_sinTest_xShear_along hχ ξ s' z' u
    exact ⟨d, hd, hderL d u hu s' z' hdb⟩

namespace PairingsAux

/-- `|a - i b| ≤ |a| + |b|` (B.7.4 helper). -/
theorem norm_ofReal_sub_I_mul_le (a b : ℝ) :
    ‖(a : ℂ) - Complex.I * (b : ℂ)‖ ≤ |a| + |b| := by
  refine (norm_sub_le _ _).trans ?_
  simp [Complex.norm_real]

/-- Differences of `a - i b` (B.7.4 helper). -/
theorem ofReal_sub_I_mul_sub (a b a' b' : ℝ) :
    ((a : ℂ) - Complex.I * (b : ℂ)) - ((a' : ℂ) - Complex.I * (b' : ℂ)) =
      ((a - a' : ℝ) : ℂ) - Complex.I * ((b - b' : ℝ) : ℂ) := by
  push_cast; ring

/-- `shearCos t ξ = cos ∘ (ξ · S_t)` (B.7.4 helper). -/
theorem shearCos_eq (t : ℝ) (ξ z : Phase) : shearCos t ξ z = Real.cos (shearPairingCLM t ξ z) :=
  congrFun (cosTest_xShear_eq t ξ) z

/-- `shearSin t ξ = sin ∘ (ξ · S_t)` (B.7.4 helper). -/
theorem shearSin_eq (t : ℝ) (ξ z : Phase) : shearSin t ξ z = Real.sin (shearPairingCLM t ξ z) :=
  congrFun (sinTest_xShear_eq t ξ) z

/-- `shearCos t ξ` is continuous (B.7.4 helper). -/
theorem continuous_shearCos (t : ℝ) (ξ : Phase) : Continuous (shearCos t ξ) := by
  have : shearCos t ξ = Real.cos ∘ shearPairingCLM t ξ := funext (shearCos_eq t ξ)
  rw [this]; exact Real.continuous_cos.comp (shearPairingCLM t ξ).continuous

/-- `shearSin t ξ` is continuous (B.7.4 helper). -/
theorem continuous_shearSin (t : ℝ) (ξ : Phase) : Continuous (shearSin t ξ) := by
  have : shearSin t ξ = Real.sin ∘ shearPairingCLM t ξ := funext (shearSin_eq t ξ)
  rw [this]; exact Real.continuous_sin.comp (shearPairingCLM t ξ).continuous

/-- `1 ≤ ⟨ξ⟩` (B.7.4 helper). -/
theorem one_le_phaseBr (ξ : Phase) : 1 ≤ phaseBr ξ := by
  unfold phaseBr
  rw [Real.one_le_sqrt]
  have : 0 ≤ phaseNormSq ξ := by unfold phaseNormSq; positivity
  linarith

/-- `|ξ_x| + |ξ_v| ≤ 2 ⟨ξ⟩` (B.7.4 helper). -/
theorem norm_add_norm_le_phaseBr (ξ : Phase) : ‖ξ.1‖ + ‖ξ.2‖ ≤ 2 * phaseBr ξ := by
  have h1 : ‖ξ.1‖ ≤ phaseBr ξ := by
    unfold phaseBr phaseNormSq
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖ξ.2‖])
  have h2 : ‖ξ.2‖ ≤ phaseBr ξ := by
    unfold phaseBr phaseNormSq
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖ξ.1‖])
  linarith

/-- `‖ξ · S_u‖ ≤ (1 + |u|)(|ξ_x| + |ξ_v|)` (B.7.4 helper). -/
theorem norm_shearPairingCLM_le (u : ℝ) (ξ : Phase) :
    ‖shearPairingCLM u ξ‖ ≤ (1 + |u|) * (‖ξ.1‖ + ‖ξ.2‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [shearPairingCLM_apply, Real.norm_eq_abs]
  have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have i1 : |inner ℝ ξ.1 (z.1 + (-u) • z.2)| ≤ ‖ξ.1‖ * ((1 + |u|) * ‖z‖) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    nlinarith [abs_nonneg u]
  have i2 : |inner ℝ ξ.2 z.2| ≤ ‖ξ.2‖ * ‖z‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  calc |inner ℝ ξ.1 (z.1 + (-u) • z.2) + inner ℝ ξ.2 z.2|
      ≤ ‖ξ.1‖ * ((1 + |u|) * ‖z‖) + ‖ξ.2‖ * ‖z‖ := (abs_add_le _ _).trans (add_le_add i1 i2)
    _ ≤ (1 + |u|) * (‖ξ.1‖ + ‖ξ.2‖) * ‖z‖ := by
        nlinarith [abs_nonneg u, norm_nonneg ξ.2, norm_nonneg z, mul_nonneg (norm_nonneg ξ.2)
          (mul_nonneg (abs_nonneg u) (norm_nonneg z))]

/-- Uniform `C²_b` bound: `shearCos t ξ`, `shearSin t ξ` lie in the ball of radius
`(3 + 2T)² ⟨ξ⟩²` for `t ∈ [0, T]` (B.7.4 helper). -/
theorem isC2Bounded_shear {T t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (ξ : Phase) :
    IsC2Bounded ((3 + 2 * T) ^ 2 * phaseBr ξ ^ 2) (shearCos t ξ) ∧
      IsC2Bounded ((3 + 2 * T) ^ 2 * phaseBr ξ ^ 2) (shearSin t ξ) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hL : (1 + ‖shearPairingCLM t ξ‖) ^ 2 ≤ (3 + 2 * T) ^ 2 * phaseBr ξ ^ 2 := by
    have h1 := norm_shearPairingCLM_le t ξ
    have h2 := norm_add_norm_le_phaseBr ξ
    have h3 := one_le_phaseBr ξ
    have ht' : |t| ≤ T := by rw [abs_of_nonneg ht.1]; exact ht.2
    have h4 : 1 + ‖shearPairingCLM t ξ‖ ≤ (3 + 2 * T) * phaseBr ξ := by
      have : (1 + |t|) * (‖ξ.1‖ + ‖ξ.2‖) ≤ (1 + T) * (2 * phaseBr ξ) :=
        mul_le_mul (by linarith) h2 (by positivity) (by linarith)
      nlinarith
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h4 2
  constructor
  · have := isC2Bounded_comp_clm_aux Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one
      (shearPairingCLM t ξ)
    rw [← cosTest_xShear_eq] at this
    exact this.mono hL
  · have := isC2Bounded_comp_clm_aux Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one
      (shearPairingCLM t ξ)
    rw [← sinTest_xShear_eq] at this
    exact this.mono hL

/-- `⟨𝒵_N, c ζ⟩ = c ⟨𝒵_N, ζ⟩` (B.7.4 helper). -/
theorem fluctPairing_smul (f : ℝ → Phase → ℝ) {N : ℕ} (c : ℝ) (ζ : Phase → ℝ) (s : ℝ)
    (Z : Config N) : fluctPairing f (c • ζ) s Z = c * fluctPairing f ζ s Z := by
  simp only [fluctPairing, fluctSum, Pi.smul_apply, smul_eq_mul, integral_const_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- `(x + y)² ≤ 2x² + 2y²` (B.7.4 helper). -/
theorem add_sq_le_two_mul (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

/-- **Bounds on the adjoint data** (B.7.4 helper): `|b_0^{t,ζ}| ≤ C` for `|ζ| ≤ 1`, `b_0^{t,cζ} =
c b_0^{t,ζ}`, and `b_0^{t,ζ}` is continuous, from the measure representation
`adjoint_signed_kernel`. -/
theorem adjoint_data_facts {ω T : ℝ} {f : ℝ → Phase → ℝ} {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {CK : ℝ} (hCK : 0 < CK)
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase, ∃ μp μn : Measure Phase, IsFiniteMeasure μp ∧
        IsFiniteMeasure μn ∧ μp Set.univ + μn Set.univ ≤ ENNReal.ofReal CK ∧
        ∀ ζ : Phase → ℝ, (∃ Λ : ℝ, IsC2Bounded Λ ζ) →
          b t ζ 0 z = ∫ w, ζ w ∂μp - ∫ w, ζ w ∂μn)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {ζ : Phase → ℝ} (hζ : ∃ Λ : ℝ, IsC2Bounded Λ ζ) :
    Continuous (b t ζ 0) ∧ ((∀ y, |ζ y| ≤ 1) → ∀ z, |b t ζ 0 z| ≤ CK) ∧
      ∀ c : ℝ, b t (c • ζ) 0 = c • b t ζ 0 := by
  refine ⟨?_, fun h1 z => ?_, fun c => funext fun z => ?_⟩
  · obtain ⟨-, Λ, hbC⟩ := hb t ht ζ hζ
    have hT : 0 ≤ T := ht.1.trans ht.2
    exact (hbC.contDiff 0 ⟨by norm_num, by linarith⟩).continuous
  · obtain ⟨μp, μn, hp, hn, hmass, hrep⟩ := hK t ht z
    rw [hrep ζ hζ]
    have ip := norm_integral_le_of_norm_le_const (μ := μp) (C := 1)
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact h1 y)
    have iN := norm_integral_le_of_norm_le_const (μ := μn) (C := 1)
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact h1 y)
    rw [Real.norm_eq_abs, one_mul] at ip iN
    have hsum : μp.real Set.univ + μn.real Set.univ ≤ CK := by
      rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top _ _)
        (measure_ne_top _ _)]
      exact ENNReal.toReal_le_of_le_ofReal hCK.le hmass
    calc |∫ w, ζ w ∂μp - ∫ w, ζ w ∂μn| ≤ |∫ w, ζ w ∂μp| + |∫ w, ζ w ∂μn| := abs_sub _ _
      _ ≤ CK := by linarith
  · obtain ⟨μp, μn, hp, hn, hmass, hrep⟩ := hK t ht z
    obtain ⟨Λ, hΛ⟩ := hζ
    rw [Pi.smul_apply, hrep ζ ⟨Λ, hΛ⟩, hrep (c • ζ) ⟨_, isC2Bounded_smul hΛ c⟩]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    ring

end PairingsAux

/-- **Size and Lipschitz continuity of the pairings** (rev3 L2268-2270, R3.7.4; B.7.4): `|Z^♯|,
|Y^♯| ≤ C √N`, and both are Lipschitz in `t ∈ [0,T]` with constant `C √N (1 + ε^{-2}) ⟨ξ⟩`. -/
theorem pairing_bounds_sqrtN :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ : ℝ, ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ → ∀ Z₀ : Config N, ∀ ξ : Phase,
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖zSharp f t (Φ t Z₀) ξ‖ ≤ C * Real.sqrt N ∧ ‖ySharp f b t Z₀ ξ‖ ≤ C * Real.sqrt N) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ‖zSharp f t (Φ t Z₀) ξ - zSharp f s (Φ s Z₀) ξ‖ ≤
          C * Real.sqrt N * (1 + (cutoffScale β N)⁻¹ ^ 2) * phaseBr ξ * |t - s| ∧
        ‖ySharp f b t Z₀ ξ - ySharp f b s Z₀ ξ‖ ≤
          C * Real.sqrt N * (1 + (cutoffScale β N)⁻¹ ^ 2) * phaseBr ξ * |t - s|) := by
  intro ω T β c κ W n fin ϕ Cg hD C₀
  have hω : ω = 1 ∨ ω = -1 := by simpa using hD.sign
  have hT : 0 < T := hD.time_pos
  obtain ⟨CK, hCK, hK⟩ := adjoint_signed_kernel ω hD.sign T hT W n fin hD.datum
  obtain ⟨CL, hCL, hL⟩ := adjoint_shear_lipschitz ω hD.sign T hT W n fin hD.datum
  obtain ⟨CE, hCE⟩ := vpLong_field_uniform hω T hD.datum
  set Kb := max 1 C₀ with hKb
  have hKb1 : 1 ≤ Kb := le_max_left _ _
  refine ⟨4 + 4 * CK + 8 * (1 + T) * (Kb + |CE|) + 4 * CL,
    fun f φ hS b hb N hN Kε hKε Φ hΦ Z₀ ξ => ?_⟩
  have hprob : ∀ t, IsProbabilityMeasure (vlasovMeasure f t) := fun t =>
    isProbabilityMeasure_vlasovMeasure_of_nonneg (hS.solution.nonneg t) (hS.solution.integrable t)
      (vp_mass_eq_one_of_isLongDatum hω hD.datum hS.solution hS.initial t)
  set ε := cutoffScale β N with hεdef
  have hε : 0 < ε := by rw [hεdef]; unfold cutoffScale; positivity
  set e := ε⁻¹ ^ 2 with he
  have he0 : 0 ≤ e := by positivity
  have hKε' : ∀ x, ‖Kε x‖ ≤ Kb * e := PairingsAux.norm_cutoffKernel_le hω hε hKε
  set P := phaseBr ξ with hP
  have hP1 : 1 ≤ P := PairingsAux.one_le_phaseBr ξ
  have hX : ‖ξ.1‖ + ‖ξ.2‖ ≤ 2 * P := PairingsAux.norm_add_norm_le_phaseBr ξ
  have hr : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hfacts := fun t (ht : t ∈ Set.Icc (0 : ℝ) T) (ζ : Phase → ℝ)
    (hζ : ∃ Λ : ℝ, IsC2Bounded Λ ζ) =>
    PairingsAux.adjoint_data_facts hb hCK (hK f hS.solution hS.initial b hb) ht hζ
  have hcos : ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ Λ : ℝ, IsC2Bounded Λ (shearCos t ξ) := fun t ht =>
    ⟨_, (PairingsAux.isC2Bounded_shear ht ξ).1⟩
  have hsin : ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ Λ : ℝ, IsC2Bounded Λ (shearSin t ξ) := fun t ht =>
    ⟨_, (PairingsAux.isC2Bounded_shear ht ξ).2⟩
  have hc1 : ∀ u y, |shearCos u ξ y| ≤ 1 := fun u y => by
    rw [PairingsAux.shearCos_eq]; exact Real.abs_cos_le_one _
  have hs1 : ∀ u y, |shearSin u ξ y| ≤ 1 := fun u y => by
    rw [PairingsAux.shearSin_eq]; exact Real.abs_sin_le_one _
  have hφc : ∀ u, Continuous (φ u 0) := fun u =>
    (IsVlasovCharacteristic.continuous hω hS.solution hS.characteristic).comp
      (by fun_prop : Continuous fun z : Phase => (u, (0 : ℝ), z))
  have hC : 0 ≤ 4 * CK + 8 * (1 + T) * (Kb + |CE|) + 4 * CL := by positivity
  refine ⟨fun t ht => ⟨?_, ?_⟩, fun t ht s hs => ⟨?_, ?_⟩⟩
  · -- `|Z^♯| ≤ 4 √N`
    have h1 := @PairingsAux.abs_fluctPairing_le f t (hprob t) N (Φ t Z₀) (shearCos t ξ) 1 (hc1 t)
    have h2 := @PairingsAux.abs_fluctPairing_le f t (hprob t) N (Φ t Z₀) (shearSin t ξ) 1 (hs1 t)
    refine (PairingsAux.norm_ofReal_sub_I_mul_le _ _).trans ?_
    nlinarith
  · -- `|Y^♯| ≤ 4 C_K √N`
    have h1 := @PairingsAux.abs_fluctPairing_le f 0 (hprob 0) N Z₀ (b t (shearCos t ξ) 0) CK
      ((hfacts t ht _ (hcos t ht)).2.1 (hc1 t))
    have h2 := @PairingsAux.abs_fluctPairing_le f 0 (hprob 0) N Z₀ (b t (shearSin t ξ) 0) CK
      ((hfacts t ht _ (hsin t ht)).2.1 (hs1 t))
    refine (PairingsAux.norm_ofReal_sub_I_mul_le _ _).trans ?_
    unfold linFluctPairing
    have h3 : 4 * CK * Real.sqrt N ≤ (4 + 4 * CK + 8 * (1 + T) * (Kb + |CE|) + 4 * CL) *
        Real.sqrt N := mul_le_mul_of_nonneg_right (by
          have : 0 ≤ 8 * (1 + T) * (Kb + |CE|) := by positivity
          linarith) hr
    linarith
  · -- Lipschitz bound for `Z^♯`
    set d := |t - s| with hd
    have hd0 : 0 ≤ d := abs_nonneg _
    set δ := (1 + T) * (Kb * e + |CE|) * (‖ξ.1‖ + ‖ξ.2‖) * d with hδ
    have hpart : ∀ i, |shearPairingCLM t ξ (Φ t Z₀ i) - shearPairingCLM s ξ (Φ s Z₀ i)| ≤ δ :=
      fun i => by
        have := PairingsAux.abs_shearPairing_sub_le (y := fun u => Φ u Z₀ i)
          (a := fun u => particleForce Kε (Φ u Z₀) i) (T := T) (B := Kb * e)
          (fun u _ => hasDerivAt_pi.1 (hΦ.deriv Z₀ u) i)
          (fun u _ => PairingsAux.norm_particleForce_le hKε' _ i) ξ ht hs
        refine this.trans ?_
        rw [hδ]
        gcongr
        exact le_add_of_nonneg_right (abs_nonneg _)
    have hmean : ∀ z, |shearPairingCLM t ξ (φ t 0 z) - shearPairingCLM s ξ (φ s 0 z)| ≤ δ :=
      fun z => by
        have := PairingsAux.abs_shearPairing_sub_le (y := fun u => φ u 0 z)
          (a := fun u => selfField ω f u (φ u 0 z).1) (T := T) (B := |CE|)
          (fun u _ => hS.characteristic.deriv 0 z u)
          (fun u hu => (hCE f hS.solution hS.initial u ⟨by linarith [hu.1], by linarith [hu.2]⟩
            _).trans (le_abs_self _)) ξ ht hs
        refine this.trans ?_
        rw [hδ]
        gcongr
        exact le_add_of_nonneg_left (by positivity)
    have hint : ∀ F G : Phase → ℝ, Continuous F → Continuous G → (∀ y, |F y| ≤ 1) →
        (∀ y, |G y| ≤ 1) → (∀ z, |F (φ t 0 z) - G (φ s 0 z)| ≤ δ) →
        |∫ z, F z ∂(vlasovMeasure f t) - ∫ z, G z ∂(vlasovMeasure f s)| ≤ δ := by
      intro F G hF hG hF1 hG1 hFG
      rw [PairingsAux.integral_vlasovMeasure_eq_char hω hS.solution hS.characteristic t hF,
        PairingsAux.integral_vlasovMeasure_eq_char hω hS.solution hS.characteristic s hG]
      have := hprob 0
      exact PairingsAux.abs_integral_sub_le
        (PairingsAux.integrable_of_continuous_bdd (hF.comp (hφc t)) (fun z => hF1 _))
        (PairingsAux.integrable_of_continuous_bdd (hG.comp (hφc s)) (fun z => hG1 _)) hFG
    have hZc := PairingsAux.abs_fluctPairing_sub_le (f := f) (t := t) (s := s) (Φ t Z₀) (Φ s Z₀)
      (F := shearCos t ξ) (G := shearCos s ξ) (δ := δ)
      (fun i => by
        rw [PairingsAux.shearCos_eq, PairingsAux.shearCos_eq]
        exact (Real.abs_cos_sub_cos_le _ _).trans (hpart i))
      (hint _ _ (PairingsAux.continuous_shearCos t ξ) (PairingsAux.continuous_shearCos s ξ)
        (hc1 t) (hc1 s) (fun z => by
          rw [PairingsAux.shearCos_eq, PairingsAux.shearCos_eq]
          exact (Real.abs_cos_sub_cos_le _ _).trans (hmean z)))
    have hZs := PairingsAux.abs_fluctPairing_sub_le (f := f) (t := t) (s := s) (Φ t Z₀) (Φ s Z₀)
      (F := shearSin t ξ) (G := shearSin s ξ) (δ := δ)
      (fun i => by
        rw [PairingsAux.shearSin_eq, PairingsAux.shearSin_eq]
        exact (Real.abs_sin_sub_sin_le _ _).trans (hpart i))
      (hint _ _ (PairingsAux.continuous_shearSin t ξ) (PairingsAux.continuous_shearSin s ξ)
        (hs1 t) (hs1 s) (fun z => by
          rw [PairingsAux.shearSin_eq, PairingsAux.shearSin_eq]
          exact (Real.abs_sin_sub_sin_le _ _).trans (hmean z)))
    unfold zSharp
    rw [PairingsAux.ofReal_sub_I_mul_sub]
    refine (PairingsAux.norm_ofReal_sub_I_mul_le _ _).trans ?_
    have key : 4 * δ * Real.sqrt N ≤
        8 * (1 + T) * (Kb + |CE|) * Real.sqrt N * (1 + e) * P * d := by
      have h1 : Kb * e + |CE| ≤ (Kb + |CE|) * (1 + e) := by nlinarith [abs_nonneg CE]
      calc 4 * δ * Real.sqrt N
          = 4 * ((1 + T) * (Kb * e + |CE|) * (‖ξ.1‖ + ‖ξ.2‖) * d) * Real.sqrt N := by rw [hδ]
        _ ≤ 4 * ((1 + T) * ((Kb + |CE|) * (1 + e)) * (2 * P) * d) * Real.sqrt N := by
            gcongr
        _ = _ := by ring
    have hrest : 0 ≤ Real.sqrt N * (1 + e) * P * d := by positivity
    calc |fluctPairing f (shearCos t ξ) t (Φ t Z₀) - fluctPairing f (shearCos s ξ) s (Φ s Z₀)| +
          |fluctPairing f (shearSin t ξ) t (Φ t Z₀) - fluctPairing f (shearSin s ξ) s (Φ s Z₀)|
        ≤ 4 * δ * Real.sqrt N := by linarith
      _ ≤ 8 * (1 + T) * (Kb + |CE|) * Real.sqrt N * (1 + e) * P * d := key
      _ ≤ (4 + 4 * CK + 8 * (1 + T) * (Kb + |CE|) + 4 * CL) * Real.sqrt N * (1 + e) * P * d := by
          have : 8 * (1 + T) * (Kb + |CE|) ≤ 4 + 4 * CK + 8 * (1 + T) * (Kb + |CE|) + 4 * CL := by
            linarith
          calc 8 * (1 + T) * (Kb + |CE|) * Real.sqrt N * (1 + e) * P * d
              = 8 * (1 + T) * (Kb + |CE|) * (Real.sqrt N * (1 + e) * P * d) := by ring
            _ ≤ (4 + 4 * CK + 8 * (1 + T) * (Kb + |CE|) + 4 * CL) *
                (Real.sqrt N * (1 + e) * P * d) := mul_le_mul_of_nonneg_right this hrest
            _ = _ := by ring
  · -- Lipschitz bound for `Y^♯`
    set d := |t - s| with hd
    have hd0 : 0 ≤ d := abs_nonneg _
    have hLt := fun z => hL f hS.solution hS.initial b hb t ht s hs ξ z
    have := hprob 0
    have hYc := PairingsAux.abs_fluctPairing_sub_le (f := f) (t := 0) (s := 0) Z₀ Z₀
      (F := b t (shearCos t ξ) 0) (G := b s (shearCos s ξ) 0) (δ := CL * d * P)
      (fun i => (hLt _).1)
      (PairingsAux.abs_integral_sub_le
        (PairingsAux.integrable_of_continuous_bdd (hfacts t ht _ (hcos t ht)).1
          ((hfacts t ht _ (hcos t ht)).2.1 (hc1 t)))
        (PairingsAux.integrable_of_continuous_bdd (hfacts s hs _ (hcos s hs)).1
          ((hfacts s hs _ (hcos s hs)).2.1 (hc1 s))) (fun z => (hLt z).1))
    have hYs := PairingsAux.abs_fluctPairing_sub_le (f := f) (t := 0) (s := 0) Z₀ Z₀
      (F := b t (shearSin t ξ) 0) (G := b s (shearSin s ξ) 0) (δ := CL * d * P)
      (fun i => (hLt _).2)
      (PairingsAux.abs_integral_sub_le
        (PairingsAux.integrable_of_continuous_bdd (hfacts t ht _ (hsin t ht)).1
          ((hfacts t ht _ (hsin t ht)).2.1 (hs1 t)))
        (PairingsAux.integrable_of_continuous_bdd (hfacts s hs _ (hsin s hs)).1
          ((hfacts s hs _ (hsin s hs)).2.1 (hs1 s))) (fun z => (hLt z).2))
    unfold ySharp linFluctPairing
    rw [PairingsAux.ofReal_sub_I_mul_sub]
    refine (PairingsAux.norm_ofReal_sub_I_mul_le _ _).trans ?_
    have hrest : 0 ≤ Real.sqrt N * P * d := by positivity
    have h4 : 4 * CL ≤ 4 + 4 * CK + 8 * (1 + T) * (Kb + |CE|) + 4 * CL := by
      have : 0 ≤ 8 * (1 + T) * (Kb + |CE|) := by positivity
      linarith
    calc _ ≤ 4 * CL * (Real.sqrt N * P * d) := by nlinarith
      _ ≤ (4 + 4 * CK + 8 * (1 + T) * (Kb + |CE|) + 4 * CL) * (Real.sqrt N * P * d) :=
          mul_le_mul_of_nonneg_right h4 hrest
      _ ≤ (4 + 4 * CK + 8 * (1 + T) * (Kb + |CE|) + 4 * CL) * (Real.sqrt N * P * d) * (1 + e) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
      _ = _ := by ring

/-- **Expected suprema of the pairings** (rev3 L2271-2281, R3.7.4; B.7.4): for `a > 1` there is `C`
with, for `|ξ| ≤ 2 N^a`, `E sup_{t ≤ T} |Z^♯ - Y^♯|² ≤ C p² ⟨ξ⟩⁴/N` and
`E sup_{t ≤ T} |Y^♯|² ≤ C log N`. -/
theorem pairing_sup_bounds :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ a : ℝ, 1 < a → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ ξ : Phase, Real.sqrt (phaseNormSq ξ) ≤ 2 * (N : ℝ) ^ a →
      (∫⁻ Z₀, ⨆ t ∈ Set.Icc (0 : ℝ) T,
          ENNReal.ofReal (‖zSharp f t (Φ t Z₀) ξ - ySharp f b t Z₀ ξ‖ ^ 2) ∂(initialLaw fin N) ≤
        ENNReal.ofReal (C * pLong β κ N ^ 2 * phaseBr ξ ^ 4 / N)) ∧
      (∫⁻ Z₀, ⨆ t ∈ Set.Icc (0 : ℝ) T,
          ENNReal.ofReal (‖ySharp f b t Z₀ ξ‖ ^ 2) ∂(initialLaw fin N) ≤
        ENNReal.ofReal (C * Real.log N)) := by
  intro ω T β c κ W n fin ϕ Cg hD C₀ a ha
  have hω : ω = 1 ∨ ω = -1 := by simpa using hD.sign
  have hT : 0 < T := hD.time_pos
  obtain ⟨Cb, hCb⟩ := pairing_bounds_sqrtN ω T β c κ W n fin ϕ Cg hD C₀
  obtain ⟨CZ, hCZ⟩ := Zn_sub_Yn_bound ω T β c κ W n fin ϕ Cg hD C₀ (5 + a) (by linarith)
  obtain ⟨CK, hCK, hK⟩ := adjoint_signed_kernel ω hD.sign T hT W n fin hD.datum
  set Λ0 := (3 + 2 * T) ^ 2 with hΛ0
  set KA := 2 * |CZ| * Λ0 + 2 * |Cb| with hKA
  set M3 := 6 * T + 3 with hM3
  set Ca := KA ^ 2 + 8 * Cb ^ 2 * |CZ| * M3 with hCa
  set Cy := 16 * CK ^ 2 * (5 + a) + (2 * Cb ^ 2 + 2 * M3 * Cb ^ 2) / Real.log 2 with hCy
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hCa0 : 0 ≤ Ca := by positivity
  have hCy0 : 0 ≤ Cy := by
    have : 0 ≤ 5 + a := by linarith
    positivity
  refine ⟨Ca + Cy, fun f φ hS b hb N hN Kε hKε Φ hΦ ξ hξ => ?_⟩
  -- setup
  have hN0 : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hsN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 hN1
  have hprob : ∀ t, IsProbabilityMeasure (vlasovMeasure f t) := fun t =>
    isProbabilityMeasure_vlasovMeasure_of_nonneg (hS.solution.nonneg t) (hS.solution.integrable t)
      (vp_mass_eq_one_of_isLongDatum hω hD.datum hS.solution hS.initial t)
  have hμ0 : vlasovMeasure f 0 = initialMeasure fin := by
    unfold vlasovMeasure initialMeasure; rw [hS.initial]
  have hpin : IsProbabilityMeasure (initialMeasure fin) := hμ0 ▸ hprob 0
  have hpL : IsProbabilityMeasure (initialLaw fin N) := by unfold initialLaw; infer_instance
  set p := pLong β κ N with hp
  have hp1 : 1 ≤ p := PairingsAux.one_le_pLong_aux hD.beta_mem.1 hD.kappa_mem.1.le (by omega)
  set e := (cutoffScale β N)⁻¹ ^ 2 with he
  have he0 : 0 ≤ e := by positivity
  have heN : e ≤ (N : ℝ) ^ 2 :=
    PairingsAux.inv_cutoffScale_sq_le (by linarith [hD.beta_mem.2]) (by omega)
  set P := phaseBr ξ with hP
  have hP1 : 1 ≤ P := PairingsAux.one_le_phaseBr ξ
  set Na := (N : ℝ) ^ a with hNa
  have hNa1 : 1 ≤ Na := Real.one_le_rpow hN1 (by linarith)
  have hPa : P ≤ 3 * Na := by
    have h0 : 0 ≤ phaseNormSq ξ := by unfold phaseNormSq; positivity
    calc P ≤ 1 + Real.sqrt (phaseNormSq ξ) := PairingsAux.sqrt_one_add_le _ h0
      _ ≤ 1 + 2 * Na := by linarith
      _ ≤ 3 * Na := by linarith
  set Q := (1 + e) * P with hQ
  have hQ0 : 0 < Q := by positivity
  set X := T * N * Q with hX
  have hX0 : 0 < X := by positivity
  set M := ⌈X⌉₊ + 1 with hM
  have hM0 : 0 < M := by omega
  have hXM : X ≤ M := by
    rw [hM]; push_cast; linarith [Nat.le_ceil X]
  have hMcount : (M : ℝ) + 1 ≤ M3 * ((N : ℝ) ^ 3 * Na) := by
    have h1 : (M : ℝ) ≤ X + 2 := by
      rw [hM]; push_cast; linarith [Nat.ceil_lt_add_one hX0.le]
    have h2 : X ≤ 6 * T * ((N : ℝ) ^ 3 * Na) := by
      rw [hX, hQ]
      have : 1 + e ≤ 2 * (N : ℝ) ^ 2 := by nlinarith
      calc T * N * ((1 + e) * P) ≤ T * N * ((2 * (N : ℝ) ^ 2) * (3 * Na)) := by gcongr
        _ = 6 * T * ((N : ℝ) ^ 3 * Na) := by ring
    have h3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 * Na := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN1) hNa1
    rw [hM3]; nlinarith
  set h := T / M with hh
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  have hstep : Real.sqrt N * Q * h ≤ 1 / Real.sqrt N := by
    have h1 : h ≤ T / X := div_le_div_of_nonneg_left hT.le hX0 hXM
    have hs : 0 < Real.sqrt N := by positivity
    calc Real.sqrt N * Q * h ≤ Real.sqrt N * Q * (T / X) := by gcongr
      _ = 1 / Real.sqrt N := by
        rw [hX]
        field_simp
        rw [Real.sq_sqrt hNpos.le]
  have hmesh : ∀ k ∈ Finset.range (M + 1), (k : ℝ) * h ∈ Set.Icc (0 : ℝ) T := fun k hk => by
    have hkM : (k : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    refine ⟨by positivity, ?_⟩
    calc (k : ℝ) * h ≤ M * h := by gcongr
      _ = T := by rw [hh]; field_simp
  have hlip : ∀ Z₀ : Config N, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ u ∈ Set.Icc (0 : ℝ) T, |t - u| ≤ h →
      ‖zSharp f t (Φ t Z₀) ξ - zSharp f u (Φ u Z₀) ξ‖ ≤ |Cb| / Real.sqrt N ∧
      ‖ySharp f b t Z₀ ξ - ySharp f b u Z₀ ξ‖ ≤ |Cb| / Real.sqrt N := by
    intro Z₀ t ht u hu htu
    have hb' := (hCb f φ hS b hb N hN Kε hKε Φ hΦ Z₀ ξ).2 t ht u hu
    have key : Cb * Real.sqrt N * (1 + e) * P * |t - u| ≤ |Cb| / Real.sqrt N := by
      calc Cb * Real.sqrt N * (1 + e) * P * |t - u| ≤ |Cb| * (Real.sqrt N * Q * h) := by
            rw [hQ]
            have : Cb * Real.sqrt N * (1 + e) * P * |t - u| =
                Cb * (Real.sqrt N * ((1 + e) * P) * |t - u|) := by ring
            rw [this]
            exact mul_le_mul (le_abs_self _) (by gcongr) (by positivity) (abs_nonneg _)
        _ ≤ |Cb| * (1 / Real.sqrt N) := by gcongr
        _ = |Cb| / Real.sqrt N := by ring
    exact ⟨hb'.1.trans key, hb'.2.trans key⟩
  have hfacts := fun t (ht : t ∈ Set.Icc (0 : ℝ) T) (ζ : Phase → ℝ)
    (hζ : ∃ Λ : ℝ, IsC2Bounded Λ ζ) =>
    PairingsAux.adjoint_data_facts hb hCK (hK f hS.solution hS.initial b hb) ht hζ
  have hbad_count : ∀ x : ℝ, 0 ≤ x →
      2 * ((M : ℝ) + 1) * (x * (N : ℝ) ^ (-(5 + a))) ≤ 2 * x * M3 / (N : ℝ) ^ 2 := by
    intro x hx
    have hr := PairingsAux.rpow_count_eq hN0 a
    have hpos : 0 ≤ (N : ℝ) ^ (-(5 + a)) := by positivity
    calc 2 * ((M : ℝ) + 1) * (x * (N : ℝ) ^ (-(5 + a)))
        ≤ 2 * (M3 * ((N : ℝ) ^ 3 * Na)) * (x * (N : ℝ) ^ (-(5 + a))) := by gcongr
      _ = 2 * x * M3 * ((N : ℝ) ^ (-(5 + a)) * ((N : ℝ) ^ 3 * Na)) := by ring
      _ = 2 * x * M3 / (N : ℝ) ^ 2 := by rw [hr]; ring
  constructor
  · -- part (a): `E sup_t |Z^♯ - Y^♯|² ≲ p² ⟨ξ⟩⁴ / N`
    set c0 := (Λ0 * P ^ 2)⁻¹ with hc0
    have hc0pos : 0 < c0 := by positivity
    have hC2 : ∀ u ∈ Set.Icc (0 : ℝ) T, IsC2Bounded 1 (c0 • shearCos u ξ) ∧
        IsC2Bounded 1 (c0 • shearSin u ξ) := fun u hu => by
      have h := PairingsAux.isC2Bounded_shear hu ξ
      have e1 : |c0| * ((3 + 2 * T) ^ 2 * P ^ 2) = 1 := by
        rw [abs_of_pos hc0pos, hc0, hΛ0]; field_simp
      exact ⟨(PairingsAux.isC2Bounded_smul h.1 c0).mono e1.le,
        (PairingsAux.isC2Bounded_smul h.2 c0).mono e1.le⟩
    have hlinc : ∀ u ∈ Set.Icc (0 : ℝ) T, ∀ Z₀ : Config N,
        linFluctPairing f b u (c0 • shearCos u ξ) Z₀ = c0 * linFluctPairing f b u (shearCos u ξ) Z₀ ∧
        linFluctPairing f b u (c0 • shearSin u ξ) Z₀ =
          c0 * linFluctPairing f b u (shearSin u ξ) Z₀ := fun u hu Z₀ => by
      unfold linFluctPairing
      rw [(hfacts u hu _ ⟨_, (PairingsAux.isC2Bounded_shear hu ξ).1⟩).2.2 c0,
        (hfacts u hu _ ⟨_, (PairingsAux.isC2Bounded_shear hu ξ).2⟩).2.2 c0,
        PairingsAux.fluctPairing_smul, PairingsAux.fluctPairing_smul]
      exact ⟨rfl, rfl⟩
    set U : ℕ → Set (Config N) := fun k => {Z₀ | CZ * (p / Real.sqrt N) <
      |fluctPairing f (c0 • shearCos (k * h) ξ) (k * h) (Φ (k * h) Z₀) -
        linFluctPairing f b (k * h) (c0 • shearCos (k * h) ξ) Z₀|} with hU
    set V : ℕ → Set (Config N) := fun k => {Z₀ | CZ * (p / Real.sqrt N) <
      |fluctPairing f (c0 • shearSin (k * h) ξ) (k * h) (Φ (k * h) Z₀) -
        linFluctPairing f b (k * h) (c0 • shearSin (k * h) ξ) Z₀|} with hV
    have hNr : 0 ≤ (N : ℝ) ^ (-(5 + a)) := by positivity
    have hUm : ∀ k ∈ Finset.range (M + 1),
        initialLaw fin N (U k) ≤ ENNReal.ofReal (|CZ| * (N : ℝ) ^ (-(5 + a))) := fun k hk =>
      (hCZ f φ hS b hb N hN Kε hKε Φ hΦ (k * h) (hmesh k hk) _ (hC2 _ (hmesh k hk)).1).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hNr))
    have hVm : ∀ k ∈ Finset.range (M + 1),
        initialLaw fin N (V k) ≤ ENNReal.ofReal (|CZ| * (N : ℝ) ^ (-(5 + a))) := fun k hk =>
      (hCZ f φ hS b hb N hN Kε hKε Φ hΦ (k * h) (hmesh k hk) _ (hC2 _ (hmesh k hk)).2).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hNr))
    have hBad := PairingsAux.measure_mesh_union_le (P := initialLaw fin N) M U V
      (by positivity) hUm hVm
    -- the bound off the bad event, at the mesh points
    have hgoodk : ∀ Z₀ ∉ ⋃ k ∈ Finset.range (M + 1), (U k ∪ V k), ∀ k ∈ Finset.range (M + 1),
        ‖zSharp f (k * h) (Φ (k * h) Z₀) ξ - ySharp f b (k * h) Z₀ ξ‖ ≤
          2 * |CZ| * Λ0 * P ^ 2 * p / Real.sqrt N := by
      intro Z₀ hZ k hk
      have hZk : Z₀ ∉ U k ∧ Z₀ ∉ V k := by
        have : Z₀ ∉ U k ∪ V k := fun h' => hZ (Set.mem_biUnion hk h')
        exact ⟨fun h' => this (Or.inl h'), fun h' => this (Or.inr h')⟩
      obtain ⟨h1, h2⟩ := hlinc _ (hmesh k hk) Z₀
      have hU' := hZk.1
      have hV' := hZk.2
      simp only [hU, hV, Set.mem_ofPred_eq, not_lt, h1, h2, PairingsAux.fluctPairing_smul,
        ← mul_sub, abs_mul, abs_of_pos hc0pos] at hU' hV'
      have hs : 0 < Real.sqrt N := by positivity
      have hdiv : ∀ x : ℝ, c0 * x ≤ CZ * (p / Real.sqrt N) →
          x ≤ |CZ| * Λ0 * P ^ 2 * p / Real.sqrt N := fun x hx => by
        have hx' : x ≤ CZ * (p / Real.sqrt N) / c0 := by rw [le_div_iff₀ hc0pos]; linarith
        refine hx'.trans ?_
        rw [hc0, div_inv_eq_mul]
        have : CZ * (p / Real.sqrt N) * (Λ0 * P ^ 2) ≤ |CZ| * (p / Real.sqrt N) * (Λ0 * P ^ 2) := by
          gcongr; exact le_abs_self _
        refine this.trans (le_of_eq ?_)
        ring
      unfold zSharp ySharp
      rw [PairingsAux.ofReal_sub_I_mul_sub]
      refine (PairingsAux.norm_ofReal_sub_I_mul_le _ _).trans ?_
      have e3 : 2 * |CZ| * Λ0 * P ^ 2 * p / Real.sqrt N =
          |CZ| * Λ0 * P ^ 2 * p / Real.sqrt N + |CZ| * Λ0 * P ^ 2 * p / Real.sqrt N := by ring
      have := hdiv _ hU'
      have := hdiv _ hV'
      linarith
    refine (PairingsAux.lintegral_iSup_le_of_good
      (fun t Z₀ => ‖zSharp f t (Φ t Z₀) ξ - ySharp f b t Z₀ ξ‖ ^ 2)
      (⋃ k ∈ Finset.range (M + 1), (U k ∪ V k))
      (A := KA ^ 2 * P ^ 4 * p ^ 2 / N) (B := 4 * Cb ^ 2 * N) (by positivity) (by positivity)
      (by positivity) ?_ ?_ hBad).trans (ENNReal.ofReal_le_ofReal ?_)
    · -- good event
      intro Z₀ hZ t ht
      obtain ⟨k, hk, hkT, hkt⟩ := PairingsAux.exists_mesh_point hT hM0 ht
      have hl := hlip Z₀ t ht _ hkT hkt
      have hg := hgoodk Z₀ hZ k hk
      have hs : 0 < Real.sqrt N := by positivity
      have hnorm : ‖zSharp f t (Φ t Z₀) ξ - ySharp f b t Z₀ ξ‖ ≤ KA * P ^ 2 * p / Real.sqrt N := by
        have e1 : zSharp f t (Φ t Z₀) ξ - ySharp f b t Z₀ ξ =
            (zSharp f (k * h) (Φ (k * h) Z₀) ξ - ySharp f b (k * h) Z₀ ξ) +
            (zSharp f t (Φ t Z₀) ξ - zSharp f (k * h) (Φ (k * h) Z₀) ξ) -
            (ySharp f b t Z₀ ξ - ySharp f b (k * h) Z₀ ξ) := by ring
        rw [e1]
        refine (norm_sub_le _ _).trans ?_
        have := norm_add_le (zSharp f (k * h) (Φ (k * h) Z₀) ξ - ySharp f b (k * h) Z₀ ξ)
          (zSharp f t (Φ t Z₀) ξ - zSharp f (k * h) (Φ (k * h) Z₀) ξ)
        have hP2p : 1 ≤ P ^ 2 * p := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) hp1
        have : 2 * |Cb| ≤ 2 * |Cb| * (P ^ 2 * p) := le_mul_of_one_le_right (by positivity) hP2p
        have e2 : KA * P ^ 2 * p / Real.sqrt N = 2 * |CZ| * Λ0 * P ^ 2 * p / Real.sqrt N +
            2 * |Cb| * (P ^ 2 * p) / Real.sqrt N := by rw [hKA]; ring
        rw [e2]
        have : |Cb| / Real.sqrt N + |Cb| / Real.sqrt N ≤ 2 * |Cb| * (P ^ 2 * p) / Real.sqrt N := by
          rw [← add_div]; gcongr; linarith
        linarith [hl.1, hl.2]
      calc ‖zSharp f t (Φ t Z₀) ξ - ySharp f b t Z₀ ξ‖ ^ 2 ≤ (KA * P ^ 2 * p / Real.sqrt N) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = KA ^ 2 * P ^ 4 * p ^ 2 / N := by
            rw [div_pow, Real.sq_sqrt hNpos.le]; ring
    · -- everywhere
      intro Z₀ t ht
      have hb' := (hCb f φ hS b hb N hN Kε hKε Φ hΦ Z₀ ξ).1 t ht
      have : ‖zSharp f t (Φ t Z₀) ξ - ySharp f b t Z₀ ξ‖ ≤ 2 * |Cb| * Real.sqrt N := by
        refine (norm_sub_le _ _).trans ?_
        have := mul_le_mul_of_nonneg_right (le_abs_self Cb) (Real.sqrt_nonneg (N : ℝ))
        linarith [hb'.1, hb'.2]
      calc ‖zSharp f t (Φ t Z₀) ξ - ySharp f b t Z₀ ξ‖ ^ 2 ≤ (2 * |Cb| * Real.sqrt N) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = 4 * Cb ^ 2 * N := by rw [mul_pow, Real.sq_sqrt hNpos.le, mul_pow, sq_abs]; ring
    · -- the final arithmetic
      have hc := hbad_count |CZ| (abs_nonneg _)
      have hP4p : 1 ≤ P ^ 4 * p ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1)
        (one_le_pow₀ hp1)
      have h1 : 4 * Cb ^ 2 * N * (2 * ((M : ℝ) + 1) * (|CZ| * (N : ℝ) ^ (-(5 + a)))) ≤
          8 * Cb ^ 2 * |CZ| * M3 * (P ^ 4 * p ^ 2) / N := by
        calc 4 * Cb ^ 2 * N * (2 * ((M : ℝ) + 1) * (|CZ| * (N : ℝ) ^ (-(5 + a))))
            ≤ 4 * Cb ^ 2 * N * (2 * |CZ| * M3 / (N : ℝ) ^ 2) := by gcongr
          _ = 8 * Cb ^ 2 * |CZ| * M3 / N := by field_simp; ring
          _ ≤ 8 * Cb ^ 2 * |CZ| * M3 * (P ^ 4 * p ^ 2) / N :=
              div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hP4p) hNpos.le
      have h2 : (Ca + Cy) * p ^ 2 * P ^ 4 / N =
          KA ^ 2 * P ^ 4 * p ^ 2 / N + 8 * Cb ^ 2 * |CZ| * M3 * (P ^ 4 * p ^ 2) / N +
            Cy * p ^ 2 * P ^ 4 / N := by rw [hCa]; ring
      rw [h2]
      have : 0 ≤ Cy * p ^ 2 * P ^ 4 / N := by positivity
      linarith
  · -- part (b): `E sup_t |Y^♯|² ≲ log N`, by Hoeffding at the mesh points
    have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
    have hlog0 : 0 ≤ Real.log N := hlog2.le.trans hlogN
    have h5a : 0 ≤ 5 + a := by linarith
    set θ := Real.sqrt (2 * CK ^ 2 * (5 + a) * Real.log N) with hθ
    have hθ0 : 0 ≤ θ := Real.sqrt_nonneg _
    have hθsq : θ ^ 2 = 2 * CK ^ 2 * (5 + a) * Real.log N := Real.sq_sqrt (by positivity)
    have hs : 0 < Real.sqrt N := by positivity
    have hgc : ∀ u ∈ Set.Icc (0 : ℝ) T, Continuous (b u (shearCos u ξ) 0) ∧
        (∀ z, |b u (shearCos u ξ) 0 z| ≤ CK) ∧ Continuous (b u (shearSin u ξ) 0) ∧
        (∀ z, |b u (shearSin u ξ) 0 z| ≤ CK) := fun u hu => by
      have h1 := hfacts u hu _ ⟨_, (PairingsAux.isC2Bounded_shear hu ξ).1⟩
      have h2 := hfacts u hu _ ⟨_, (PairingsAux.isC2Bounded_shear hu ξ).2⟩
      exact ⟨h1.1, h1.2.1 fun y => by rw [PairingsAux.shearCos_eq]; exact Real.abs_cos_le_one _,
        h2.1, h2.2.1 fun y => by rw [PairingsAux.shearSin_eq]; exact Real.abs_sin_le_one _⟩
    -- one Hoeffding bound
    have hone : ∀ g : Phase → ℝ, Continuous g → (∀ z, |g z| ≤ CK) →
        initialLaw fin N {Z₀ | θ < |fluctPairing f g 0 Z₀|} ≤
          ENNReal.ofReal (2 * (N : ℝ) ^ (-(5 + a))) := by
      intro g hg hgK
      have hsub : {Z₀ : Config N | θ < |fluctPairing f g 0 Z₀|} ⊆
          {Z | Real.sqrt N * θ ≤ |∑ i, (g (Z i) - ∫ z, g z ∂(initialMeasure fin))|} := by
        intro Z hZ
        simp only [Set.mem_ofPred_eq] at hZ ⊢
        rw [← hμ0, ← PairingsAux.abs_fluctPairing_mul_sqrt f hN0 g 0 Z, mul_comm _ (Real.sqrt N)]
        exact mul_le_mul_of_nonneg_left hZ.le hs.le
      refine (measure_mono hsub).trans ((PairingsAux.initialLaw_hoeffding hN0 hg hCK hgK
        (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
      congr 1
      rw [← PairingsAux.exp_neg_log_eq hN0 a]
      congr 1
      rw [mul_pow, Real.sq_sqrt hNpos.le, hθsq]
      field_simp
    set U : ℕ → Set (Config N) := fun k => {Z₀ | θ <
      |fluctPairing f (b (k * h) (shearCos (k * h) ξ) 0) 0 Z₀|} with hU
    set V : ℕ → Set (Config N) := fun k => {Z₀ | θ <
      |fluctPairing f (b (k * h) (shearSin (k * h) ξ) 0) 0 Z₀|} with hV
    have hUm : ∀ k ∈ Finset.range (M + 1),
        initialLaw fin N (U k) ≤ ENNReal.ofReal (2 * (N : ℝ) ^ (-(5 + a))) := fun k hk =>
      hone _ (hgc _ (hmesh k hk)).1 (hgc _ (hmesh k hk)).2.1
    have hVm : ∀ k ∈ Finset.range (M + 1),
        initialLaw fin N (V k) ≤ ENNReal.ofReal (2 * (N : ℝ) ^ (-(5 + a))) := fun k hk =>
      hone _ (hgc _ (hmesh k hk)).2.2.1 (hgc _ (hmesh k hk)).2.2.2
    have hBad := PairingsAux.measure_mesh_union_le (P := initialLaw fin N) M U V
      (by positivity) hUm hVm
    refine (PairingsAux.lintegral_iSup_le_of_good
      (fun t Z₀ => ‖ySharp f b t Z₀ ξ‖ ^ 2)
      (⋃ k ∈ Finset.range (M + 1), (U k ∪ V k))
      (A := 16 * CK ^ 2 * (5 + a) * Real.log N + 2 * Cb ^ 2) (B := Cb ^ 2 * N)
      (by positivity) (by positivity) (by positivity) ?_ ?_ hBad).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · -- good event
      intro Z₀ hZ t ht
      obtain ⟨k, hk, hkT, hkt⟩ := PairingsAux.exists_mesh_point hT hM0 ht
      have hl := (hlip Z₀ t ht _ hkT hkt).2
      have hZk : Z₀ ∉ U k ∧ Z₀ ∉ V k := by
        have : Z₀ ∉ U k ∪ V k := fun h' => hZ (Set.mem_biUnion hk h')
        exact ⟨fun h' => this (Or.inl h'), fun h' => this (Or.inr h')⟩
      have hU' := hZk.1
      have hV' := hZk.2
      simp only [hU, hV, Set.mem_ofPred_eq, not_lt] at hU' hV'
      have hYk : ‖ySharp f b (k * h) Z₀ ξ‖ ≤ 2 * θ := by
        unfold ySharp linFluctPairing
        refine (PairingsAux.norm_ofReal_sub_I_mul_le _ _).trans ?_
        linarith
      have hCbs : |Cb| / Real.sqrt N ≤ |Cb| := div_le_self (abs_nonneg _) hsN
      have hY : ‖ySharp f b t Z₀ ξ‖ ≤ 2 * θ + |Cb| := by
        have e1 : ySharp f b t Z₀ ξ = ySharp f b (k * h) Z₀ ξ +
            (ySharp f b t Z₀ ξ - ySharp f b (k * h) Z₀ ξ) := by ring
        rw [e1]
        refine (norm_add_le _ _).trans ?_
        linarith
      calc ‖ySharp f b t Z₀ ξ‖ ^ 2 ≤ (2 * θ + |Cb|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hY 2
        _ ≤ 2 * (2 * θ) ^ 2 + 2 * |Cb| ^ 2 := PairingsAux.add_sq_le_two_mul _ _
        _ = 16 * CK ^ 2 * (5 + a) * Real.log N + 2 * Cb ^ 2 := by rw [sq_abs, mul_pow, hθsq]; ring
    · -- everywhere
      intro Z₀ t ht
      have hb' := ((hCb f φ hS b hb N hN Kε hKε Φ hΦ Z₀ ξ).1 t ht).2
      have : ‖ySharp f b t Z₀ ξ‖ ≤ |Cb| * Real.sqrt N :=
        hb'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
      calc ‖ySharp f b t Z₀ ξ‖ ^ 2 ≤ (|Cb| * Real.sqrt N) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = Cb ^ 2 * N := by rw [mul_pow, Real.sq_sqrt hNpos.le, sq_abs]
    · -- the final arithmetic
      have hc := hbad_count 2 (by norm_num)
      have h1 : Cb ^ 2 * N * (2 * ((M : ℝ) + 1) * (2 * (N : ℝ) ^ (-(5 + a)))) ≤
          2 * M3 * Cb ^ 2 := by
        calc Cb ^ 2 * N * (2 * ((M : ℝ) + 1) * (2 * (N : ℝ) ^ (-(5 + a))))
            ≤ Cb ^ 2 * N * (2 * 2 * M3 / (N : ℝ) ^ 2) := by gcongr
          _ = 4 * M3 * Cb ^ 2 / N := by field_simp; ring
          _ ≤ 2 * M3 * Cb ^ 2 := by
              rw [div_le_iff₀ hNpos]
              calc 4 * M3 * Cb ^ 2 = 2 * M3 * Cb ^ 2 * 2 := by ring
                _ ≤ 2 * M3 * Cb ^ 2 * N := mul_le_mul_of_nonneg_left hN2 (by positivity)
      have h2 : 2 * Cb ^ 2 + 2 * M3 * Cb ^ 2 ≤
          (2 * Cb ^ 2 + 2 * M3 * Cb ^ 2) / Real.log 2 * Real.log N := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
        exact mul_le_mul_of_nonneg_left hlogN (by positivity)
      have h3 : (Ca + Cy) * Real.log N = Ca * Real.log N + 16 * CK ^ 2 * (5 + a) * Real.log N +
          (2 * Cb ^ 2 + 2 * M3 * Cb ^ 2) / Real.log 2 * Real.log N := by rw [hCy]; ring
      rw [h3]
      have : 0 ≤ Ca * Real.log N := by positivity
      linarith

end CoulombCutoff
