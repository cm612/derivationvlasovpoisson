module

public import CoulombCutoff.Long.S7Fluct.AdjointAux
public import CoulombCutoff.Infra.Flow.Shears

/-!
# Shear tests and the signed kernel of the adjoint solution (rev3 §7, B.7.4 support)

Support for `adjoint_shear_lipschitz` and `adjoint_signed_kernel` (rev3 L2254-2268, R3.7.4; node
B.7.4), upstream of `Pairings.lean` (where `shearCos`, `shearSin` are defined; here they appear as
`z ↦ cos⟨ξ, S_u z⟩ = cosTest ξ (xShear (-u) z)`):
* `isC2Bounded_cosTest_xShear`, `isC2Bounded_sinTest_xShear`: the shear tests are `C²_b`;
* `exists_hasDerivAt_cosTest_xShear_along` (and `sin`): along a characteristic of `eq:vp` the
  shear test changes at rate `≤ (|u| |ξ_x| + |ξ_v|) |E_u|` ("`φ_{t,ξ}` solves free transport",
  L2265: only the field term survives);
* `AdjointInput.shear_lipschitz_aux`: for an adjoint family and a family of tests `φ_u` with
  `|φ_u| ≤ 1` changing at rate `≤ L` along characteristics,
  `|b_0^{t,φ_t} - b_0^{s,φ_s}| ≤ e^{C₀T} |t - s| (C₀ e^{C₀(T+2)} + L)` (L2265-2268: the `j = 0`
  bound and the equation on the intervening interval, plus uniqueness, which makes
  `b^{t,φ_t} - b^{s,φ_s}` a solution with final datum `b_s^{t,φ_t} - φ_s` at `s`);
* `mild_kernel_measure` (leaf): a bounded continuous solution of the mild equation with a signed
  kernel of total variation `≤ C₀` is represented at `(0, z)` by a pair of finite measures of total
  mass `≤ e^{C₀ T}` (the Neumann series, L2258-2263).

Differs from the paper: none in substance.

Main declarations: `shearPairingCLM`, `isC2Bounded_cosTest_xShear`,
`exists_hasDerivAt_cosTest_xShear_along`, `AdjointInput.shear_lipschitz_aux`,
`mild_kernel_measure`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The sheared pairing `z ↦ ⟨ξ_x, x - u v⟩ + ⟨ξ_v, v⟩` as a continuous linear form (B.7.4
helper). -/
noncomputable def shearPairingCLM (u : ℝ) (ξ : Phase) : Phase →L[ℝ] ℝ :=
  (innerSL ℝ ξ.1).comp (ContinuousLinearMap.fst ℝ Pos Pos + (-u) • ContinuousLinearMap.snd ℝ Pos Pos) +
    (innerSL ℝ ξ.2).comp (ContinuousLinearMap.snd ℝ Pos Pos)

/-- Value of `shearPairingCLM` (B.7.4 helper). -/
theorem shearPairingCLM_apply (u : ℝ) (ξ z : Phase) :
    shearPairingCLM u ξ z = inner ℝ ξ.1 (z.1 + (-u) • z.2) + inner ℝ ξ.2 z.2 := by
  simp [shearPairingCLM, innerSL_apply_apply, inner_add_right, inner_neg_right,
    real_inner_smul_right]

/-- `cos⟨ξ, S_u ·⟩ = cos ∘ shearPairingCLM u ξ` (B.7.4 helper). -/
theorem cosTest_xShear_eq (u : ℝ) (ξ : Phase) :
    (fun z => cosTest ξ (xShear (-u) z)) = Real.cos ∘ shearPairingCLM u ξ := by
  funext z
  rw [Function.comp_apply, shearPairingCLM_apply]
  rfl

/-- `sin⟨ξ, S_u ·⟩ = sin ∘ shearPairingCLM u ξ` (B.7.4 helper). -/
theorem sinTest_xShear_eq (u : ℝ) (ξ : Phase) :
    (fun z => sinTest ξ (xShear (-u) z)) = Real.sin ∘ shearPairingCLM u ξ := by
  funext z
  rw [Function.comp_apply, shearPairingCLM_apply]
  rfl

/-- A `C²` function of one variable with derivatives bounded by `1`, composed with a continuous
linear form `L`, is in the `C²_b` ball of radius `(1 + ‖L‖)²` (copy of `isC2Bounded_comp_clm`,
which sits downstream; B.7.4 helper). -/
theorem isC2Bounded_comp_clm_aux {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hgb : ∀ k : ℕ, ∀ x, |iteratedDeriv k g x| ≤ 1) (L : Phase →L[ℝ] ℝ) :
    IsC2Bounded ((1 + ‖L‖) ^ 2) (g ∘ L) := by
  refine ⟨hg.comp L.contDiff, fun k hk z => ?_⟩
  rw [L.iteratedFDeriv_comp_right hg z (by exact_mod_cast hk)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have h1 : |iteratedDeriv k g (L z)| ≤ 1 := hgb k _
  have hL : 0 ≤ ‖L‖ := norm_nonneg _
  have h2 : ‖L‖ ^ k ≤ (1 + ‖L‖) ^ 2 :=
    calc ‖L‖ ^ k ≤ (1 + ‖L‖) ^ k := pow_le_pow_left₀ hL (by linarith) k
      _ ≤ (1 + ‖L‖) ^ 2 := pow_le_pow_right₀ (by linarith) hk
  calc |iteratedDeriv k g (L z)| * ‖L‖ ^ k ≤ 1 * (1 + ‖L‖) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = _ := one_mul _

/-- The shear cosine test is `C²_b` (B.7.4 helper). -/
theorem isC2Bounded_cosTest_xShear (u : ℝ) (ξ : Phase) :
    ∃ Λ : ℝ, IsC2Bounded Λ (fun z => cosTest ξ (xShear (-u) z)) :=
  ⟨_, by
    rw [cosTest_xShear_eq]
    exact isC2Bounded_comp_clm_aux Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one _⟩

/-- The shear sine test is `C²_b` (B.7.4 helper). -/
theorem isC2Bounded_sinTest_xShear (u : ℝ) (ξ : Phase) :
    ∃ Λ : ℝ, IsC2Bounded Λ (fun z => sinTest ξ (xShear (-u) z)) :=
  ⟨_, by
    rw [sinTest_xShear_eq]
    exact isC2Bounded_comp_clm_aux Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one _⟩

/-- The sheared pairing along a characteristic of `eq:vp` (B.7.4 helper): its derivative is
`⟨ξ_x, -u E_u⟩ + ⟨ξ_v, E_u⟩` (free transport cancels the `v`-terms). -/
theorem hasDerivAt_shearPairing_along {ω : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ → Phase → Phase}
    (hχ : IsVlasovCharacteristic ω f χ) (ξ : Phase) (s : ℝ) (z : Phase) (u : ℝ) :
    HasDerivAt (fun u' => shearPairingCLM u' ξ (χ u' s z))
      (inner ℝ ξ.1 ((-u) • selfField ω f u (χ u s z).1) +
        inner ℝ ξ.2 (selfField ω f u (χ u s z).1)) u := by
  have hd := hχ.deriv s z u
  have hX0 := (hasFDerivAt_fst (𝕜 := ℝ) (E := Pos) (F := Pos) (p := χ u s z)).comp_hasDerivAt u hd
  have hV0 := (hasFDerivAt_snd (𝕜 := ℝ) (E := Pos) (F := Pos) (p := χ u s z)).comp_hasDerivAt u hd
  have hX : HasDerivAt (fun r => (χ r s z).1) (χ u s z).2 u := hX0
  have hV : HasDerivAt (fun r => (χ r s z).2) (selfField ω f u (χ u s z).1) u := hV0
  have hXV : HasDerivAt (fun r => (χ r s z).1 + (-r) • (χ r s z).2)
      ((χ u s z).2 + ((-u) • selfField ω f u (χ u s z).1 + (-1 : ℝ) • (χ u s z).2)) u :=
    hX.add ((hasDerivAt_id u).neg.smul hV)
  have h1 := ((hasDerivAt_const u ξ.1).inner ℝ hXV).add ((hasDerivAt_const u ξ.2).inner ℝ hV)
  have e : (χ u s z).2 + ((-u) • selfField ω f u (χ u s z).1 + (-1 : ℝ) • (χ u s z).2) =
      (-u) • selfField ω f u (χ u s z).1 := by module
  rw [e] at h1
  simp only [inner_zero_left, add_zero] at h1
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u' => ?_)
  simp only [shearPairingCLM_apply]
  rfl

/-- `|⟨ξ_x, -u E⟩ + ⟨ξ_v, E⟩| ≤ (|u| |ξ_x| + |ξ_v|) |E|` (B.7.4 helper). -/
theorem abs_shearPairing_deriv_le (ξ : Phase) (u : ℝ) (E : Pos) :
    |inner ℝ ξ.1 ((-u) • E) + inner ℝ ξ.2 E| ≤ (|u| * ‖ξ.1‖ + ‖ξ.2‖) * ‖E‖ := by
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_real_inner_le_norm ξ.1 ((-u) • E)
  have h2 := abs_real_inner_le_norm ξ.2 E
  rw [norm_smul, Real.norm_eq_abs, abs_neg] at h1
  nlinarith [norm_nonneg ξ.1, norm_nonneg E, abs_nonneg u]

/-- The shear cosine test along a characteristic changes at rate `≤ (|u| |ξ_x| + |ξ_v|) |E_u|`
(B.7.4 helper). -/
theorem exists_hasDerivAt_cosTest_xShear_along {ω : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ → Phase → Phase} (hχ : IsVlasovCharacteristic ω f χ) (ξ : Phase) (s : ℝ)
    (z : Phase) (u : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun u' => cosTest ξ (xShear (-u') (χ u' s z))) d u ∧
      |d| ≤ (|u| * ‖ξ.1‖ + ‖ξ.2‖) * ‖selfField ω f u (χ u s z).1‖ := by
  have h := (hasDerivAt_shearPairing_along hχ ξ s z u).cos
  refine ⟨_, h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u' => ?_), ?_⟩
  · show cosTest ξ (xShear (-u') (χ u' s z)) = Real.cos (shearPairingCLM u' ξ (χ u' s z))
    rw [shearPairingCLM_apply]; rfl
  · rw [abs_mul, abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
      (abs_shearPairing_deriv_le ξ u _)

/-- The shear sine test along a characteristic changes at rate `≤ (|u| |ξ_x| + |ξ_v|) |E_u|`
(B.7.4 helper). -/
theorem exists_hasDerivAt_sinTest_xShear_along {ω : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ → Phase → Phase} (hχ : IsVlasovCharacteristic ω f χ) (ξ : Phase) (s : ℝ)
    (z : Phase) (u : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun u' => sinTest ξ (xShear (-u') (χ u' s z))) d u ∧
      |d| ≤ (|u| * ‖ξ.1‖ + ‖ξ.2‖) * ‖selfField ω f u (χ u s z).1‖ := by
  have h := (hasDerivAt_shearPairing_along hχ ξ s z u).sin
  refine ⟨_, h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u' => ?_), ?_⟩
  · show sinTest ξ (xShear (-u') (χ u' s z)) = Real.sin (shearPairingCLM u' ξ (χ u' s z))
    rw [shearPairingCLM_apply]; rfl
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (abs_shearPairing_deriv_le ξ u _)

namespace AdjointInput

variable {ω : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ → Phase → Phase} {T CA Cχ C0 CE : ℝ}

/-- **Lipschitz dependence on the final time** (rev3 L2265-2268; B.7.4 helper): for an adjoint
family `b` and tests `φ_u ∈ C²_b` with `|φ_u| ≤ 1` changing at rate `≤ L` along the
characteristics on `[0, T]`,
`|b_0^{t,φ_t}(z) - b_0^{s,φ_s}(z)| ≤ e^{C₀ T} |t - s| (C₀ e^{C₀(T+2)} + L)`.
Route: `D = b^{t,φ_t} - b^{s,φ_s}` solves the equation (`isAdjointEquation_sub`) with
`D_s = b_s^{t,φ_t} - φ_s`; along the characteristic from `s` to `t`, the mild form
(`mild_window`) and the mean value theorem give `|D_s| ≤ |t - s| (C₀ sup|b^{t,φ_t}| + L)`; the
`j = 0` bound (`abs_le_of_window`) for `b^{t,φ_t}` and then for `D` concludes. -/
theorem shear_lipschitz_aux (H : AdjointInput ω f χ T CA Cχ C0 CE)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b)
    {φ : ℝ → Phase → ℝ} (hφ2 : ∀ u, ∃ Λ : ℝ, IsC2Bounded Λ (φ u)) (hφ1 : ∀ u z, |φ u z| ≤ 1)
    {L : ℝ}
    (hφd : ∀ s z, ∀ u ∈ Set.Icc (0 : ℝ) T,
      ∃ d : ℝ, HasDerivAt (fun u' => φ u' (χ u' s z)) d u ∧ |d| ≤ L)
    {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (hs : s ∈ Set.Icc (0 : ℝ) T) (z : Phase) :
    |b t (φ t) 0 z - b s (φ s) 0 z| ≤
      Real.exp (C0 * T) * (|t - s| * (C0 * Real.exp (C0 * (T + 2)) + L)) := by
  have hT := H.T_pos
  have hC0 := H.C0_nonneg
  have win : ∀ u ∈ Set.Icc (0 : ℝ) T, u ∈ Set.Ioo (-1 : ℝ) (T + 1) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have icc : ∀ u ∈ Set.Icc (0 : ℝ) T, u ∈ Set.Icc (-1 : ℝ) (T + 1) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨hβ, Λβ, hβC⟩ := hb t ht (φ t) (hφ2 t)
  obtain ⟨hγ, Λγ, hγC⟩ := hb s hs (φ s) (hφ2 s)
  set β := b t (φ t) with hβdef
  set γ := b s (φ s) with hγdef
  set Mβ := Real.exp (C0 * (T + 2)) with hMβ
  have hβb : ∀ u ∈ Set.Icc (0 : ℝ) T, ∀ y, |β u y| ≤ Mβ := by
    intro u hu y
    have h1 := H.abs_le_of_window (win t ht) hβ.toIsAdjointEquation hβC (M := 1)
      (fun y => by rw [hβ.terminal]; exact hφ1 t y) u (win u hu) y
    refine h1.trans ?_
    rw [one_mul]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [abs_le]; constructor <;> linarith [hu.1, hu.2, ht.1, ht.2]
  have hA : ∀ u ∈ Set.Icc (0 : ℝ) T, ∀ x, |adjointSource ω f β u x| ≤ C0 * Mβ := fun u hu x =>
    H.src_abs u (icc u hu) β Λβ Mβ (hβC.isC2Bounded (icc u hu)) (hβb u hu) x
  have hsub : Set.uIcc s t ⊆ Set.Icc (0 : ℝ) T := Set.uIcc_subset_Icc hs ht
  have hDs : ∀ y, |β s y - φ s y| ≤ |t - s| * (C0 * Mβ + L) := by
    intro y
    obtain ⟨-, hmild⟩ := H.mild_window hβ.toIsAdjointEquation hβC (win s hs) (win t ht) y
    rw [hβ.terminal] at hmild
    have hI : ‖∫ r in s..t, adjointSource ω f β r (χ r s y).1‖ ≤ C0 * Mβ * |t - s| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => by
        rw [Real.norm_eq_abs]; exact hA r (hsub (Set.uIoc_subset_uIcc hr)) _
    rw [Real.norm_eq_abs] at hI
    have hMV : ‖(fun u' => φ u' (χ u' s y)) t - (fun u' => φ u' (χ u' s y)) s‖ ≤ L * ‖t - s‖ := by
      refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (G := ℝ)
        (f := fun u' => φ u' (χ u' s y)) (C := L) (fun u hu => ?_) (fun u hu => ?_)
        (convex_Icc 0 T) hs ht
      · obtain ⟨d, hd, -⟩ := hφd s y u hu
        exact hd.differentiableAt
      · obtain ⟨d, hd, hdl⟩ := hφd s y u hu
        rw [hd.deriv, Real.norm_eq_abs]; exact hdl
    simp only [H.char.self, Real.norm_eq_abs] at hMV
    rw [hmild]
    have e2 : φ t (χ t s y) + (∫ r in s..t, adjointSource ω f β r (χ r s y).1) - φ s y =
        (φ t (χ t s y) - φ s y) + ∫ r in s..t, adjointSource ω f β r (χ r s y).1 := by ring
    rw [e2]
    calc _ ≤ L * |t - s| + C0 * Mβ * |t - s| := (abs_add_le _ _).trans (add_le_add hMV hI)
      _ = |t - s| * (C0 * Mβ + L) := by ring
  have hDeq := H.isAdjointEquation_sub hβ.toIsAdjointEquation hγ.toIsAdjointEquation hβC hγC
  have hDs' : ∀ y, |(β - γ) s y| ≤ |t - s| * (C0 * Mβ + L) := fun y => by
    simp only [Pi.sub_apply]; rw [hγ.terminal]; exact hDs y
  have h0 := H.abs_le_of_window (win s hs) hDeq (hβC.sub hγC) hDs' 0
    ⟨by norm_num, by linarith⟩ z
  have hexp : Real.exp (C0 * |0 - s|) ≤ Real.exp (C0 * T) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [zero_sub, abs_neg, abs_of_nonneg hs.1]; exact hs.2
  have hM0 : 0 ≤ |t - s| * (C0 * Mβ + L) := (abs_nonneg _).trans (hDs' 0)
  calc |β 0 z - γ 0 z| = |(β - γ) 0 z| := rfl
    _ ≤ (|t - s| * (C0 * Mβ + L)) * Real.exp (C0 * |0 - s|) := h0
    _ ≤ (|t - s| * (C0 * Mβ + L)) * Real.exp (C0 * T) := mul_le_mul_of_nonneg_left hexp hM0
    _ = _ := by ring

end AdjointInput

/-- **Measure representation of the mild solution** (rev3 L2258-2263, R3.7.4; B.7.4 leaf, risk M):
let `k : [0,T] × ℝ³ × ℝ⁶ → ℝ` be measurable with `∫ |k_r(x, ·)| ≤ C₀`, and `χ` continuous. For
`t ∈ [0, T]` and `z` there are finite measures `μ±` of total mass `≤ e^{C₀ T}` with
`b_0(z) = ∫ ζ dμ⁺ - ∫ ζ dμ⁻` for every bounded continuous `ζ` and every bounded continuous solution
`b` on `[0, T] × ℝ⁶` of `b_s(y) = ζ(χ_{t,s} y) + ∫_s^t ∫ k_r(X_{r,s} y, z') b_r(z') dz' dr`.
Informal proof ("the iterated kernels along the flow have the same property after summation, by
the exponential series", L2261-2263): with `k = k⁺ - k⁻`, define on `[0,t]ⁿ × (ℝ⁶)ⁿ` the signed
density `ρ_n(r, z) = 1_{0 < r_1 < … < r_n < t} ∏_i k_{r_i}(X_{r_i, r_{i-1}} z_{i-1}, z_i)`
(`r_0 = 0`, `z_0 = z`) and `μ±_n` the image under `(r, z) ↦ χ_{t, r_n} z_n` of `ρ_n^± dr dz`;
`μ±_0 = δ_{χ_{t,0} z}`, `0`. Then `μ⁺_n(ℝ⁶) + μ⁻_n(ℝ⁶) ≤ ∫ |ρ_n| ≤ (C₀ t)ⁿ/n!` (Tonelli, the
simplex), `μ± = ∑_n μ±_n` (`Measure.sum`) has mass `≤ e^{C₀ t}`, and by Fubini the functional
`ζ ↦ ∫ ζ dμ⁺_{s,y} - ∫ ζ dμ⁻_{s,y}` (same construction started at `(s, y)`) solves the mild
equation; it agrees with `b` by uniqueness of bounded solutions (Grönwall, as `gronwall_iter`). -/
theorem mild_kernel_measure {T C0 : ℝ} (hT : 0 < T) (hC0 : 0 ≤ C0)
    {χ : ℝ → ℝ → Phase → Phase} (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2))
    {k : ℝ → Pos → Phase → ℝ} (hkm : Measurable (fun p : ℝ × Pos × Phase => k p.1 p.2.1 p.2.2))
    (hki : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, Integrable (k r x))
    (hkb : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, ∫ z', |k r x z'| ≤ C0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (z : Phase) :
    ∃ μp μn : Measure Phase, IsFiniteMeasure μp ∧ IsFiniteMeasure μn ∧
      μp Set.univ + μn Set.univ ≤ ENNReal.ofReal (Real.exp (C0 * T)) ∧
      ∀ (ζ : Phase → ℝ) (b : ℝ → Phase → ℝ) (B : ℝ), Continuous ζ → (∀ y, |ζ y| ≤ B) →
        ContinuousOn (fun p : ℝ × Phase => b p.1 p.2) (Set.Icc (0 : ℝ) T ×ˢ Set.univ) →
        (∀ s ∈ Set.Icc (0 : ℝ) T, ∀ y, |b s y| ≤ B) →
        (∀ s ∈ Set.Icc (0 : ℝ) T, ∀ y,
          b s y = ζ (χ t s y) + ∫ r in s..t, ∫ z', k r (χ r s y).1 z' * b r z') →
        b 0 z = ∫ w, ζ w ∂μp - ∫ w, ζ w ∂μn := by
  sorry

end CoulombCutoff
