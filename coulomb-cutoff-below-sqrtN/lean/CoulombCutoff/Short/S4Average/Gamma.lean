module

public import CoulombCutoff.Short.S4Average.Defs
public import CoulombCutoff.Short.S4Average.Caps
public import CoulombCutoff.Short.S4Average.Rows

/-!
# The kernel `Γ`

Realises the definition and bounds at rev4 L603-610 (node A.S4.11; R4.4.11): with `g := g^τ`,
`Γ(y,y') := N ∫ |g(y,z)| |g(y',z)| dμ(z)`; by `eq:caps` and `eq:rows`,
`‖Γ‖_∞ ≲ τ³ M` and `N ‖Γ‖_{row,1} ≲ τ⁴`.
Lean form: `AvgCtx.Gamma`; the bounds are `≤ C (log N)^κ τ³ M` and `≤ C (log N)^κ τ⁴`
(row in the first variable; `Γ` is symmetric by definition).
Differs from the paper: none.

Main declarations: `AvgCtx.Gamma`, `Gamma_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `Γ(y,y') = N ∫ |g^τ(y,z)| |g^τ(y',z)| dμ_t(z)` (A.S4.11). -/
noncomputable def AvgCtx.Gamma (c : AvgCtx) (N : ℕ) (t : ℝ) (y y' : Phase) : ℝ :=
  N * ∫ z, ‖c.gP N (tauScale N) t y z‖ * ‖c.gP N (tauScale N) t y' z‖ ∂(vlasovMeasure c.f t)

/-- `1 ≤ log N` for `N ≥ 3`. -/
theorem Gamma_one_le_log {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- **Sup bound of `g^τ`** (the `‖Γ‖_∞` half of `eq:caps`): `‖g^τ_{zz'}‖ ≤ C (log N)^κ τ M`.
Hint (Lipschitz route, never `gradient` of a sum): `P^τ = ∑_{k ≤ K} P^τ_k`
(`shellKernel_sum`, linearity of `Q ↦ U^Q` (`UQ_add` by induction on `k`), `primPQ`); for each
`k` and `v` near `z.2`, `‖P_k(v) - P_k(z.2)‖ ≤ (L^unc_k + L^cen_k) ‖v - z.2‖` where `L^unc_k` is the
`caps_g_lip` + `caps_g_arith` Lipschitz constant (`≤ C₄ τ/(N r_k²)`, as in the proof of `caps_g`) and
`L^cen_k = C₄ τ r_k/N` is the Lipschitz form of `caps_centre_grad` (its proof gives the `∀ᶠ`
Lipschitz bound before applying `norm_gradient_le_of_lip`); intersect the finitely many
`∀ᶠ` (`Filter.eventually_all_finset`), sum, and conclude by `norm_gradient_le_of_lip`.
`∑_k r_k^{-2} ≤ (4/3) ε⁻²`, `r_k ≤ 4τ`, `K + 1 ≲ log N`, `τ ε² ≤ 1`, `ε⁻² = N M`. -/
theorem gP_sup_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ Cs κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' : Phase,
      ‖c.gP N (tauScale N) t z z'‖ ≤ Cs * Real.log N ^ κ * tauScale N * Mscale N := by
  sorry

/-- **Row and column `L¹` bounds of `|g^τ|` with integrability** (the `g` part of `rows_bound`
for `l = τ`).  Hint: `rows_bound` bounds `∫ (|P| + l|B| + ‖g‖)`; the integrand is measurable
(`gP_measurable` and the same for `primP`, `primB`) and `|P|, |B|` are bounded (`UQ_abs_le`:
`|U^{K^τ}| ≤ 8 |Ψ| ε⁻²`), so it is integrable for the probability measure and
`∫ ‖g‖ ≤ ∫ (|P| + l|B| + ‖g‖)`; `‖g‖` is bounded by `gP_crude_bound`. -/
theorem gP_row_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ Cr κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∀ z, Integrable (fun z' => ‖c.gP N (tauScale N) t z z'‖) (vlasovMeasure c.f t) ∧
        (N : ℝ) * ∫ z', ‖c.gP N (tauScale N) t z z'‖ ∂(vlasovMeasure c.f t) ≤
          Cr * Real.log N ^ κ * tauScale N ^ 2) ∧
      (∀ z', Integrable (fun z => ‖c.gP N (tauScale N) t z z'‖) (vlasovMeasure c.f t) ∧
        (N : ℝ) * ∫ z, ‖c.gP N (tauScale N) t z z'‖ ∂(vlasovMeasure c.f t) ≤
          Cr * Real.log N ^ κ * tauScale N ^ 2) := by
  sorry

/-- Joint measurability of `(z, z') ↦ g^τ_{zz'}`.  Hint: `P^τ(z, z')` is continuous in
`(x, v, z')` (continuity of `φ`, of the integrand `U^{K^τ}`, dominated convergence), so
`measurable_fderiv_with_param`-type results for `v ↦ P^τ((x,v), z')` give measurability of the
gradient (`gradient = (toDual).symm ∘ fderiv`). -/
theorem gP_measurable :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ N : ℕ, ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      Measurable (fun p : Phase × Phase => c.gP N (tauScale N) t p.1 p.2) := by
  sorry

/-- **Bounds on `Γ`** (A.S4.11; R4.4.11): `0 ≤ Γ ≤ C (log N)^κ τ³ M` and
`N ∫ Γ(y, y') dμ(y') ≤ C (log N)^κ τ⁴`.  Route as the paper: first bound
`Γ ≤ N sup|g| ∫|g|`, second by Tonelli and the column bound. -/
theorem Gamma_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₁₁ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∀ y y', 0 ≤ c.Gamma N t y y' ∧
        c.Gamma N t y y' ≤ C₁₁ * Real.log N ^ κ * tauScale N ^ 3 * Mscale N) ∧
      (∀ y, (N : ℝ) * ∫ y', c.Gamma N t y y' ∂(vlasovMeasure c.f t) ≤
        C₁₁ * Real.log N ^ κ * tauScale N ^ 4) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Cs, κs, Ns, hs⟩ := gP_sup_bound χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Cr, κr, Nr, hr⟩ := gP_row_bound χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨|Cs * Cr| + |Cr * Cr|, max (κs + κr) (max (2 * κr) 0), max (max Ns Nr) 3, ?_⟩
  intro N hN c hc t ht
  have hNs : Ns ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNr : Nr ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob := vlasovMeasure_isProbability (hc.2.2.bounds t hmem)
  have hlog := Gamma_one_le_log hN3
  have hlog0 : 0 < Real.log N := by linarith
  have hmeas := gP_measurable χ hχ ω hω T hT c' hc' C Ψ N c hc t ht
  obtain ⟨hrow, hcol⟩ := hr N hNr c hc t ht
  have hsup := hs N hNs c hc t ht
  set μ := vlasovMeasure c.f t with hμ
  set τ := tauScale N with hτ
  set a : Phase → Phase → ℝ := fun y z => ‖c.gP N τ t y z‖ with ha
  set S : ℝ := Cs * Real.log N ^ κs * τ * Mscale N with hS
  set Br : ℝ := Cr * Real.log N ^ κr * τ ^ 2 with hBr
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hsup (0 : Phase) (0 : Phase))
  have hBr0 : 0 ≤ Br := by
    have := (hrow (0 : Phase)).2
    have h0 : 0 ≤ (N : ℝ) * ∫ z', ‖c.gP N τ t (0 : Phase) z'‖ ∂μ :=
      mul_nonneg hNpos.le (integral_nonneg fun _ => norm_nonneg _)
    linarith
  have haS : ∀ y z, a y z ≤ S := fun y z => hsup y z
  -- the constant
  have hκ1 : Real.log N ^ (κs + κr) ≤ Real.log N ^ (max (κs + κr) (max (2 * κr) 0)) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
  have hκ2 : Real.log N ^ (2 * κr) ≤ Real.log N ^ (max (κs + κr) (max (2 * κr) 0)) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_trans (le_max_left (2 * κr) 0) (le_max_right _ _))
  have hlpos : ∀ e : ℝ, 0 ≤ Real.log N ^ e := fun e => Real.rpow_nonneg hlog0.le _
  have hτ0 : 0 ≤ τ := (tauScale_pos hN1).le
  have hM0 : 0 ≤ Mscale N := by
    unfold Mscale; exact inv_nonneg.2 (mul_nonneg hNpos.le (sq_nonneg _))
  have hCγ : ∀ y y', c.Gamma N t y y' = N * ∫ z, a y z * a y' z ∂μ := fun y y' => rfl
  refine ⟨fun y y' => ⟨?_, ?_⟩, fun y => ?_⟩
  · rw [hCγ]
    exact mul_nonneg hNpos.le (integral_nonneg fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · rw [hCγ]
    have hi : ∫ z, a y z * a y' z ∂μ ≤ S * ∫ z, a y z ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((hrow y).1.const_mul S)
        (Filter.Eventually.of_forall fun z => ?_)
      beta_reduce
      rw [mul_comm S]
      exact mul_le_mul_of_nonneg_left (haS y' z) (norm_nonneg _)
    have h2 : (N : ℝ) * ∫ z, a y z * a y' z ∂μ ≤ S * Br := by
      calc (N : ℝ) * ∫ z, a y z * a y' z ∂μ ≤ N * (S * ∫ z, a y z ∂μ) :=
            mul_le_mul_of_nonneg_left hi hNpos.le
        _ = S * (N * ∫ z, a y z ∂μ) := by ring
        _ ≤ S * Br := mul_le_mul_of_nonneg_left (hrow y).2 hS0
    refine h2.trans ?_
    have e1 : S * Br = (Cs * Cr) * Real.log N ^ (κs + κr) * τ ^ 3 * Mscale N := by
      rw [hS, hBr, Real.rpow_add hlog0]; ring
    rw [e1]
    have : (Cs * Cr) * Real.log N ^ (κs + κr) ≤
        (|Cs * Cr| + |Cr * Cr|) * Real.log N ^ (max (κs + κr) (max (2 * κr) 0)) := by
      calc (Cs * Cr) * Real.log N ^ (κs + κr) ≤ |Cs * Cr| * Real.log N ^ (κs + κr) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hlpos _)
        _ ≤ |Cs * Cr| * Real.log N ^ (max (κs + κr) (max (2 * κr) 0)) :=
            mul_le_mul_of_nonneg_left hκ1 (abs_nonneg _)
        _ ≤ _ := by
            have := mul_nonneg (abs_nonneg (Cr * Cr)) (hlpos (max (κs + κr) (max (2 * κr) 0)))
            nlinarith
    have h3 : 0 ≤ τ ^ 3 * Mscale N := mul_nonneg (pow_nonneg hτ0 3) hM0
    calc (Cs * Cr) * Real.log N ^ (κs + κr) * τ ^ 3 * Mscale N
        = ((Cs * Cr) * Real.log N ^ (κs + κr)) * (τ ^ 3 * Mscale N) := by ring
      _ ≤ ((|Cs * Cr| + |Cr * Cr|) * Real.log N ^ (max (κs + κr) (max (2 * κr) 0))) *
          (τ ^ 3 * Mscale N) := mul_le_mul_of_nonneg_right this h3
      _ = _ := by ring
  · -- second bound
    have hfy : Measurable fun p : Phase × Phase => a y p.2 :=
      (hmeas.comp (measurable_const.prodMk measurable_snd)).norm
    have hfp : Measurable fun p : Phase × Phase => a p.1 p.2 := hmeas.norm
    have hint : Integrable (Function.uncurry fun y' z => a y z * a y' z) (μ.prod μ) := by
      refine Integrable.of_bound (hfy.mul hfp).aestronglyMeasurable (S * S)
        (Filter.Eventually.of_forall fun p => ?_)
      show ‖a y p.2 * a p.1 p.2‖ ≤ S * S
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul (haS y p.2) (haS p.1 p.2) (norm_nonneg _) hS0
    have hswap : ∫ y', ∫ z, a y z * a y' z ∂μ ∂μ = ∫ z, ∫ y', a y z * a y' z ∂μ ∂μ :=
      integral_integral_swap hint
    have hin : ∀ z, ∫ y', a y z * a y' z ∂μ = a y z * ∫ y', a y' z ∂μ :=
      fun z => integral_const_mul _ _
    have hcolz : ∀ z, ∫ y', a y' z ∂μ ≤ Br / N := fun z => by
      rw [le_div_iff₀ hNpos, mul_comm]; exact (hcol z).2
    have hz : ∫ z, a y z * ∫ y', a y' z ∂μ ∂μ ≤ ∫ z, a y z * (Br / N) ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
        mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
        ((hrow y).1.mul_const _) (Filter.Eventually.of_forall fun z =>
          mul_le_mul_of_nonneg_left (hcolz z) (norm_nonneg _))
    have hlhs : ∫ y', c.Gamma N t y y' ∂μ = N * ∫ z, a y z * ∫ y', a y' z ∂μ ∂μ := by
      simp only [hCγ]
      rw [integral_const_mul, hswap]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => hin z)
    rw [hlhs]
    have hfin : (N : ℝ) * (N * ∫ z, a y z * ∫ y', a y' z ∂μ ∂μ) ≤ Br * Br := by
      calc (N : ℝ) * (N * ∫ z, a y z * ∫ y', a y' z ∂μ ∂μ)
          ≤ N * (N * ∫ z, a y z * (Br / N) ∂μ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hNpos.le) hNpos.le
        _ = Br * (N * ∫ z, a y z ∂μ) := by
            rw [integral_mul_const]; field_simp
        _ ≤ Br * Br := mul_le_mul_of_nonneg_left (hrow y).2 hBr0
    refine hfin.trans ?_
    have e1 : Br * Br = (Cr * Cr) * Real.log N ^ (2 * κr) * τ ^ 4 := by
      have : Real.log N ^ (2 * κr) = Real.log N ^ κr * Real.log N ^ κr := by
        rw [two_mul, Real.rpow_add hlog0]
      rw [hBr, this]; ring
    rw [e1]
    have h4 : 0 ≤ τ ^ 4 := pow_nonneg hτ0 4
    have : (Cr * Cr) * Real.log N ^ (2 * κr) ≤
        (|Cs * Cr| + |Cr * Cr|) * Real.log N ^ (max (κs + κr) (max (2 * κr) 0)) := by
      calc (Cr * Cr) * Real.log N ^ (2 * κr) ≤ |Cr * Cr| * Real.log N ^ (2 * κr) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hlpos _)
        _ ≤ |Cr * Cr| * Real.log N ^ (max (κs + κr) (max (2 * κr) 0)) :=
            mul_le_mul_of_nonneg_left hκ2 (abs_nonneg _)
        _ ≤ _ := by
            have := mul_nonneg (abs_nonneg (Cs * Cr)) (hlpos (max (κs + κr) (max (2 * κr) 0)))
            nlinarith
    calc (Cr * Cr) * Real.log N ^ (2 * κr) * τ ^ 4
        ≤ ((|Cs * Cr| + |Cr * Cr|) * Real.log N ^ (max (κs + κr) (max (2 * κr) 0))) * τ ^ 4 :=
          mul_le_mul_of_nonneg_right this h4
      _ = _ := by ring

end CoulombCutoff
