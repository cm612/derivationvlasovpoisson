module

public import CoulombCutoff.Long.S2Law.VPLongChain

/-!
# Bounds for rev3 data, IV: uniform field bound via uniqueness (B.2.9)

Part of the proof of `vp_bounds_long` (rev3 R3.2.1, L514-540; node B.2.9). The constants of
`vp_bounds_long` must not depend on the solution `f`. The paper speaks of "the" global classical
solution (Graß, Thm 4.2.1; L516-519), i.e. uses uniqueness. Each classical solution has a bounded
field on bounded time intervals (`IsClassicalVPSolution.field_bounded`); uniqueness of classical
solutions with a datum of `eq:data` (`vpLong_solution_unique`) then makes this bound uniform
(`vpLong_field_uniform`).

Uniqueness: along the characteristics `φ` of `f`, `s ↦ g_s(φ_{s,t} z)` has derivative
`∇_v g_s · (E_f - E_g)` (equation of `g`) while `f` is constant (Duhamel, `vpLong_duhamel`);
`|∇g_s| ≤ C W(ψ_{0,s})` (regularity bootstrap for `g`) and `W(ψ_{0,s}) ≲ W(φ_{0,s})` (both flows
stay at bounded distance from the free flow, Harnack) give `|g_t - f_t| ≤ C U |t - t₀| W(φ_{0,t})`
when `|E_f - E_g| ≤ U` near `t₀`; then `‖ρ_f - ρ_g‖_∞ + ‖ρ_f - ρ_g‖_1 ≤ C U |t - t₀|` and
`|E_f - E_g| ≤ C U |t - t₀|` (`vpLong_field_sub_le`). On windows of length `h = 1/(2C+1)` this
halves `U`, so `E_f = E_g` and `f = g` there; finitely many windows cover `[-(T+1), T+1]`
(`vpLong_solution_unique_on`).

Differs from the paper / Stage A: Stage A (`vp_field_apriori_bound`) proves a uniform a priori
bound by Pfaffelmoser's argument, which uses the kinetic energy; for `eq:data` with
`3 < n ≤ 5` the kinetic energy `∫ |v|² f_in` may be infinite (e.g. `f_in = W ∝ ⟨x⟩^{-4}⟨v⟩^{-4}`),
so the uniform bound is obtained from uniqueness instead. Stage A's `vp_solution_unique_on`
(general data, open) is not used.

Main declarations: `vpLong_duhamel`, `vpLong_field_sub_le`, `vpLong_solution_unique_on`,
`vpLong_solution_unique`, `vpLong_field_uniform`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- **Duhamel bound** (part of the uniqueness argument for rev3 L516-519). Let `φ` be the
characteristics of `f`, and `f_{t₀} = g_{t₀}`. If `|E_f - E_g| ≤ U` and `‖∇g_s(φ_{s,t} z)‖ ≤ M`
for `s` between `t₀` and `t`, then `|g_t(z) - f_t(z)| ≤ M U |t - t₀|`.

Proof: `s ↦ g_s(φ_{s,t} z)` has derivative `∇g_s(φ_{s,t} z) · (0, E_f - E_g)` by the chain rule
and the equation of `g`; it equals `g_t(z)` at `s = t` and `f_{t₀}(φ_{t₀,t} z) = f_t(z)` at
`s = t₀`; mean value inequality. -/
theorem vpLong_duhamel {ω : ℝ} {f g : ℝ → Phase → ℝ}
    (hg : IsClassicalVPSolution ω g) (hω : ω = 1 ∨ ω = -1) (hf : IsClassicalVPSolution ω f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ)
    {t₀ t U M : ℝ} (z : Phase) (h0 : f t₀ = g t₀)
    (hU : ∀ s ∈ uIcc t₀ t, ∀ x, ‖selfField ω f s x - selfField ω g s x‖ ≤ U)
    (hM : ∀ s ∈ uIcc t₀ t, ‖fderiv ℝ (g s) (φ s t z)‖ ≤ M) :
    |g t z - f t z| ≤ M * U * |t - t₀| := by
  set G : ℝ × Phase → ℝ := fun p => g p.1 p.2 with hGdef
  have hGd : Differentiable ℝ G := hg.contDiff.differentiable one_ne_zero
  have hderiv : ∀ s, HasDerivAt (fun r => g r (φ r t z))
      (fderiv ℝ (g s) (φ s t z)
        (0, selfField ω f s (φ s t z).1 - selfField ω g s (φ s t z).1)) s := by
    intro s
    have hcurve : HasDerivAt (fun r => (r, φ r t z))
        (1, ((φ s t z).2, selfField ω f s (φ s t z).1)) s :=
      (hasDerivAt_id s).prodMk (hφ.deriv t z s)
    have hF := (hGd (s, φ s t z)).hasFDerivAt.comp_hasDerivAt s hcurve
    refine hF.congr_deriv ?_
    have e := hg.equation s (φ s t z).1 (φ s t z).2
    have hslice : fderiv ℝ (g s) (φ s t z) =
        (fderiv ℝ G (s, φ s t z)).comp (ContinuousLinearMap.inr ℝ ℝ Phase) :=
      ((hGd _).hasFDerivAt.comp (φ s t z) (hasFDerivAt_prodMk_right s (φ s t z))).fderiv
    rw [hslice, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have hsplit : ((1 : ℝ), ((φ s t z).2, selfField ω f s (φ s t z).1)) =
        ((1 : ℝ), ((φ s t z).2, selfField ω g s (φ s t z).1)) +
          ((0 : ℝ), ((0 : Pos), selfField ω f s (φ s t z).1 - selfField ω g s (φ s t z).1)) := by
      ext <;> simp
    rw [hsplit, map_add]
    simp only [Prod.mk.eta] at e
    rw [e, zero_add]
  have hb := (convex_uIcc t₀ t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => g r (φ r t z)) (C := M * U)
    (fun s _ => (hderiv s).hasDerivWithinAt)
    (fun s hs => by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
      exact mul_le_mul (hM s hs) (hU s hs _) (norm_nonneg _)
        ((norm_nonneg _).trans (hM s hs)))
    left_mem_uIcc right_mem_uIcc
  simp only [hφ.self] at hb
  rw [← h0, vpSolution_comp_characteristic hω hf hφ t₀ t z] at hb
  simpa [Real.norm_eq_abs] using hb

/-- **Field difference from a weighted bound** (part of the uniqueness argument for rev3
L516-519). If `|g_t - f_t| ≤ A w` for a weight `w` of unit mass with velocity integrals
`∫ w(x, v) dv ≤ K`, and the densities are bounded, then
`|E_f(t, x) - E_g(t, x)| ≤ |ω| (4π A K + A)`.

Proof: `|ρ_f - ρ_g| ≤ A K` pointwise and `∫ |ρ_f - ρ_g| ≤ A` (Fubini); `E_f - E_g = K ∗ (ρ_f - ρ_g)`
(linearity of the integral) and the kernel bound split at distance one,
`norm_kernelConv_le_one`. -/
theorem vpLong_field_sub_le (ω : ℝ) {f g : ℝ → Phase → ℝ} {t A K R : ℝ} {w : Phase → ℝ}
    (hf : Integrable (f t)) (hg : Integrable (g t))
    (hfx : ∀ x, Integrable fun v => f t (x, v)) (hgx : ∀ x, Integrable fun v => g t (x, v))
    (hfR : ∀ x, |spatialDensity f t x| ≤ R) (hgR : ∀ x, |spatialDensity g t x| ≤ R)
    (hw : Integrable w) (hw1 : ∫ z, w z = 1) (hwx : ∀ x, Integrable fun v => w (x, v))
    (hwK : ∀ x, ∫ v, w (x, v) ≤ K) (hA : 0 ≤ A)
    (hfg : ∀ z, |g t z - f t z| ≤ A * w z) (x : Pos) :
    ‖selfField ω f t x - selfField ω g t x‖ ≤ |ω| * (4 * Real.pi * (A * K) + A) := by
  set ρ : Pos → ℝ := fun y => spatialDensity f t y - spatialDensity g t y with hρ
  have hfi : Integrable (spatialDensity f t) := hf.integral_prod_left
  have hgi : Integrable (spatialDensity g t) := hg.integral_prod_left
  have hρi : Integrable ρ := hfi.sub hgi
  have hpt : ∀ y, |ρ y| ≤ ∫ v, A * w (y, v) := fun y => by
    have e : ρ y = ∫ v, (f t (y, v) - g t (y, v)) := by
      simp only [hρ, spatialDensity]; rw [integral_sub (hfx y) (hgx y)]
    rw [e, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hwx y).const_mul A) (Filter.Eventually.of_forall
      fun v => ?_)
    rw [Real.norm_eq_abs, abs_sub_comm]; exact hfg (y, v)
  have hbd : ∀ y, |ρ y| ≤ A * K := fun y => by
    refine (hpt y).trans ?_
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hwK y) hA
  have hL1 : ∫ y, |ρ y| ≤ A := by
    have hm : ∫ y, |ρ y| ≤ ∫ y, ∫ v, A * w (y, v) :=
      integral_mono hρi.abs (hw.const_mul A).integral_prod_left hpt
    refine hm.trans (le_of_eq ?_)
    rw [← integral_prod (fun z : Phase => A * w z) (hw.const_mul A), integral_const_mul]
    exact (congrArg (A * ·) hw1).trans (mul_one A)
  have hE : selfField ω f t x - selfField ω g t x = kernelConv ω ρ x := by
    simp only [selfField, kernelConv, hρ, sub_smul]
    rw [integral_sub (integrable_kernelConv_integrand ω hfi hfR x)
      (integrable_kernelConv_integrand ω hgi hgR x)]
  rw [hE]
  refine (norm_kernelConv_le_one ω hρi hbd x).trans ?_
  gcongr

/-- **Uniqueness on `[-(T+1), T+1]`** (rev3 L516-519, "the global classical solution").
Two classical solutions with the same datum of `eq:data` coincide on `[-(T+1), T+1]`.

Proof: with `C_E` bounding both fields there, the zeroth-order bounds (`vpLong_zeroth_order`) and
the bootstrap for `g` (`vpLong_regularity_chain_symm`: `‖∇g_s‖ ≤ C W(ψ_{0,s})`), and
`W(ψ_{0,s} w) ≤ e W(φ_{0,s} w)` (both flows within `C_E (2T+2) |s|` of the free flow, Harnack),
`vpLong_duhamel` and `vpLong_field_sub_le` give: if `f_{t₀} = g_{t₀}` and `|E_f - E_g| ≤ U` on
`|s - t₀| ≤ h`, then `|E_f - E_g| ≤ U B |s - t₀| ≤ U/2` there, `h = 1/(2B+1)`. Iterating from
`U = 2 C_E`, `E_f = E_g` there, hence `f = g` there by `vpLong_duhamel` with `U = 0`. Induction
over windows of length `h` starting at `0`. -/
theorem vpLong_solution_unique_on {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hD : IsLongDatum W n fin) {T : ℝ} (hT : 0 < T) {f g : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hg : IsClassicalVPSolution ω g) (hf0 : f 0 = fin)
    (hg0 : g 0 = fin) : ∀ t ∈ Icc (-(T + 1)) (T + 1), f t = g t := by
  set I := Icc (-(T + 1)) (T + 1) with hI
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω hf
  obtain ⟨ψ, hψ⟩ := exists_vlasovCharacteristic hω hg
  obtain ⟨C1, hC1⟩ := hf.field_bounded (T + 1)
  obtain ⟨C2, hC2⟩ := hg.field_bounded (T + 1)
  set CE := max (max C1 C2) 0 with hCE
  have hCE0 : 0 ≤ CE := le_max_right _ _
  have hEf : ∀ t ∈ I, ∀ x, ‖selfField ω f t x‖ ≤ CE := fun t ht x =>
    (hC1 t ht x).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hEg : ∀ t ∈ I, ∀ x, ‖selfField ω g t x‖ ≤ CE := fun t ht x =>
    (hC2 t ht x).trans ((le_max_right _ _).trans (le_max_left _ _))
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  obtain ⟨Cf, K₀, Cρ, -, hK₀, hCρ, hZ⟩ := vpLong_zeroth_order hω hT hD CE
  have hZf := hZ f φ hf hf0 hφ hEf
  have hZg := hZ g ψ hg hg0 hψ hEg
  obtain ⟨C, α, -, hch⟩ := vpLong_regularity_chain_symm hω hT hD CE
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hgrad, -⟩ := hch g ψ hg hg0 hψ hEg
  obtain ⟨Cw, hCw⟩ := hD.W_grad
  set D := CE * (2 * T + 2) * (T + 1) with hDdef
  set e := Real.exp (|Cw| * (2 * D)) with he
  -- the weights of the two flows are comparable
  have hcmp : ∀ s ∈ I, ∀ w, W (ψ 0 s w) ≤ e * W (φ 0 s w) := by
    intro s hs w
    have h1 := vpLong_char_free_dist_le hψ hEg hCE0 (by linarith) h0I hs w
    have h2 := vpLong_char_free_dist_le hφ hEf hCE0 (by linarith) h0I hs w
    have hs' : |s| ≤ T + 1 := abs_le.mpr hs
    have hd : ‖ψ 0 s w - φ 0 s w‖ ≤ 2 * D := by
      have : ‖ψ 0 s w - φ 0 s w‖ ≤ CE * (T + 1 - -(T + 1)) * |s| + CE * (T + 1 - -(T + 1)) * |s| := by
        calc ‖ψ 0 s w - φ 0 s w‖
            = ‖(ψ 0 s w - (w.1 - s • w.2, w.2)) - (φ 0 s w - (w.1 - s • w.2, w.2))‖ := by
              congr 1; abel
          _ ≤ _ := norm_sub_le_of_le h1 h2
      refine this.trans ?_
      have hk : 0 ≤ CE * (2 * T + 2) := by positivity
      have : CE * (T + 1 - -(T + 1)) * |s| ≤ D := by
        rw [hDdef, show T + 1 - -(T + 1) = 2 * T + 2 by ring]
        exact mul_le_mul_of_nonneg_left hs' hk
      linarith
    refine (vpLong_harnack hD.W_contDiff hD.W_pos hCw (φ 0 s w) (ψ 0 s w)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd (abs_nonneg _))) (hD.W_pos _).le
  set Λ := max C 0 * e with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hIvi := vpLong_integrable_angleBr_rpow_neg hD.n_gt
  set K := K₀ * ∫ v : Pos, angleBr v ^ (-n) with hK
  have hK0 : 0 ≤ K := mul_nonneg hK₀
    (integral_nonneg fun v => Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  set B' := |ω| * (4 * Real.pi * K + 1) with hB'
  set B := Λ * B' with hB
  have hB0 : 0 ≤ B := by positivity
  set h := 1 / (2 * B + 1) with hh
  have hh0 : 0 < h := by positivity
  have hhB : h * B ≤ 1 / 2 := by
    rw [hh, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
  have hφc := hφ.continuous hω hf
  have hWc : Continuous W := hD.W_contDiff.continuous
  -- one step of the contraction: a bound `U` on `E_f - E_g` near `t₀` gives the bound
  -- `Λ U |t - t₀| W(φ_{0,t})` on `g_t - f_t`
  have hduh : ∀ t₀ ∈ I, f t₀ = g t₀ → ∀ U, (∀ s ∈ I, |s - t₀| ≤ h →
      ∀ x, ‖selfField ω f s x - selfField ω g s x‖ ≤ U) →
      ∀ t ∈ I, |t - t₀| ≤ h → ∀ z, |g t z - f t z| ≤ Λ * W (φ 0 t z) * U * |t - t₀| := by
    intro t₀ ht₀ he₀ U hU t ht hth z
    have hseg : ∀ s ∈ uIcc t₀ t, s ∈ I ∧ |s - t₀| ≤ h := by
      intro s hs
      rcases le_total t₀ t with hle | hle
      · rw [uIcc_of_le hle] at hs
        exact ⟨⟨by linarith [ht₀.1, hs.1], by linarith [ht.2, hs.2]⟩,
          by rw [abs_le] at hth ⊢; constructor <;> linarith [hs.1, hs.2]⟩
      · rw [uIcc_of_ge hle] at hs
        exact ⟨⟨by linarith [ht.1, hs.1], by linarith [ht₀.2, hs.2]⟩,
          by rw [abs_le] at hth ⊢; constructor <;> linarith [hs.1, hs.2]⟩
    refine vpLong_duhamel hg hω hf hφ z he₀ (fun s hs x => hU s (hseg s hs).1 (hseg s hs).2 x)
      (fun s hs => ?_)
    have hsI := (hseg s hs).1
    refine (hgrad s hsI (φ s t z)).trans ?_
    have hc := hcmp s hsI (φ s t z)
    rw [hφ.comp hω hf 0 s t z] at hc
    calc C * W (ψ 0 s (φ s t z)) ≤ max C 0 * W (ψ 0 s (φ s t z)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (hD.W_pos _).le
      _ ≤ max C 0 * (e * W (φ 0 t z)) := mul_le_mul_of_nonneg_left hc (le_max_right _ _)
      _ = Λ * W (φ 0 t z) := by rw [hΛ]; ring
  -- the field difference at `t` is controlled by a weighted bound on `g_t - f_t`
  have hfield : ∀ t ∈ I, ∀ A, 0 ≤ A → (∀ z, |g t z - f t z| ≤ A * W (φ 0 t z)) →
      ∀ x, ‖selfField ω f t x - selfField ω g t x‖ ≤ A * B' := by
    intro t ht A hA hfg x
    obtain ⟨-, -, hWK, hfx, hρf, -, -, hWi, hW1⟩ := hZf t ht
    obtain ⟨-, -, -, hgx, hρg, -, -, -, -⟩ := hZg t ht
    have hwx : ∀ y, Integrable fun v => W (φ 0 t (y, v)) := fun y =>
      (hIvi.const_mul K₀).mono'
        (hWc.comp (hφc.comp (by fun_prop : Continuous fun v : Pos => ((0 : ℝ), t, (y, v))))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => by
          rw [Real.norm_eq_abs, abs_of_pos (hD.W_pos _)]; exact hWK y v)
    have hb := vpLong_field_sub_le ω (hf.integrable t) (hg.integrable t) hfx hgx (R := Cρ)
      (fun y => abs_le.mpr ⟨by linarith [(hρf y).1], (hρf y).2⟩)
      (fun y => abs_le.mpr ⟨by linarith [(hρg y).1], (hρg y).2⟩) hWi hW1 hwx
      (fun y => (integral_mono (hwx y) (hIvi.const_mul K₀) (fun v => hWK y v)).trans
        (le_of_eq (integral_const_mul _ _))) hA hfg x
    exact hb.trans (le_of_eq (by rw [hB']; ring))
  -- on a window of length `h` after a time where `f = g`, the contraction forces `f = g`
  have hwin : ∀ t₀ ∈ I, f t₀ = g t₀ → ∀ t ∈ I, |t - t₀| ≤ h → f t = g t := by
    intro t₀ ht₀ he₀
    have hhalf : ∀ U, 0 ≤ U → (∀ s ∈ I, |s - t₀| ≤ h →
        ∀ x, ‖selfField ω f s x - selfField ω g s x‖ ≤ U) →
        ∀ s ∈ I, |s - t₀| ≤ h → ∀ x, ‖selfField ω f s x - selfField ω g s x‖ ≤ U / 2 := by
      intro U hU0 hU s hs hsh x
      have hA : 0 ≤ Λ * U * |s - t₀| := by positivity
      refine (hfield s hs _ hA (fun z => (hduh t₀ ht₀ he₀ U hU s hs hsh z).trans
        (le_of_eq (by ring))) x).trans ?_
      calc Λ * U * |s - t₀| * B' = U * (|s - t₀| * B) := by rw [hB]; ring
        _ ≤ U * (h * B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsh hB0) hU0
        _ ≤ U * (1 / 2) := mul_le_mul_of_nonneg_left hhB hU0
        _ = U / 2 := by ring
    have hk : ∀ k : ℕ, ∀ s ∈ I, |s - t₀| ≤ h →
        ∀ x, ‖selfField ω f s x - selfField ω g s x‖ ≤ 2 * CE * (1 / 2) ^ k := by
      intro k
      induction k with
      | zero =>
        intro s hs _ x
        rw [pow_zero, mul_one]
        exact (norm_sub_le _ _).trans (by linarith [hEf s hs x, hEg s hs x])
      | succ k ih =>
        intro s hs hsh x
        have := hhalf _ (by positivity) ih s hs hsh x
        rw [pow_succ]
        linarith
    have hz : ∀ s ∈ I, |s - t₀| ≤ h → ∀ x, ‖selfField ω f s x - selfField ω g s x‖ ≤ 0 := by
      intro s hs hsh x
      have ht : Filter.Tendsto (fun k : ℕ => 2 * CE * (1 / 2 : ℝ) ^ k) Filter.atTop
          (nhds (2 * CE * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
      rw [mul_zero] at ht
      exact ge_of_tendsto' ht (fun k => hk k s hs hsh x)
    intro t ht hth
    funext z
    have h2 : |g t z - f t z| ≤ 0 := by
      simpa using hduh t₀ ht₀ he₀ 0 hz t ht hth z
    linarith [abs_nonpos_iff.mp h2]
  -- finitely many windows cover `I`
  have hstep : ∀ m : ℕ, ∀ t ∈ I, |t| ≤ m * h → f t = g t := by
    intro m
    induction m with
    | zero =>
      intro t ht hth
      have : t = 0 := abs_nonpos_iff.mp (by simpa using hth)
      rw [this, hf0, hg0]
    | succ m ih =>
      intro t ht hth
      have hm0 : 0 ≤ (m : ℝ) * h := by positivity
      have hth' := abs_le.mp hth
      push_cast at hth'
      obtain ⟨t₀, ht₀m, ht₀t, ht₀I⟩ : ∃ t₀, |t₀| ≤ m * h ∧ |t - t₀| ≤ h ∧ t₀ ∈ I := by
        rcases le_or_gt t (-(m * h)) with h1 | h1
        · refine ⟨-(m * h), ?_, ?_, ?_⟩
          · rw [abs_neg, abs_of_nonneg hm0]
          · rw [abs_le]; constructor <;> nlinarith
          · constructor <;> linarith [ht.1, ht.2]
        rcases le_or_gt t (m * h) with h2 | h2
        · exact ⟨t, abs_le.mpr ⟨h1.le, h2⟩, by simp [hh0.le], ht⟩
        · refine ⟨m * h, by rw [abs_of_nonneg hm0], ?_, ?_⟩
          · rw [abs_le]; constructor <;> nlinarith
          · constructor <;> linarith [ht.1, ht.2]
      exact hwin t₀ ht₀I (ih t₀ ht₀I ht₀m) t ht ht₀t
  intro t ht
  obtain ⟨m, hm⟩ := exists_nat_ge (|t| / h)
  exact hstep m t ht (by rwa [div_le_iff₀ hh0] at hm)

/-- **Uniqueness of classical solutions for rev3 data** (rev3 L516-519, "the global classical
solution"). Two classical solutions with the same datum of `eq:data` coincide at all times.
Proof: `vpLong_solution_unique_on` with `T = |t| + 1`. -/
theorem vpLong_solution_unique {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hD : IsLongDatum W n fin) {f g : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hg : IsClassicalVPSolution ω g) (hf0 : f 0 = fin)
    (hg0 : g 0 = fin) : ∀ t, f t = g t := fun t =>
  vpLong_solution_unique_on hω hD (T := |t| + 1) (by positivity) hf hg hf0 hg0 t
    ⟨by linarith [neg_abs_le t, abs_nonneg t], by linarith [le_abs_self t]⟩

/-- **A priori field bound** (rev3 L516-520; uniform over solutions): for a datum of `eq:data`
and `T`, there is `C_E` with `|E_t| ≤ C_E` on `[-(T+1), T+1]` for every classical solution with
`f 0 = f_in`. From `field_bounded` for one solution and `vpLong_solution_unique`. -/
theorem vpLong_field_uniform {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (T : ℝ) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hD : IsLongDatum W n fin) :
    ∃ CE : ℝ, ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ t ∈ Icc (-(T + 1)) (T + 1), ∀ x, ‖selfField ω f t x‖ ≤ CE := by
  by_cases h : ∃ f₀ : ℝ → Phase → ℝ, IsClassicalVPSolution ω f₀ ∧ f₀ 0 = fin
  · obtain ⟨f₀, hf₀, hf₀0⟩ := h
    obtain ⟨C, hC⟩ := hf₀.field_bounded (|T| + 1)
    refine ⟨C, fun f hf hf0 t ht x => ?_⟩
    have he : f t = f₀ t := vpLong_solution_unique hω hD hf hf₀ hf0 hf₀0 t
    rw [selfField_congr_time he]
    exact hC t ⟨by linarith [ht.1, le_abs_self T], by linarith [ht.2, le_abs_self T]⟩ x
  · push Not at h
    exact ⟨0, fun f hf hf0 => absurd hf0 (h f hf)⟩

end CoulombCutoff
