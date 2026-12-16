module

public import CoulombCutoff.Short.S4Average.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Dyadic shells and pointwise caps: `eq:caps`

Realises `eq:caps` (rev4 (4.3), L534-546; node A.S4.4; R4.4.4): decompose `K^τ` smoothly into
dyadic shells `ε ≤ r ≤ 2τ` "including the innermost ball".  On each shell the uncentred terms
satisfy `|P^l| + l|B^l| ≲ 1/(N r ⟨u⟩)` and `|g^l| ≲ l/(N r²)`, the last gaining `1/⟨u⟩` for
`l = τ`; the terms subtracted in centring cost `O(l r/N)` each.
Lean form: shell radii `r_k = 2^k ε`, `k ≤ shellCount N` (`r_K ≥ 2τ`); the shell kernel is
`(χ(|x|/r_k) - χ(|x|/r_{k-1})) K^τ(x)` (`k = 0`: `χ(|x|/ε) K^τ`), so that the shells sum to `K^τ`
(`shellKernel_sum`).  Bounds for `l ∈ {m, τ}`, with an absolute constant `C₄` (no logs) uniform in
the shell.  The uncentred primitives are `primPUncQ`, `primBUncQ`; the gradient bound is for the
uncentred `g`; the centring cost is the pointwise bound on `P - P_unc`, `l (B - B_unc)`.
Differs from the paper: the paper's shell partition is unspecified ("smoothly"); this one is
explicit.  The centring cost for the *gradient*, `‖∇_v(P^l - P^l_unc)‖ ≲ l r_k/N` per shell, is the last
clause (REVIEW_FINDINGS F24'; the paper does not state it), and `gP_crude_bound` is the crude
sup bound `‖g^l‖ ≤ N^κ` of the full `g^l`.

Main declarations: `shellScale`, `shellCount`, `AvgCtx.shellKernel`, `shellKernel_sum`,
`caps_bound`, `gP_crude_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Shell radius `r_k = 2^k ε` (A.S4.4). -/
noncomputable def shellScale (N k : ℕ) : ℝ := 2 ^ k * shortCutoff N

/-- Index of the last shell: `⌈log₂(2τ/ε)⌉` (A.S4.4). -/
noncomputable def shellCount (N : ℕ) : ℕ := ⌈Real.logb 2 (2 * tauScale N / shortCutoff N)⌉₊

/-- The `k`-th shell of `K^τ` (A.S4.4). -/
noncomputable def AvgCtx.shellKernel (c : AvgCtx) (N k : ℕ) (x : Pos) : Pos :=
  (if k = 0 then c.χ (‖x‖ / shellScale N 0)
    else c.χ (‖x‖ / shellScale N k) - c.χ (‖x‖ / shellScale N (k - 1))) • c.Ktau N x

/-- The shells sum to `K^τ` (telescoping; `χ = 1` on `[0,1]`, `K^τ` supported in `|x| ≤ 2τ`). -/
theorem shellKernel_sum {c : AvgCtx} (hχ : IsCutoffProfile c.χ) {N : ℕ} (hN : 1 ≤ N) (x : Pos) :
    ∑ k ∈ Finset.range (shellCount N + 1), c.shellKernel N k x = c.Ktau N x := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hε : 0 < shortCutoff N := Real.rpow_pos_of_pos hNpos _
  have hτ : 0 < tauScale N := Real.rpow_pos_of_pos hNpos _
  -- telescoping
  have key : ∀ K : ℕ, ∑ k ∈ Finset.range (K + 1), c.shellKernel N k x =
      c.χ (‖x‖ / shellScale N K) • c.Ktau N x := by
    intro K
    induction K with
    | zero => simp [AvgCtx.shellKernel]
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [AvgCtx.shellKernel, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [← add_smul]; congr 1; ring
  rw [key]
  by_cases hx : ‖x‖ ≤ 2 * tauScale N
  · have h2 : 2 * tauScale N / shortCutoff N ≤ shellScale N (shellCount N) / shortCutoff N := by
      unfold shellScale
      rw [mul_div_cancel_right₀ _ hε.ne']
      have hpos : 0 < 2 * tauScale N / shortCutoff N := by positivity
      have := Nat.le_ceil (Real.logb 2 (2 * tauScale N / shortCutoff N))
      have h3 : (2 : ℝ) ^ (Real.logb 2 (2 * tauScale N / shortCutoff N)) ≤
          (2 : ℝ) ^ ((shellCount N : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) this
      rw [Real.rpow_logb (by norm_num) (by norm_num) hpos] at h3
      simpa [mul_div_assoc] using h3
    have hle : ‖x‖ / shellScale N (shellCount N) ≤ 1 := by
      have : 2 * tauScale N ≤ shellScale N (shellCount N) := by
        rw [div_le_div_iff_of_pos_right hε] at h2; exact h2
      rw [div_le_one (by unfold shellScale; positivity)]; linarith
    rw [hχ.eq_one _ hle, one_smul]
  · push_neg at hx
    have : c.Ktau N x = 0 := by
      unfold AvgCtx.Ktau
      rw [hχ.eq_zero _ ((le_div_iff₀ hτ).2 (by linarith)), zero_smul]
    rw [this, smul_zero]

/-- Clause 1 of `eq:caps`: `|P^l_unc| + l |B^l_unc| ≲ 1/(N r ⟨u⟩)`.  Remaining: case analysis
`|u| ≤ r` (integrand `≲ (r+|u|) r⁻²/N` over time `≤ l`, using `ψ` Lipschitz and
`visit_projection` for `|z_s - z'_s| ≲ r + |u|`) versus `|u| ≥ r` (visit duration `≲ r/|u|`; `ψ`
Lipschitz if `|u| ≤ 1`, bounded if `|u| ≥ 1`); needs `|K^τ| ≲ r⁻²` on the shell. -/
theorem caps_P :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₄ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      |c.primPUncQ (c.shellKernel N k) N l t z z'| +
          l * |c.primBUncQ (c.shellKernel N k) N l t z z'| ≤
        C₄ / (N * shellScale N k * angleBr (z.2 - z'.2)) := by
  sorry

/-- Clause 2 of `eq:caps`: `|g^l_unc| ≲ l/(N r²)`.  Remaining: differentiation under the integral
(chain rule, `∂_v x_s = s(Id + O(s²))` from `Infra/Flow/Variation`), `|∇K^τ| ≲ r⁻³`,
visit duration `≲ l`, `|∂_v ψ(z_s)| ≲ s`. -/
theorem caps_g :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₄ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      ‖gradV (c.primPUncQ (c.shellKernel N k) N l t) z z'‖ ≤
        C₄ * l / (N * shellScale N k ^ 2) := by
  sorry

/-- Clause 3 of `eq:caps`: for `l = τ`, `|g^τ_unc| ≲ τ/(N r² ⟨u⟩)`.  Remaining: as clause 2 with the
visit duration `≲ r/|u|` for `|u| ≥ r` gaining `1/⟨u⟩`. -/
theorem caps_g_tau :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₄ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      (l = tauScale N → ‖gradV (c.primPUncQ (c.shellKernel N k) N l t) z z'‖ ≤
        C₄ * l / (N * shellScale N k ^ 2 * angleBr (z.2 - z'.2))) := by
  sorry

/-- Clause 4 of `eq:caps`: centring cost `|P - P_unc| + l|B - B_unc| ≲ l r/N`.  Remaining: the three
projection terms of `UQ` are bounded using `ρ_t ≤ C` (from `VPBounds`, `f ≤ C e^{-c'|v|}`) and
`∫ |K_shell| ≲ r`, integrated over `s ∈ [0, l]`, with `|ψ| ≤ Ψ`. -/
theorem caps_centre :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₄ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      |c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z'| +
          l * |c.primBQ (c.shellKernel N k) N l t z z' -
            c.primBUncQ (c.shellKernel N k) N l t z z'| ≤
        C₄ * l * shellScale N k / N := by
  sorry

/-- Clause 5 of `eq:caps` (REVIEW_FINDINGS F24'): `‖∇_v(P - P_unc)‖ ≲ l r/N`.  Remaining: `∇_v` of the
centring terms; the term `∫ ∇K_shell(x_s - y) A(y) dy` (`A` Lipschitz by `∇ log f`, `∇ψ` bounds) needs
`∫ ∇K_shell = 0` (compact support) and `∫_{|y|≤2r}|∇K_shell||y| ≲ r`, times `|∂_v x_s| ≲ s`. -/
theorem caps_centre_grad :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₄ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      ‖gradV (fun y y' => c.primPQ (c.shellKernel N k) N l t y y' -
          c.primPUncQ (c.shellKernel N k) N l t y y') z z'‖ ≤
        C₄ * l * shellScale N k / N := by
  sorry

/-- **`eq:caps`** (A.S4.4; R4.4.4). -/
theorem caps_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₄ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      |c.primPUncQ (c.shellKernel N k) N l t z z'| +
          l * |c.primBUncQ (c.shellKernel N k) N l t z z'| ≤
        C₄ / (N * shellScale N k * angleBr (z.2 - z'.2)) ∧
      ‖gradV (c.primPUncQ (c.shellKernel N k) N l t) z z'‖ ≤
        C₄ * l / (N * shellScale N k ^ 2) ∧
      (l = tauScale N → ‖gradV (c.primPUncQ (c.shellKernel N k) N l t) z z'‖ ≤
        C₄ * l / (N * shellScale N k ^ 2 * angleBr (z.2 - z'.2))) ∧
      |c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z'| +
          l * |c.primBQ (c.shellKernel N k) N l t z z' -
            c.primBUncQ (c.shellKernel N k) N l t z z'| ≤
        C₄ * l * shellScale N k / N ∧
      ‖gradV (fun y y' => c.primPQ (c.shellKernel N k) N l t y y' -
          c.primPUncQ (c.shellKernel N k) N l t y y') z z'‖ ≤
        C₄ * l * shellScale N k / N := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C1, N1, h1⟩ := caps_P χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C2, N2, h2⟩ := caps_g χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C3, N3, h3⟩ := caps_g_tau χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C4, N4, h4⟩ := caps_centre χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C5, N5, h5⟩ := caps_centre_grad χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨max C1 (max C2 (max C3 (max C4 C5))), max 1 (max N1 (max N2 (max N3 (max N4 N5)))),
    ?_⟩
  intro N hN c hc t ht l hl k hk z z'
  simp only [max_le_iff] at hN
  obtain ⟨hN1, hNa, hNb, hNc, hNd, hNe⟩ := hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlpos : 0 < l := by
    rcases hl with rfl | rfl
    · exact Real.rpow_pos_of_pos hNpos _
    · exact Real.rpow_pos_of_pos hNpos _
  have hr : 0 < shellScale N k := by
    unfold shellScale
    have : 0 < shortCutoff N := Real.rpow_pos_of_pos hNpos _
    positivity
  have hu : 0 < angleBr (z.2 - z'.2) := by unfold angleBr; positivity
  have m1 : C1 ≤ max C1 (max C2 (max C3 (max C4 C5))) := le_max_left _ _
  have m2 : C2 ≤ max C1 (max C2 (max C3 (max C4 C5))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have m3 : C3 ≤ max C1 (max C2 (max C3 (max C4 C5))) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have m4 : C4 ≤ max C1 (max C2 (max C3 (max C4 C5))) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have m5 : C5 ≤ max C1 (max C2 (max C3 (max C4 C5))) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))
  set Cm := max C1 (max C2 (max C3 (max C4 C5)))
  have g1 := h1 N hNa c hc t ht l hl k hk z z'
  have g2 := h2 N hNb c hc t ht l hl k hk z z'
  have g3 := h3 N hNc c hc t ht l hl k hk z z'
  have g4 := h4 N hNd c hc t ht l hl k hk z z'
  have g5 := h5 N hNe c hc t ht l hl k hk z z'
  have hN0 : (0 : ℝ) ≤ N := hNpos.le
  refine ⟨g1.trans ?_, g2.trans ?_, fun hl' => (g3 hl').trans ?_, g4.trans ?_, g5.trans ?_⟩
  · gcongr
  · gcongr
  · gcongr
  · gcongr
  · gcongr

/-- **Crude sup bound on the full `g^l`** (REVIEW_FINDINGS F24'): `‖g^l_{zz'}‖ ≤ N^κ` for
`l ∈ {m, τ}`, used for the deterministic bounds on the bad colourings.
Remaining (sorry): `‖∇_v F‖ ≤ Lip(F)` (`gradient` is `0` if not differentiable), so it suffices that
`v ↦ P^l(z_v, z')` is `N^κ`-Lipschitz: `K^τ` is `ε⁻³`-Lipschitz and bounded by `ε⁻²`, hence `U^{K^τ}`
is Lipschitz in the first phase variable (`ψ` Lipschitz by `bound_fderiv`, `μ` a probability measure),
and the characteristic is `e^{C'}`-Lipschitz in the initial point (`timedepFlow_lipschitz_in_initial`
with the field Lipschitz constant from `VPBounds`), `l ≤ τ ≤ 1`. -/
theorem gP_crude_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) → ∀ z z' : Phase,
      ‖c.gP N l t z z'‖ ≤ (N : ℝ) ^ κ := by
  sorry

end CoulombCutoff
