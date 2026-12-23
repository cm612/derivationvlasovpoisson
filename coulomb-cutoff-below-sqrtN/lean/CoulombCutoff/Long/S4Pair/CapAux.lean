module

public import CoulombCutoff.Long.S7Fluct.RepeatInputs
public import CoulombCutoff.Long.S4Pair.Defs
public import CoulombCutoff.Short.S4Average.Caps
public import CoulombCutoff.Long.S3Shift.BjGeneric

/-!
# rev3 §4.2: generic pieces of `eq:cap` (node B.4.3)

Pieces of the proof of `cap_bound_long` (rev3 `eq:cap`, L1126-1141; port of rev4 `caps_P`,
A.S4.4) that do not mention the dyadic shells of `K^τ`:
* `capEnv_facts`: the environment of §4 on `[-1, T+1]` (from `vp_bounds_long`, `weight_bound`,
  `referenceDensity_bounds`): the field is `L`-Lipschitz (`ShiftHyp` of the §3 context `sctx`,
  whose relative paths and score are those of `ctx`), `g_τ, |∇g_τ| ≤ K ⟨v⟩^{-n}`, `μ_τ` is a
  probability measure, and `|ψ_τ| + |∇ψ_τ| ≤ C_σ N^σ` (the score of `g_t` is bounded only up to
  `N^σ`, which is the `L^σ` loss of `eq:cap`).
* `visitProj_gen`: rev4 `visit_projection` for the characteristics of any field `L`-Lipschitz on
  `[t, t + l]` with `(L + 1) C_v l ≤ 1/32` (explicit constant `8 C_v (L + 1)`).
* `capsP_gen`: rev4 `caps_P` for any kernel `Q` bounded by `A/r²` on `B_{2r}` and vanishing
  outside, any `ψ` bounded by `Λ` and `Λ`-Lipschitz along the paths:
  `|P^l_unc| + l |B^l_unc| ≤ 20 A Λ (16(L+1) + 2)² / (N r ⟨u⟩)`.
* `visitTimeR` (the visit time `|{s ∈ (0, l] : |R_s| ≤ ρ}|`) and its bounds `visitTimeR_bounds`;
  `capsDiff_gen` (variation of the uncentred primitives under a change of the first point) and
  `capGrad_gen` (`‖∇_x P_unc‖ + l⁻¹ ‖∇_v P_unc‖ ≼ 1/(N r²)`, with the `⟨u⟩` gain for `r ≤ 2l`),
  both via local Lipschitz bounds.

Differs from the paper (and rev4): the constants are explicit in `L, Λ, A`; the score bound is
`N^σ` (`referenceDensity_bounds`) instead of a constant.

Main declarations: `capEnv_facts`, `visitProj_gen`, `capsP_gen`, `visitTimeR`, `capsDiff_gen`,
`capGrad_gen`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-! ### Scales -/

/-- `0 < ε`. -/
theorem capAux_cutoffScale_pos (β : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < cutoffScale β N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

/-- `0 < τ`. -/
theorem capAux_tauLong_pos (β κ : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < tauLong β κ N :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (lScale_one_le hN)) _

/-- `0 < m`. -/
theorem capAux_mLong_pos (β κ : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < mLong β κ N :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (lScale_one_le hN)) _

/-- `τ ≤ 1` (`γ > 0`). -/
theorem capAux_tauLong_le_one {β κ : ℝ} (hβ : 1 / 2 ≤ β) (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N) :
    tauLong β κ N ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (lScale_one_le hN) (by linarith [gammaExp_pos hβ hκ])

/-- `N^{σ/42} = L^σ`. -/
theorem capAux_rpow_eq_lScale (N : ℕ) (σ : ℝ) : (N : ℝ) ^ (σ / 42) = lScale N ^ σ := by
  unfold lScale
  rw [← Real.rpow_mul (Nat.cast_nonneg N)]
  ring_nf

/-- `0 ≤ L^σ`. -/
theorem capAux_lScale_rpow_nonneg (N : ℕ) (σ : ℝ) : 0 ≤ lScale N ^ σ :=
  Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) _

/-- `1 ≤ L^σ` for `σ ≥ 0`. -/
theorem capAux_one_le_lScale_rpow {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 ≤ σ) :
    1 ≤ lScale N ^ σ :=
  Real.one_le_rpow (lScale_one_le hN) hσ

/-- For `l ∈ {m, τ}`: `0 < l ≤ τ ≤ 1`. -/
theorem capAux_l_facts {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ) {N : ℕ}
    (hN : 1 ≤ N) {l : ℝ} (hl : l = mLong β κ N ∨ l = tauLong β κ N) :
    0 < l ∧ l ≤ tauLong β κ N ∧ tauLong β κ N ≤ 1 := by
  have hτ1 := capAux_tauLong_le_one hβ.1 hκ hN
  rcases hl with rfl | rfl
  · exact ⟨capAux_mLong_pos β κ hN, mLong_le_tauLong hβ hκ hN, hτ1⟩
  · exact ⟨capAux_tauLong_pos β κ hN, le_rfl, hτ1⟩

/-! ### The environment -/

/-- Lipschitz bound from a bound on the derivative (for a differentiable map on `Phase`). -/
theorem capAux_lip_of_fderiv {ψ : Phase → Pos} {Λ : ℝ} (hd : Differentiable ℝ ψ)
    (hb : ∀ z, ‖fderiv ℝ ψ z‖ ≤ Λ) (a b : Phase) : ‖ψ a - ψ b‖ ≤ Λ * ‖a - b‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (f := ψ) (s := Set.univ) (C := Λ)
    (fun _ _ => hd.differentiableAt) (fun x _ => hb x) convex_univ (Set.mem_univ b)
    (Set.mem_univ a)

/-- `ShiftHyp` does not involve the observable, so it passes from `sctx` to `vctx`. -/
theorem ShiftHyp.vctx {e : PairEnv} {T L : ℝ} (h : ShiftHyp e.sctx T L) : ShiftHyp e.vctx T L :=
  ⟨h.hω, h.sol, h.char, h.L_nonneg, h.lip⟩

/-- `|∇_v b_τ| ≤ Λ` and `|∇(∇_v b_τ)| ≤ Λ` for `b_τ` in the `C²_b` ball of radius `Λ`. -/
theorem capAux_vGrad_bounds {T Λ : ℝ} {b : ℝ → Phase → ℝ} (hb : AdjointC2b T Λ b) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (-1 : ℝ) (T + 1)) (z : Phase) :
    ‖vGrad b τ z‖ ≤ Λ ∧ ‖fderiv ℝ (vGrad b τ) z‖ ≤ Λ :=
  ⟨norm_vGrad_le_of_isC2Bounded ⟨hb.contDiff τ hτ, hb.bound τ hτ⟩ z,
    norm_fderiv_le_of_lip' ℝ (hb.nonneg_of_mem hτ)
      (Filter.Eventually.of_forall fun w => hb.norm_vGrad_sub_le_of_mem hτ w z)⟩

/-- **The environment of `eq:cap`** (from `vp_bounds_long`, `weight_bound`,
`referenceDensity_bounds`): constants `L, K ≥ 0` and `C_σ` such that for every solution, `N` and
kernel: the §3 context satisfies `ShiftHyp` with constant `L`; `g_τ` and `|∇g_τ|` are
`≤ K ⟨v⟩^{-n}`, `g_τ > 0` is `C²` and `μ_τ` is a probability measure (`τ ∈ [-1, T+1]`);
`|ψ_τ| + |∇ψ_τ| ≤ C_σ N^σ` for both observables (for `∇_v b` the bound is `2Λ`); `ψ` is jointly continuous on `(-1, T+1) × Phase` and differentiable in
`z` there; `g` is jointly continuous. -/
theorem capEnv_facts {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) :
    ∃ L K : ℝ, 0 ≤ L ∧ 0 ≤ K ∧ ∃ Cs : ℝ → ℝ, ∀ f : ℝ → Phase → ℝ,
      ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
      PairSolObs ω T β c C₀ fin f φ N Kε ob →
        ShiftHyp (PairEnv.sctx ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩) T L ∧
        (∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z : Phase,
          referenceDensity ϕ Cg W fin φ N τ z ≤ K * angleBr z.2 ^ (-n)) ∧
        (∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z : Phase,
          ‖fderiv ℝ (referenceDensity ϕ Cg W fin φ N τ) z‖ ≤ K * angleBr z.2 ^ (-n)) ∧
        (∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ContDiff ℝ 2 (referenceDensity ϕ Cg W fin φ N τ)) ∧
        (∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, 0 < referenceDensity ϕ Cg W fin φ N τ z) ∧
        (∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1),
          IsProbabilityMeasure (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) τ)) ∧
        (∀ σ : ℝ, 0 < σ → ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z : Phase,
          ‖PairEnv.ψ ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ τ z‖ +
            ‖fderiv ℝ (PairEnv.ψ
              ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ τ) z‖ ≤
            Cs σ * (N : ℝ) ^ σ) ∧
        (∀ τ ∈ Set.Ioo (-1 : ℝ) (T + 1), ∀ z : Phase,
          DifferentiableAt ℝ (fun q : ℝ × Phase =>
            PairEnv.ψ ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ q.1 q.2)
            (τ, z)) ∧
        Continuous (fun q : ℝ × Phase => referenceDensity ϕ Cg W fin φ N q.1 q.2) := by
  have hω := hD.ω_mem
  have hT := hD.T_pos
  have hdat := hD.datum
  obtain ⟨C1, α, hV⟩ := vp_bounds_long ω hω T hT W n fin hdat
  obtain ⟨Cw, hCw0, hCw⟩ := weight_bound ω hω T hT W n fin hdat
  obtain ⟨Cr, Cs, Csα, hR⟩ := referenceDensity_bounds hω hT hdat hD.mollifier hD.moll_const
  refine ⟨|C1|, |Cr| * Cw * Cw, abs_nonneg _, by positivity,
    fun σ => |Cs σ| + 2 * |C₀|, ?_⟩
  intro f φ N Kε ob hS
  have hVB := hV f hS.sol hS.init φ hS.char
  obtain ⟨hC1, hdiff, hRt⟩ := hR f hS.sol hS.init φ hS.char N hS.two_le
  set g := referenceDensity ϕ Cg W fin φ N with hgdef
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  have hlip : ∀ σ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x y : Pos,
      ‖selfField ω f σ x - selfField ω f σ y‖ ≤ |C1| * ‖x - y‖ := by
    intro σ hσ x y
    have hd : Differentiable ℝ (selfField ω f σ) :=
      (hVB.field_contDiff σ hσ).differentiable (by norm_num)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := selfField ω f σ) (s := Set.univ)
      (C := |C1|) (fun x _ => hd x)
      (fun x _ => (hVB.fderiv_field_le σ hσ x).trans (le_abs_self C1))
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
  -- the weight bound `W_τ ≤ Cw² ⟨v⟩^{-n}`
  have hWt : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z : Phase,
      transportedWeight W φ τ z ≤ Cw * (Cw * angleBr z.2 ^ (-n)) := by
    intro τ hτ z
    obtain ⟨-, hwb1, hwb2⟩ := hCw f hS.sol hS.init φ hS.char τ hτ z.1 z.2
    unfold transportedWeight
    have := mul_le_mul_of_nonneg_left hwb2 hCw0.le
    exact (by simpa using hwb1 : W (φ 0 τ z) ≤ Cw * W (z.1 - τ • z.2, z.2)).trans this
  have hsum : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z : Phase,
      g τ z + ‖fderiv ℝ (g τ) z‖ ≤ |Cr| * Cw * Cw * angleBr z.2 ^ (-n) := by
    intro τ hτ z
    obtain ⟨-, hpos, -, -, -, -, hW, -, -⟩ := hRt τ hτ
    have h1 := hW z
    have h4 : 0 ≤ g τ z * ‖score g τ z‖ ^ 2 := by
      have := (hpos z).le
      positivity
    have hWpos : 0 ≤ transportedWeight W φ τ z := (hdat.W_pos _).le
    calc g τ z + ‖fderiv ℝ (g τ) z‖ ≤ Cr * transportedWeight W φ τ z := by linarith
      _ ≤ |Cr| * transportedWeight W φ τ z := by gcongr; exact le_abs_self _
      _ ≤ |Cr| * (Cw * (Cw * angleBr z.2 ^ (-n))) := by gcongr; exact hWt τ hτ z
      _ = |Cr| * Cw * Cw * angleBr z.2 ^ (-n) := by ring
  refine ⟨⟨hω', hS.sol, hS.char, abs_nonneg _, hlip⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ hτ z
    have := hsum τ hτ z
    have := norm_nonneg (fderiv ℝ (g τ) z)
    linarith
  · intro τ hτ z
    have := hsum τ hτ z
    obtain ⟨-, hpos, -⟩ := hRt τ hτ
    have := (hpos z).le
    linarith
  · intro τ hτ
    exact (hRt τ hτ).1
  · intro τ hτ
    exact (hRt τ hτ).2.1
  · intro τ hτ
    obtain ⟨-, hpos, hint, -⟩ := hRt τ hτ
    exact vlasovMeasure_isProbability_of (fun z => (hpos z).le) hint
  · intro σ hσ τ hτ z
    have hNσ : (1 : ℝ) ≤ (N : ℝ) ^ σ :=
      Real.one_le_rpow (by exact_mod_cast (by have := hS.two_le; omega : 1 ≤ N)) hσ.le
    have hadm := hS.adm
    cases ob with
    | score =>
      obtain ⟨-, -, -, -, -, -, -, hsc, -⟩ := hRt τ hτ
      refine (hsc σ hσ z).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
      have := le_abs_self (Cs σ)
      have := abs_nonneg C₀
      linarith
    | adj b =>
      obtain ⟨h1, h2⟩ := capAux_vGrad_bounds hadm.2 hτ z
      have h3 := le_abs_self C₀
      have h4 := abs_nonneg (Cs σ)
      have h5 : ‖vGrad b τ z‖ + ‖fderiv ℝ (vGrad b τ) z‖ ≤ |Cs σ| + 2 * |C₀| := by linarith
      exact h5.trans (le_mul_of_one_le_right (by positivity) hNσ)
  · have hadm := hS.adm
    cases ob with
    | score => exact hdiff
    | adj b =>
      exact fun τ hτ z => vGrad_differentiableAt_window hω hT hdat hS.sol hS.init hadm.1 hadm.2 hτ z
  · exact hC1.continuous

/-! ### Visits for the characteristics of a Lipschitz field -/

/-- **Visits** (rev4 `visit_projection`, A.S4.3) for the characteristics of any field `L`-Lipschitz
at the times `t + s`, `s ∈ [0, l]`, with `(L + 1) C_v l ≤ 1/32`: a visit `|R_s| ≤ C_v r` gives
`|x - x'| ≤ C₃ (r + l|u|)`, `|Ṙ_s - u| ≤ C₃ l (r + l|u|)` on `[0, l]` and, for `|u| ≥ r`, visits
of total duration `≤ C₃ r/|u|`, with `C₃ = 8 C_v (L + 1)`.  The proof is that of rev4. -/
theorem visitProj_gen {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    {t l L Cv r : ℝ} (hL : 0 ≤ L) (hl : 0 < l) (hCv : 1 ≤ Cv) (hk : (L + 1) * Cv * l ≤ 1 / 32)
    (hLip : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ x y : Pos,
      ‖selfField c.ω c.f (t + s) x - selfField c.ω c.f (t + s) y‖ ≤ L * ‖x - y‖)
    (hr : 0 < r) (z z' : Phase)
    (hvis : ∃ s ∈ Set.Icc (0 : ℝ) l, ‖c.relPos t s z z'‖ ≤ Cv * r) :
    ‖z.1 - z'.1‖ ≤ 8 * Cv * (L + 1) * (r + l * ‖z.2 - z'.2‖) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) l,
        ‖c.relVel t s z z' - (z.2 - z'.2)‖ ≤ 8 * Cv * (L + 1) * l * (r + l * ‖z.2 - z'.2‖)) ∧
      (r ≤ ‖z.2 - z'.2‖ →
        volume {s : ℝ | s ∈ Set.Icc (0 : ℝ) l ∧ ‖c.relPos t s z z'‖ ≤ Cv * r} ≤
          ENNReal.ofReal (8 * Cv * (L + 1) * r / ‖z.2 - z'.2‖)) := by
  obtain ⟨s₀, hs₀, hvis⟩ := hvis
  have hCv0 : 0 < Cv := by linarith
  have hone : 1 ≤ (L + 1) * Cv := by nlinarith
  have hl1 : l ≤ 1 := by nlinarith
  have hLl : L * l ≤ 1 / 32 := by nlinarith
  have hLl2 : L * l ^ 2 ≤ 1 / 4 := by nlinarith
  have hRd : ∀ s, HasDerivAt (fun s => c.relPos t s z z') (c.relVel t s z z') s := fun s =>
    (AvgCtx.pathAt_hasDerivAt_char hchar t z s).1.sub (AvgCtx.pathAt_hasDerivAt_char hchar t z' s).1
  have hWd : ∀ s, HasDerivAt (fun s => c.relVel t s z z')
      (selfField c.ω c.f (t + s) (c.pathAt t s z).1 - selfField c.ω c.f (t + s) (c.pathAt t s z').1)
      s := fun s =>
    (AvgCtx.pathAt_hasDerivAt_char hchar t z s).2.sub (AvgCtx.pathAt_hasDerivAt_char hchar t z' s).2
  have hD : ∀ s ∈ Set.Icc (0 : ℝ) l,
      ‖selfField c.ω c.f (t + s) (c.pathAt t s z).1 - selfField c.ω c.f (t + s) (c.pathAt t s z').1‖
        ≤ L * ‖c.relPos t s z z'‖ := fun s hs => hLip s hs _ _
  have hR0 : c.relPos t 0 z z' = z.1 - z'.1 := AvgCtx.relPos_zero_char hchar t z z'
  have hW0 : c.relVel t 0 z z' = z.2 - z'.2 := by
    simp [AvgCtx.relVel, AvgCtx.pathAt, hchar.self]
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ := visit_core _ _ _ L l hL hl.le hLl2 hRd hWd hD
  rw [hR0, hW0] at hm2
  simp only [hR0, hW0] at hm3 hm4
  set a := ‖z.1 - z'.1‖ with ha
  set b := ‖z.2 - z'.2‖ with hb
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm1 0 ⟨le_rfl, hl.le⟩)
  have hLm : L * l ^ 2 * m ≤ (1 / 16) * (a + l * b) := by
    have : L * l ^ 2 ≤ 1 / 32 := by nlinarith
    nlinarith
  have hA : a ≤ 2 * Cv * r + 2 * l * b := by
    have h1 := hm4 s₀ hs₀
    have h2 : ‖z.1 - z'.1‖ ≤ ‖c.relPos t s₀ z z'‖ +
        ‖c.relPos t s₀ z z' - (z.1 - z'.1) - s₀ • (z.2 - z'.2)‖ + ‖s₀ • (z.2 - z'.2)‖ := by
      calc ‖z.1 - z'.1‖ = ‖-(c.relPos t s₀ z z') +
            (c.relPos t s₀ z z' - (z.1 - z'.1) - s₀ • (z.2 - z'.2)) + s₀ • (z.2 - z'.2)‖ := by
              rw [← norm_neg]; congr 1; abel
        _ ≤ ‖-(c.relPos t s₀ z z')‖ + ‖c.relPos t s₀ z z' - (z.1 - z'.1) - s₀ • (z.2 - z'.2)‖
            + ‖s₀ • (z.2 - z'.2)‖ := norm_add₃_le
        _ = _ := by rw [norm_neg]
    have h3 : ‖s₀ • (z.2 - z'.2)‖ ≤ l * b := by
      rw [norm_smul, Real.norm_of_nonneg hs₀.1]
      exact mul_le_mul_of_nonneg_right hs₀.2 hb0
    nlinarith
  have hWb : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖c.relVel t s z z' - (z.2 - z'.2)‖ ≤
      6 * L * Cv * l * (r + l * b) := by
    intro s hs
    refine (hm3 s hs).trans ?_
    have : m ≤ 6 * Cv * (r + l * b) := by
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hCv) hl.le) hb0]
    calc L * l * m ≤ L * l * (6 * Cv * (r + l * b)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 2 * Cv * r ≤ 8 * Cv * (L + 1) * r := by
      have := mul_pos hCv0 hr
      nlinarith
    have h2 : 2 * l * b ≤ 8 * Cv * (L + 1) * (l * b) := by
      have := mul_nonneg hl.le hb0
      nlinarith
    have e : 8 * Cv * (L + 1) * (r + l * b) = 8 * Cv * (L + 1) * r + 8 * Cv * (L + 1) * (l * b) := by
      ring
    rw [e]; linarith
  · intro s hs
    refine (hWb s hs).trans ?_
    have : 0 ≤ l * (r + l * b) := by positivity
    nlinarith
  · intro hrb
    have hbpos : 0 < b := lt_of_lt_of_le hr hrb
    have hWb2 : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖c.relVel t s z z' - (z.2 - z'.2)‖ ≤ b / 2 := by
      intro s hs
      refine (hWb s hs).trans ?_
      have h1 : r + l * b ≤ 2 * b := by nlinarith
      have h2 : 0 ≤ L * Cv * l := by positivity
      have h3 : L * Cv * l ≤ 1 / 32 := by nlinarith
      calc 6 * L * Cv * l * (r + l * b) = 6 * (L * Cv * l) * (r + l * b) := by ring
        _ ≤ 6 * (L * Cv * l) * (2 * b) := by gcongr
        _ ≤ b / 2 := by nlinarith
    have := visit_duration (fun s => c.relPos t s z z') (fun s => c.relVel t s z z') (z.2 - z'.2)
      l Cv r hl.le hCv0 hr hbpos hRd hWb2 s₀ hs₀ hvis
    refine this.trans (ENNReal.ofReal_le_ofReal ?_)
    show 8 * Cv * r / b ≤ 8 * Cv * (L + 1) * r / b
    apply div_le_div_of_nonneg_right _ hbpos.le
    have : 0 ≤ Cv * r := by positivity
    nlinarith

/-- Continuity in `s` of the relative position along characteristics. -/
theorem capAux_continuous_relPos {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    (t : ℝ) (z z' : Phase) : Continuous fun s => c.relPos t s z z' :=
  continuous_iff_continuousAt.2 fun s =>
    ((AvgCtx.pathAt_hasDerivAt_char hchar t z s).1.sub
      (AvgCtx.pathAt_hasDerivAt_char hchar t z' s).1).continuousAt

/-- **Clause 1 of `eq:cap`, generic form** (rev4 `caps_P`, A.S4.4): for the characteristics of a
field `L`-Lipschitz on `[t, t + l]` with `(L + 1) 2 l ≤ 1/32`, `ψ_{t+s}` bounded by `Λ` and
`Λ`-Lipschitz, and a kernel `Q` with `|Q| ≤ A_Q/r²` on `B_{2r}`, `Q = 0` outside (`0 < r ≤ 4`):
`|P^l_unc| + l |B^l_unc| ≤ 20 A_Q Λ (A + 2)² / (N r ⟨u⟩)`, `A = 16 (L + 1)`.  The proof is that of
rev4 (`visitProj_gen` with `C_v = 2`, `caps_P_arith`). -/
theorem capsP_gen {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    {t l L Λ AQ r : ℝ} {N : ℕ} (hN : 1 ≤ N) (hL : 0 ≤ L) (hl0 : 0 < l)
    (hk : (L + 1) * 2 * l ≤ 1 / 32)
    (hLip : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ x y : Pos,
      ‖selfField c.ω c.f (t + s) x - selfField c.ω c.f (t + s) y‖ ≤ L * ‖x - y‖)
    (hΛ0 : 0 ≤ Λ) (hψb : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ w, ‖c.ψ (t + s) w‖ ≤ Λ)
    (hψl : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ a b, ‖c.ψ (t + s) a - c.ψ (t + s) b‖ ≤ Λ * ‖a - b‖)
    (hr0 : 0 < r) (hr4 : r ≤ 4) (hAQ : 0 ≤ AQ) {Q : Pos → Pos}
    (hQb : ∀ x, ‖x‖ ≤ 2 * r → ‖Q x‖ ≤ AQ / r ^ 2) (hQ0 : ∀ x, 2 * r < ‖x‖ → Q x = 0)
    (z z' : Phase) :
    |c.primPUncQ Q N l t z z'| + l * |c.primBUncQ Q N l t z z'| ≤
      20 * AQ * Λ * (16 * (L + 1) + 2) ^ 2 / (N * r * angleBr (z.2 - z'.2)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set A := 16 * (L + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  have hv := fun hvis => visitProj_gen hchar hL hl0 (by norm_num : (1 : ℝ) ≤ 2) hk hLip hr0 z z' hvis
  have hl1 : l ≤ 1 := by nlinarith
  set u := ‖z.2 - z'.2‖ with hu
  have hu0 : 0 ≤ u := norm_nonneg _
  set U := angleBr (z.2 - z'.2) with hU
  have hU0 : 1 ≤ U := one_le_angleBr _
  have hRcont := capAux_continuous_relPos hchar t z z'
  set S : Set ℝ := {s | ‖c.relPos t s z z'‖ ≤ 2 * r} with hS
  have hSm : MeasurableSet S := (isClosed_le hRcont.norm continuous_const).measurableSet
  set h : ℝ → ℝ := fun s => hQ (c.ψ (t + s)) Q (c.pathAt t s z) (c.pathAt t s z') with hh
  have key : ∀ F : ℝ → ℝ, (∀ s ∈ Set.Icc (0 : ℝ) l, ‖F s‖ ≤ ‖h s‖) →
      ‖∫ s in (0 : ℝ)..l, F s‖ ≤ 10 * AQ * Λ * (A + 2) ^ 2 / (r * U) := by
    intro F hF
    have hCpos : 0 ≤ 10 * AQ * Λ * (A + 2) ^ 2 / (r * U) := by positivity
    by_cases hex : ∃ s ∈ Set.Icc (0 : ℝ) l, ‖c.relPos t s z z'‖ ≤ 2 * r
    · obtain ⟨h1, h2, h3⟩ := hv hex
      set W := min (2 * Λ) (Λ * (A + 2) * (r + u)) with hW
      have hW0 : 0 ≤ W := le_min (by positivity) (by positivity)
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖F s‖ ≤ S.indicator (fun _ => AQ * W / r ^ 2) s := by
        intro s hs
        by_cases hsS : s ∈ S
        · rw [Set.indicator_of_mem hsS]
          refine (hF s hs).trans ?_
          have hQ4 := hQb (c.relPos t s z z') hsS
          have hψ1 : ‖c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z')‖ ≤ 2 * Λ := by
            have a1 := hψb s hs (c.pathAt t s z)
            have a2 := hψb s hs (c.pathAt t s z')
            have := norm_sub_le (c.ψ (t + s) (c.pathAt t s z)) (c.ψ (t + s) (c.pathAt t s z'))
            linarith
          have hψ2 : ‖c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z')‖ ≤
              Λ * (A + 2) * (r + u) := by
            refine (hψl s hs _ _).trans ?_
            have hz : ‖c.pathAt t s z - c.pathAt t s z'‖ ≤ (A + 2) * (r + u) := by
              rw [Prod.norm_def]
              have e1 : ‖(c.pathAt t s z - c.pathAt t s z').1‖ ≤ 2 * r := hsS
              have e2 : ‖(c.pathAt t s z - c.pathAt t s z').2‖ ≤ u + A * (r + u) := by
                have g1 := h2 s hs
                have : (c.pathAt t s z - c.pathAt t s z').2 = c.relVel t s z z' := rfl
                rw [this]
                have g2 : ‖c.relVel t s z z'‖ ≤ ‖c.relVel t s z z' - (z.2 - z'.2)‖ + u := by
                  have := norm_le_norm_add_norm_sub' (c.relVel t s z z') (z.2 - z'.2)
                  linarith
                have g3 : 8 * 2 * (L + 1) * l * (r + l * u) ≤ A * (r + u) := by
                  have hlu : l * (r + l * u) ≤ r + u := by
                    have : 0 ≤ l * u := by positivity
                    nlinarith
                  calc 8 * 2 * (L + 1) * l * (r + l * u) = A * (l * (r + l * u)) := by
                        rw [hA]; ring
                    _ ≤ A * (r + u) := mul_le_mul_of_nonneg_left hlu hA0
                linarith
              refine max_le ?_ ?_ <;> nlinarith
            calc Λ * ‖c.pathAt t s z - c.pathAt t s z'‖ ≤ Λ * ((A + 2) * (r + u)) :=
                  mul_le_mul_of_nonneg_left hz hΛ0
              _ = _ := by ring
          have hψ : ‖c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z')‖ ≤ W :=
            le_min hψ1 hψ2
          have hhs : ‖h s‖ ≤ ‖c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z')‖ *
              ‖Q (c.relPos t s z z')‖ := norm_inner_le_norm _ _
          calc ‖h s‖ ≤ _ := hhs
            _ ≤ W * (AQ / r ^ 2) := mul_le_mul hψ hQ4 (norm_nonneg _) hW0
            _ = AQ * W / r ^ 2 := by ring
        · rw [Set.indicator_of_notMem hsS]
          refine (hF s hs).trans ?_
          have hQ0' := hQ0 (c.relPos t s z z') (by simpa [hS] using hsS)
          have : h s = 0 := by
            show inner ℝ _ (Q (c.relPos t s z z')) = 0
            rw [hQ0', inner_zero_right]
          rw [this]; simp
      have hmain := norm_intervalIntegral_le_indicator hl0 S hSm F hpt
      have hsub : S ∩ Set.Ioc 0 l ⊆
          {s : ℝ | s ∈ Set.Icc (0 : ℝ) l ∧ ‖c.relPos t s z z'‖ ≤ 2 * r} :=
        fun s hs => ⟨⟨hs.2.1.le, hs.2.2⟩, hs.1⟩
      have hv1 : (volume (S ∩ Set.Ioc 0 l)).toReal ≤ 1 := by
        have : volume (S ∩ Set.Ioc 0 l) ≤ ENNReal.ofReal 1 :=
          (measure_mono Set.inter_subset_right).trans
            (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_le_ofReal (by linarith))
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) this
      have hv2 : r ≤ u → (volume (S ∩ Set.Ioc 0 l)).toReal ≤ A * r / u := by
        intro hru
        have hle : 8 * 2 * (L + 1) * r / u ≤ A * r / u := le_of_eq (by rw [hA]; ring)
        have := ((measure_mono hsub).trans (h3 hru)).trans (ENNReal.ofReal_le_ofReal hle)
        exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (mul_nonneg hA0 hr0.le) hu0) this
      have hv0 : 0 ≤ (volume (S ∩ Set.Ioc 0 l)).toReal := ENNReal.toReal_nonneg
      have harith := caps_P_arith hΛ0 hA0 hr0 hr4 hu0 hv0 hv1 hv2 hW0 (min_le_left _ _)
        (min_le_right _ _) hU0 angleBr_le (fun h => angleBr_le_two_mul h)
        (fun h => angleBr_le_two h)
      refine hmain.trans ?_
      have hfin : AQ * W / r ^ 2 * (volume (S ∩ Set.Ioc 0 l)).toReal * (r * U) ≤
          10 * AQ * Λ * (A + 2) ^ 2 := by
        have e : AQ * W / r ^ 2 * (volume (S ∩ Set.Ioc 0 l)).toReal * (r * U) =
            AQ / 4 * (4 * W * (volume (S ∩ Set.Ioc 0 l)).toReal * U) / r := by
          field_simp
        rw [e, div_le_iff₀ hr0]
        calc AQ / 4 * (4 * W * (volume (S ∩ Set.Ioc 0 l)).toReal * U) ≤
            AQ / 4 * (40 * Λ * (A + 2) ^ 2 * r) := mul_le_mul_of_nonneg_left harith (by positivity)
          _ = _ := by ring
      rw [le_div_iff₀ (by positivity)]
      exact hfin
    · push Not at hex
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖F s‖ ≤ S.indicator (fun _ => (0 : ℝ)) s := by
        intro s hs
        have hsS : s ∉ S := fun hh => absurd hh (not_le.2 (hex s hs))
        rw [Set.indicator_of_notMem hsS]
        refine (hF s hs).trans ?_
        have hQ0' := hQ0 (c.relPos t s z z') (hex s hs)
        have : h s = 0 := by
          show inner ℝ _ (Q (c.relPos t s z z')) = 0
          rw [hQ0', inner_zero_right]
        rw [this]; simp
      have := norm_intervalIntegral_le_indicator hl0 S hSm F hpt
      have h0 : ‖∫ s in (0 : ℝ)..l, F s‖ ≤ 0 := by simpa using this
      exact h0.trans hCpos
  have k1 := key (fun s => (1 - s / l) * h s) (by
    intro s hs
    rw [norm_mul]
    have : ‖(1 - s / l)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      have : s / l ≤ 1 := (div_le_one hl0).2 hs.2
      have : 0 ≤ s / l := div_nonneg hs.1 hl0.le
      constructor <;> linarith
    calc ‖(1 - s / l)‖ * ‖h s‖ ≤ 1 * ‖h s‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = ‖h s‖ := one_mul _)
  have k2 := key h (fun s _ => le_rfl)
  have e1 : c.primPUncQ Q N l t z z' = (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, (1 - s / l) * h s := rfl
  have e2 : c.primBUncQ Q N l t z z' = ((N : ℝ) * l)⁻¹ * ∫ s in (0 : ℝ)..l, h s := rfl
  rw [e1, e2, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hNpos),
    abs_of_pos (inv_pos.2 (mul_pos hNpos hl0))]
  have : l * ((↑N * l)⁻¹ * |∫ s in (0 : ℝ)..l, h s|) = (N : ℝ)⁻¹ * |∫ s in (0 : ℝ)..l, h s| := by
    field_simp
  rw [this]
  rw [Real.norm_eq_abs] at k1 k2
  have hfin : (N : ℝ)⁻¹ * |∫ s in (0 : ℝ)..l, (1 - s / l) * h s| +
      (N : ℝ)⁻¹ * |∫ s in (0 : ℝ)..l, h s| ≤
        (N : ℝ)⁻¹ * (2 * (10 * AQ * Λ * (A + 2) ^ 2 / (r * U))) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hNpos.le)
  refine hfin.trans (le_of_eq ?_)
  field_simp
  ring

/-- `τ` is eventually below any `δ > 0`. -/
theorem capAux_tau_small {β κ : ℝ} (hβ : 1 / 2 ≤ β) (hκ : 0 < κ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → tauLong β κ N ≤ δ := by
  obtain ⟨N₁, hN₁⟩ := two_tau_log_sq_le hβ hκ hδ
  refine ⟨max N₁ 3, fun N hN => ?_⟩
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hlog : 1 ≤ Real.log N := by
    have : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact this.le.trans (Real.log_le_log (by norm_num) h3)
  have h := hN₁ N ((le_max_left _ _).trans hN)
  have hτ := capAux_tauLong_pos β κ (show 1 ≤ N by omega)
  have : 1 ≤ Real.log N ^ 2 := by nlinarith
  nlinarith

/-- The observable is `Λ`-Lipschitz at a time where it is differentiable with `|∇ψ| ≤ Λ`. -/
theorem capAux_score_lip {ψ : ℝ → Phase → Pos} {τ Λ : ℝ}
    (hd : ∀ z, DifferentiableAt ℝ (fun q : ℝ × Phase => ψ q.1 q.2) (τ, z))
    (hb : ∀ z, ‖fderiv ℝ (ψ τ) z‖ ≤ Λ) (a b : Phase) :
    ‖ψ τ a - ψ τ b‖ ≤ Λ * ‖a - b‖ := by
  have hd' : Differentiable ℝ (ψ τ) := fun z =>
    (hd z).comp z ((differentiableAt_const τ).prodMk differentiableAt_id)
  exact capAux_lip_of_fderiv hd' hb a b

/-- The bound on `ψ` of `capEnv_facts` with `σ/42`: `|ψ| ≤ |C| L^σ`, `|∇ψ| ≤ |C| L^σ`. -/
theorem capAux_score_bounds {ψ : ℝ → Phase → Pos} {τ σ Cs : ℝ} {N : ℕ}
    (h : ∀ z, ‖ψ τ z‖ + ‖fderiv ℝ (ψ τ) z‖ ≤ Cs * (N : ℝ) ^ (σ / 42)) (z : Phase) :
    ‖ψ τ z‖ ≤ |Cs| * lScale N ^ σ ∧ ‖fderiv ℝ (ψ τ) z‖ ≤ |Cs| * lScale N ^ σ := by
  have h1 := h z
  rw [capAux_rpow_eq_lScale] at h1
  have h2 : Cs * lScale N ^ σ ≤ |Cs| * lScale N ^ σ :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (capAux_lScale_rpow_nonneg N σ)
  have := norm_nonneg (ψ τ z)
  have := norm_nonneg (fderiv ℝ (ψ τ) z)
  constructor <;> linarith

/-! ### Visit times and path perturbations -/

/-- The visit time `|{s ∈ (0, l] : |R_s| ≤ ρ}|` (rev4 `visitTime` with a general radius). -/
noncomputable def visitTimeR (c : AvgCtx) (ρ l t : ℝ) (z z' : Phase) : ℝ :=
  (volume ({s : ℝ | ‖c.relPos t s z z'‖ ≤ ρ} ∩ Set.Ioc 0 l)).toReal

/-- `0 ≤ V ≤ l`, and `V ≤ 24 (L + 1) r/|u|` for `|u| ≥ r`, for the visit time at radius `3r`
(`visitProj_gen` with `C_v = 3`). -/
theorem visitTimeR_bounds {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    {t l L r : ℝ} (hL : 0 ≤ L) (hl0 : 0 < l) (hk : (L + 1) * 3 * l ≤ 1 / 32)
    (hLip : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ x y : Pos,
      ‖selfField c.ω c.f (t + s) x - selfField c.ω c.f (t + s) y‖ ≤ L * ‖x - y‖)
    (hr0 : 0 < r) (z z' : Phase) :
    0 ≤ visitTimeR c (3 * r) l t z z' ∧ visitTimeR c (3 * r) l t z z' ≤ l ∧
      (r ≤ ‖z.2 - z'.2‖ → visitTimeR c (3 * r) l t z z' ≤ 24 * (L + 1) * r / ‖z.2 - z'.2‖) := by
  set S : Set ℝ := {s : ℝ | ‖c.relPos t s z z'‖ ≤ 3 * r} with hS
  refine ⟨ENNReal.toReal_nonneg, ?_, ?_⟩
  · have : volume (S ∩ Set.Ioc 0 l) ≤ ENNReal.ofReal l :=
      (measure_mono Set.inter_subset_right).trans (by rw [Real.volume_Ioc, sub_zero])
    exact ENNReal.toReal_le_of_le_ofReal hl0.le this
  · intro hru
    have hu1 : 0 < ‖z.2 - z'.2‖ := hr0.trans_le hru
    by_cases hex : ∃ s ∈ Set.Icc (0 : ℝ) l, ‖c.relPos t s z z'‖ ≤ 3 * r
    · obtain ⟨-, -, h3⟩ := visitProj_gen hchar hL hl0 (by norm_num : (1 : ℝ) ≤ 3) hk hLip hr0
        z z' hex
      have hsub : S ∩ Set.Ioc 0 l ⊆
          {s : ℝ | s ∈ Set.Icc (0 : ℝ) l ∧ ‖c.relPos t s z z'‖ ≤ 3 * r} :=
        fun s hs => ⟨⟨hs.2.1.le, hs.2.2⟩, hs.1⟩
      have hle : 8 * 3 * (L + 1) * r / ‖z.2 - z'.2‖ ≤ 24 * (L + 1) * r / ‖z.2 - z'.2‖ :=
        le_of_eq (by ring)
      have := ((measure_mono hsub).trans (h3 hru)).trans (ENNReal.ofReal_le_ofReal hle)
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
    · push Not at hex
      have : S ∩ Set.Ioc 0 l = ∅ := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hsS hs
        exact absurd hsS (not_le.2 (hex s ⟨hs.1.le, hs.2⟩))
      unfold visitTimeR
      rw [← hS, this, measure_empty, ENNReal.toReal_zero]; positivity

/-- On a visit `|R_s| ≤ 3r` the two values of `ψ` differ by `≤ min(2Λ, Λ (A + 2)(r + |u|))`,
`A = 24 (L + 1)` (`visitProj_gen` with `C_v = 3`, `ψ` bounded and Lipschitz). -/
theorem capAux_psi_visit {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    {t l L Λ r : ℝ} (hL : 0 ≤ L) (hl0 : 0 < l) (hk : (L + 1) * 3 * l ≤ 1 / 32)
    (hLip : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ x y : Pos,
      ‖selfField c.ω c.f (t + s) x - selfField c.ω c.f (t + s) y‖ ≤ L * ‖x - y‖)
    (hΛ0 : 0 ≤ Λ) (hψb : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ w, ‖c.ψ (t + s) w‖ ≤ Λ)
    (hψl : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ a b, ‖c.ψ (t + s) a - c.ψ (t + s) b‖ ≤ Λ * ‖a - b‖)
    (hr0 : 0 < r) (z z' : Phase) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) l)
    (hsS : ‖c.relPos t s z z'‖ ≤ 3 * r) :
    ‖c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z')‖ ≤
      min (2 * Λ) (Λ * (24 * (L + 1) + 2) * (r + ‖z.2 - z'.2‖)) := by
  obtain ⟨-, h2, -⟩ := visitProj_gen hchar hL hl0 (by norm_num : (1 : ℝ) ≤ 3) hk hLip hr0 z z'
    ⟨s, hs, hsS⟩
  have hl1 : l ≤ 1 := by nlinarith
  set u := ‖z.2 - z'.2‖ with hu
  have hu0 : 0 ≤ u := norm_nonneg _
  set A := 24 * (L + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  refine le_min ?_ ?_
  · have a1 := hψb s hs (c.pathAt t s z)
    have a2 := hψb s hs (c.pathAt t s z')
    have := norm_sub_le (c.ψ (t + s) (c.pathAt t s z)) (c.ψ (t + s) (c.pathAt t s z'))
    linarith
  · refine (hψl s hs _ _).trans ?_
    have hz : ‖c.pathAt t s z - c.pathAt t s z'‖ ≤ (A + 2) * (r + u) := by
      rw [Prod.norm_def]
      have e1 : ‖(c.pathAt t s z - c.pathAt t s z').1‖ ≤ 3 * r := hsS
      have e2 : ‖(c.pathAt t s z - c.pathAt t s z').2‖ ≤ u + A * (r + u) := by
        have g1 := h2 s hs
        have : (c.pathAt t s z - c.pathAt t s z').2 = c.relVel t s z z' := rfl
        rw [this]
        have g2 : ‖c.relVel t s z z'‖ ≤ ‖c.relVel t s z z' - (z.2 - z'.2)‖ + u := by
          have := norm_le_norm_add_norm_sub' (c.relVel t s z z') (z.2 - z'.2)
          linarith
        have g3 : 8 * 3 * (L + 1) * l * (r + l * u) ≤ A * (r + u) := by
          have hlu : l * (r + l * u) ≤ r + u := by
            have : 0 ≤ l * u := by positivity
            nlinarith
          calc 8 * 3 * (L + 1) * l * (r + l * u) = A * (l * (r + l * u)) := by rw [hA]; ring
            _ ≤ A * (r + u) := mul_le_mul_of_nonneg_left hlu hA0
        linarith
      refine max_le ?_ ?_ <;> nlinarith
    calc Λ * ‖c.pathAt t s z - c.pathAt t s z'‖ ≤ Λ * ((A + 2) * (r + u)) :=
          mul_le_mul_of_nonneg_left hz hΛ0
      _ = _ := by ring

/-- **Lipschitz dependence of the path on the initial point** (Gronwall through `visit_core`):
for a field `L`-Lipschitz on `[t, t + l]`, `L l ≤ 1/2`, `L l² ≤ 1/4`, and `s ∈ [0, l]`,
`|x_s(w) - x_s(w')| ≤ 2 (|x - x'| + l |v - v'|)` and
`|v_s(w) - v_s(w')| ≤ |v - v'| + (|x - x'| + l |v - v'|)` (rev4 `pathAt_sub_le_of_vel`). -/
theorem pathAt_sub_le_gen {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    {t l L : ℝ} (hL : 0 ≤ L) (hl0 : 0 ≤ l) (hLl : L * l ≤ 1 / 2) (hLl2 : L * l ^ 2 ≤ 1 / 4)
    (hLip : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ x y : Pos,
      ‖selfField c.ω c.f (t + s) x - selfField c.ω c.f (t + s) y‖ ≤ L * ‖x - y‖)
    (w w' : Phase) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) l) :
    ‖(c.pathAt t s w).1 - (c.pathAt t s w').1‖ ≤ 2 * (‖w.1 - w'.1‖ + l * ‖w.2 - w'.2‖) ∧
      ‖(c.pathAt t s w).2 - (c.pathAt t s w').2‖ ≤
        ‖w.2 - w'.2‖ + (‖w.1 - w'.1‖ + l * ‖w.2 - w'.2‖) := by
  have hRd : ∀ s, HasDerivAt (fun s => (c.pathAt t s w).1 - (c.pathAt t s w').1)
      ((c.pathAt t s w).2 - (c.pathAt t s w').2) s := fun s =>
    (AvgCtx.pathAt_hasDerivAt_char hchar t _ s).1.sub (AvgCtx.pathAt_hasDerivAt_char hchar t _ s).1
  have hWd : ∀ s, HasDerivAt (fun s => (c.pathAt t s w).2 - (c.pathAt t s w').2)
      (selfField c.ω c.f (t + s) (c.pathAt t s w).1 -
        selfField c.ω c.f (t + s) (c.pathAt t s w').1) s := fun s =>
    (AvgCtx.pathAt_hasDerivAt_char hchar t _ s).2.sub (AvgCtx.pathAt_hasDerivAt_char hchar t _ s).2
  have hD : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖selfField c.ω c.f (t + s) (c.pathAt t s w).1 -
        selfField c.ω c.f (t + s) (c.pathAt t s w').1‖ ≤
      L * ‖(c.pathAt t s w).1 - (c.pathAt t s w').1‖ := fun s hs => hLip s hs _ _
  obtain ⟨m, hm1, hm2, hm3, -⟩ := visit_core _ _ _ L l hL hl0 hLl2 hRd hWd hD
  have h0 : ∀ w : Phase, c.pathAt t 0 w = w := fun w => AvgCtx.pathAt_zero hchar t w
  simp only [h0] at hm2 hm3
  set a := ‖w.1 - w'.1‖ with ha
  set b := ‖w.2 - w'.2‖ with hb
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  refine ⟨(hm1 s hs).trans hm2, ?_⟩
  have g1 := hm3 s hs
  have g2 := norm_le_norm_add_norm_sub' ((c.pathAt t s w).2 - (c.pathAt t s w').2) (w.2 - w'.2)
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm1 0 ⟨le_rfl, hl0⟩)
  have g3 : L * l * m ≤ a + l * b := by
    have : L * l * m ≤ L * l * (2 * (a + l * b)) := mul_le_mul_of_nonneg_left hm2 (by positivity)
    have h4 : 0 ≤ a + l * b := by positivity
    nlinarith
  linarith

/-- Continuity in `s` of the path along characteristics. -/
theorem capAux_continuous_path {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    (t : ℝ) (w : Phase) : Continuous fun s => c.pathAt t s w := by
  rw [continuous_iff_continuousAt]
  intro s
  have := HasDerivAt.comp_const_add t s (hchar.deriv t w (t + s))
  exact (by simpa [AvgCtx.pathAt] using this :
    HasDerivAt (fun s => c.pathAt t s w) _ s).continuousAt

/-- Interval integrability of `s ↦ (1 - s/l) h^Q_{t+s}(w_s, z'_s)` for continuous `Q` and `ψ`
continuous along the two paths. -/
theorem capAux_intervalIntegrable_hQ {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    {t l : ℝ} (hl0 : 0 ≤ l) {Q : Pos → Pos} (hQc : Continuous Q) {w z' : Phase}
    (hψw : ContinuousOn (fun s => c.ψ (t + s) (c.pathAt t s w)) (Set.Icc 0 l))
    (hψz : ContinuousOn (fun s => c.ψ (t + s) (c.pathAt t s z')) (Set.Icc 0 l)) :
    IntervalIntegrable
      (fun s => (1 - s / l) * hQ (c.ψ (t + s)) Q (c.pathAt t s w) (c.pathAt t s z')) volume 0 l := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hl0]
  have hR : Continuous fun s => (c.pathAt t s w).1 - (c.pathAt t s z').1 :=
    (continuous_fst.comp (capAux_continuous_path hchar t w)).sub
      (continuous_fst.comp (capAux_continuous_path hchar t z'))
  refine ContinuousOn.mul (by fun_prop) ?_
  exact (hψw.sub hψz).inner (hQc.comp hR).continuousOn

/-- **Core of the gradient clauses of `eq:cap`** (rev4 `caps_g_lip`, generic form): if the path of
`w` stays within `ρ` of that of `z` (within `ρ_x ≤ r` in position) on `[0, l]`, then
`|P^l_unc(w, z') - P^l_unc(z, z')| ≤ N⁻¹ (Λ ρ A_Q/r² + W L_Q ρ_x/r³) V`, `V` the visit time of
`|R_s| ≤ 3r` and `W` a bound of `|ψ(z_s) - ψ(z'_s)|` on these visits.  Split by `hQ_sub_first`;
both terms vanish off the visits since `|x_s(w) - x'_s| > 3r - ρ_x ≥ 2r` there. -/
theorem capsDiff_gen {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    {t l Λ AQ LQ r W ρ ρx : ℝ} {N : ℕ} (hN : 1 ≤ N) (hl0 : 0 < l) (hΛ0 : 0 ≤ Λ)
    (hψl : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ a b, ‖c.ψ (t + s) a - c.ψ (t + s) b‖ ≤ Λ * ‖a - b‖)
    (hψc : ∀ w, ContinuousOn (fun s => c.ψ (t + s) (c.pathAt t s w)) (Set.Icc 0 l))
    (hr0 : 0 < r) {Q : Pos → Pos} (hQc : Continuous Q) (hQb : ∀ x, ‖Q x‖ ≤ AQ / r ^ 2)
    (hQ0 : ∀ x, 2 * r < ‖x‖ → Q x = 0) (hLQ : 0 ≤ LQ)
    (hQl : ∀ x y, ‖Q x - Q y‖ ≤ LQ / r ^ 3 * ‖x - y‖)
    (z z' w : Phase) (hW0 : 0 ≤ W)
    (hW : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖c.relPos t s z z'‖ ≤ 3 * r →
      ‖c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z')‖ ≤ W)
    (hρx : ρx ≤ r)
    (hpx : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖(c.pathAt t s w).1 - (c.pathAt t s z).1‖ ≤ ρx)
    (hp : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖c.pathAt t s w - c.pathAt t s z‖ ≤ ρ) :
    |c.primPUncQ Q N l t w z' - c.primPUncQ Q N l t z z'| ≤
      (N : ℝ)⁻¹ * ((Λ * ρ * AQ / r ^ 2 + W * LQ * ρx / r ^ 3) * visitTimeR c (3 * r) l t z z') := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set S : Set ℝ := {s : ℝ | ‖c.relPos t s z z'‖ ≤ 3 * r} with hS
  have hSm : MeasurableSet S :=
    (isClosed_le (capAux_continuous_relPos hchar t z z').norm continuous_const).measurableSet
  set M := Λ * ρ * AQ / r ^ 2 + W * LQ * ρx / r ^ 3 with hM
  set hw : ℝ → ℝ := fun s => hQ (c.ψ (t + s)) Q (c.pathAt t s w) (c.pathAt t s z') with hhw
  set hz : ℝ → ℝ := fun s => hQ (c.ψ (t + s)) Q (c.pathAt t s z) (c.pathAt t s z') with hhz
  have iw := capAux_intervalIntegrable_hQ hchar hl0.le hQc (hψc w) (hψc z')
  have iz := capAux_intervalIntegrable_hQ hchar hl0.le hQc (hψc z) (hψc z')
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) l,
      ‖(1 - s / l) * hw s - (1 - s / l) * hz s‖ ≤ S.indicator (fun _ => M) s := by
    intro s hs
    have hcoef : |1 - s / l| ≤ 1 := by
      rw [abs_le]
      have : s / l ≤ 1 := (div_le_one hl0).2 hs.2
      have : 0 ≤ s / l := div_nonneg hs.1 hl0.le
      constructor <;> linarith
    rw [← mul_sub, norm_mul, Real.norm_eq_abs]
    by_cases hsS : s ∈ S
    · rw [Set.indicator_of_mem hsS]
      have e := hQ_sub_first (c.ψ (t + s)) Q (c.pathAt t s w) (c.pathAt t s z) (c.pathAt t s z')
      have h1 : |inner ℝ (c.ψ (t + s) (c.pathAt t s w) - c.ψ (t + s) (c.pathAt t s z))
          (Q ((c.pathAt t s w).1 - (c.pathAt t s z').1))| ≤ Λ * ρ * AQ / r ^ 2 := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        have a1 : ‖c.ψ (t + s) (c.pathAt t s w) - c.ψ (t + s) (c.pathAt t s z)‖ ≤ Λ * ρ :=
          (hψl s hs _ _).trans (mul_le_mul_of_nonneg_left (hp s hs) hΛ0)
        calc _ ≤ Λ * ρ * (AQ / r ^ 2) := mul_le_mul a1 (hQb _) (norm_nonneg _)
              ((norm_nonneg _).trans a1)
          _ = _ := by ring
      have h2 : |inner ℝ (c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z'))
          (Q ((c.pathAt t s w).1 - (c.pathAt t s z').1) -
            Q ((c.pathAt t s z).1 - (c.pathAt t s z').1))| ≤ W * LQ * ρx / r ^ 3 := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        have a2 := hW s hs hsS
        have a3 : ‖Q ((c.pathAt t s w).1 - (c.pathAt t s z').1) -
            Q ((c.pathAt t s z).1 - (c.pathAt t s z').1)‖ ≤ LQ / r ^ 3 * ρx := by
          refine (hQl _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rw [sub_sub_sub_cancel_right]
          exact hpx s hs
        calc _ ≤ W * (LQ / r ^ 3 * ρx) := mul_le_mul a2 a3 (norm_nonneg _) hW0
          _ = _ := by ring
      have hdiff : |hw s - hz s| ≤ M := by
        show |hQ _ _ _ _ - hQ _ _ _ _| ≤ M
        rw [e]
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      calc |1 - s / l| * |hw s - hz s| ≤ 1 * M :=
            mul_le_mul hcoef hdiff (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    · rw [Set.indicator_of_notMem hsS]
      have hfar : 3 * r < ‖c.relPos t s z z'‖ := not_le.1 hsS
      have hz0 : Q ((c.pathAt t s z).1 - (c.pathAt t s z').1) = 0 := hQ0 _ (by
        show 2 * r < ‖c.relPos t s z z'‖; linarith)
      have hw0 : Q ((c.pathAt t s w).1 - (c.pathAt t s z').1) = 0 := hQ0 _ (by
        have h1 : ‖c.relPos t s z z'‖ ≤ ‖(c.pathAt t s w).1 - (c.pathAt t s z').1‖ +
            ‖(c.pathAt t s w).1 - (c.pathAt t s z).1‖ := by
          have := norm_sub_le ((c.pathAt t s w).1 - (c.pathAt t s z').1)
            ((c.pathAt t s w).1 - (c.pathAt t s z).1)
          have e : (c.pathAt t s w).1 - (c.pathAt t s z').1 -
              ((c.pathAt t s w).1 - (c.pathAt t s z).1) = c.relPos t s z z' := by
            simp only [AvgCtx.relPos]; abel
          rw [e] at this
          linarith [norm_sub_rev ((c.pathAt t s w).1 - (c.pathAt t s z').1)
            ((c.pathAt t s w).1 - (c.pathAt t s z).1)]
        have := hpx s hs
        linarith)
      have : hw s - hz s = 0 := by
        simp only [hhw, hhz, hQ, hz0, hw0, inner_zero_right, sub_zero]
      rw [this, norm_zero, mul_zero]
  have hmain := norm_intervalIntegral_le_indicator hl0 S hSm
    (fun s => (1 - s / l) * hw s - (1 - s / l) * hz s) hpt
  have e1 : c.primPUncQ Q N l t w z' - c.primPUncQ Q N l t z z' =
      (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, ((1 - s / l) * hw s - (1 - s / l) * hz s) := by
    unfold AvgCtx.primPUncQ
    rw [intervalIntegral.integral_sub iw iz, mul_sub]
  rw [e1, abs_mul, abs_of_pos (inv_pos.2 hNpos)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hNpos.le)
  rw [← Real.norm_eq_abs]
  exact hmain

/-! ### Gradient clauses -/

/-- `W V ≤ 2 Λ (A + 2)² r` for `W ≤ Λ (A + 2)(r + u)`, `V ≤ l ≤ 1` and `V ≤ A r/u` for `u ≥ r`
(split `u < r`, `u ≥ r`). -/
theorem capGrad_WV {Λ A r u l V W : ℝ} (hΛ : 0 ≤ Λ) (hA : 0 ≤ A) (hr : 0 < r)
    (hl1 : l ≤ 1) (hV0 : 0 ≤ V) (hVl : V ≤ l)
    (hVu : r ≤ u → V ≤ A * r / u) (hW2 : W ≤ Λ * (A + 2) * (r + u)) :
    W * V ≤ 2 * Λ * (A + 2) ^ 2 * r := by
  have hAA : 0 ≤ Λ * (A + 2) := by positivity
  rcases lt_or_ge u r with h | h
  · have h1 : W ≤ 2 * Λ * (A + 2) * r := by nlinarith
    have hV1 : V ≤ 1 := hVl.trans hl1
    have h2 : 0 ≤ 2 * Λ * (A + 2) * r := by positivity
    calc W * V ≤ (2 * Λ * (A + 2) * r) * 1 := by
          rcases le_or_gt 0 W with hW | hW
          · exact mul_le_mul h1 hV1 hV0 h2
          · nlinarith
      _ ≤ 2 * Λ * (A + 2) ^ 2 * r := by
        have : (A + 2) ≤ (A + 2) ^ 2 := by nlinarith
        have : 0 ≤ Λ * r := by positivity
        nlinarith
  · have hu0 : 0 < u := hr.trans_le h
    have hv := hVu h
    have hvu : V * u ≤ A * r := by rw [le_div_iff₀ hu0] at hv; exact hv
    have h1 : W ≤ 2 * Λ * (A + 2) * u := by nlinarith
    calc W * V ≤ 2 * Λ * (A + 2) * u * V := mul_le_mul_of_nonneg_right h1 hV0
      _ = 2 * Λ * (A + 2) * (V * u) := by ring
      _ ≤ 2 * Λ * (A + 2) * (A * r) := mul_le_mul_of_nonneg_left hvu (by positivity)
      _ ≤ 2 * Λ * (A + 2) ^ 2 * r := by
        have : 0 ≤ Λ * (A + 2) * r := by positivity
        nlinarith

/-- Final arithmetic of the gradient clauses of `eq:cap`: from
`X ≤ N⁻¹ 2 (Λ A_Q/r² + W L_Q/r³) V` and `Y ≤ N⁻¹ 2 (Λ A_Q/r² + W L_Q l/r³) V`,
`X + l⁻¹ Y ≤ 16 (A+2)² (A_Q + L_Q) Λ/(N r²)`, with the gain `⟨u⟩⁻¹` when `r ≤ 2l`. -/
theorem capGrad_arith {N Λ AQ LQ r l u U V W A X Y : ℝ} (hN : 0 < N) (hΛ : 0 ≤ Λ)
    (hAQ : 0 ≤ AQ) (hLQ : 0 ≤ LQ) (hA : 0 ≤ A) (hr0 : 0 < r) (hr1 : r ≤ 1) (hl0 : 0 < l)
    (hl1 : l ≤ 1) (hU1 : 1 ≤ U) (hU2 : u ≤ 1 → U ≤ 2) (hUu : 1 ≤ u → U ≤ 2 * u)
    (hV0 : 0 ≤ V) (hVl : V ≤ l) (hVu : r ≤ u → V ≤ A * r / u) (hW0 : 0 ≤ W) (hW1 : W ≤ 2 * Λ)
    (hW2 : W ≤ Λ * (A + 2) * (r + u))
    (hX : X ≤ N⁻¹ * (2 * (Λ * AQ / r ^ 2 + W * LQ / r ^ 3) * V))
    (hY : Y ≤ N⁻¹ * (2 * (Λ * AQ / r ^ 2 + W * LQ * l / r ^ 3) * V)) :
    (X + l⁻¹ * Y ≤ 16 * (A + 2) ^ 2 * (AQ + LQ) * Λ / (N * r ^ 2)) ∧
    (r ≤ 2 * l → X + l⁻¹ * Y ≤ 16 * (A + 2) ^ 2 * (AQ + LQ) * Λ / (N * r ^ 2 * U)) := by
  have hWV := capGrad_WV hΛ hA hr0 hl1 hV0 hVl hVu hW2
  have hVl' : V / l ≤ 1 := div_le_one_of_le₀ hVl hl0.le
  have hVl0 : 0 ≤ V / l := div_nonneg hV0 hl0.le
  set Num := 2 * (Λ * AQ * r * V + W * V * LQ) + 2 * (Λ * AQ * r * (V / l) + W * V * LQ)
    with hNum
  have hsum : X + l⁻¹ * Y ≤ Num / (N * r ^ 3) := by
    have e1 : N⁻¹ * (2 * (Λ * AQ / r ^ 2 + W * LQ / r ^ 3) * V) =
        2 * (Λ * AQ * r * V + W * V * LQ) / (N * r ^ 3) := by
      field_simp
    have e2 : l⁻¹ * (N⁻¹ * (2 * (Λ * AQ / r ^ 2 + W * LQ * l / r ^ 3) * V)) =
        2 * (Λ * AQ * r * (V / l) + W * V * LQ) / (N * r ^ 3) := by
      field_simp
    have hl' : 0 ≤ l⁻¹ := inv_nonneg.2 hl0.le
    calc X + l⁻¹ * Y ≤ N⁻¹ * (2 * (Λ * AQ / r ^ 2 + W * LQ / r ^ 3) * V) +
          l⁻¹ * (N⁻¹ * (2 * (Λ * AQ / r ^ 2 + W * LQ * l / r ^ 3) * V)) :=
          add_le_add hX (mul_le_mul_of_nonneg_left hY hl')
      _ = Num / (N * r ^ 3) := by rw [e1, e2, ← add_div]
  have hNum0 : 0 ≤ Num := by positivity
  have hG : 0 ≤ 16 * (A + 2) ^ 2 * (AQ + LQ) * Λ := by positivity
  have hA2 : 4 ≤ (A + 2) ^ 2 := by nlinarith
  -- the bound without gain, with constant `8 (A+2)² (A_Q + L_Q) Λ`
  have hNumA : Num ≤ 8 * (A + 2) ^ 2 * (AQ + LQ) * Λ * r := by
    have a1 : Λ * AQ * r * V ≤ Λ * AQ * r := by
      have : 0 ≤ Λ * AQ * r := by positivity
      nlinarith
    have a2 : Λ * AQ * r * (V / l) ≤ Λ * AQ * r := by
      have : 0 ≤ Λ * AQ * r := by positivity
      nlinarith
    have a3 : W * V * LQ ≤ 2 * Λ * (A + 2) ^ 2 * r * LQ := mul_le_mul_of_nonneg_right hWV hLQ
    have a4 : 0 ≤ Λ * AQ * r := by positivity
    have a5 : 0 ≤ Λ * LQ * r := by positivity
    nlinarith
  have hr3 : ∀ G : ℝ, G * r / (N * r ^ 3) = G / (N * r ^ 2) := fun G => by
    field_simp
  have part1 : X + l⁻¹ * Y ≤ 8 * (A + 2) ^ 2 * (AQ + LQ) * Λ / (N * r ^ 2) := by
    refine hsum.trans ?_
    rw [← hr3]
    exact div_le_div_of_nonneg_right hNumA (by positivity)
  refine ⟨part1.trans (div_le_div_of_nonneg_right (by nlinarith) (by positivity)), fun hrl => ?_⟩
  rcases le_or_gt u 1 with hu1 | hu1
  · refine part1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 : 0 ≤ 8 * (A + 2) ^ 2 * (AQ + LQ) * Λ * (N * r ^ 2) := by positivity
    calc 8 * (A + 2) ^ 2 * (AQ + LQ) * Λ * (N * r ^ 2 * U) =
          (8 * (A + 2) ^ 2 * (AQ + LQ) * Λ * (N * r ^ 2)) * U := by ring
      _ ≤ (8 * (A + 2) ^ 2 * (AQ + LQ) * Λ * (N * r ^ 2)) * 2 :=
          mul_le_mul_of_nonneg_left (hU2 hu1) h8
      _ = _ := by ring
  · have hu' : 0 < u := by linarith
    have hv := hVu (by linarith)
    have hvu : V * u ≤ A * r := by rw [le_div_iff₀ hu'] at hv; exact hv
    have hW1' : W * V * u ≤ 2 * Λ * (A * r) := by
      calc W * V * u = W * (V * u) := by ring
        _ ≤ 2 * Λ * (A * r) := mul_le_mul hW1 hvu (by positivity) (by positivity)
    have hvlu : V / l * u ≤ 2 * A := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hl0]
      nlinarith
    have hNumu : Num * u ≤ (6 * A * AQ + 8 * A * LQ) * Λ * r := by
      have b1 : Λ * AQ * r * V * u ≤ Λ * AQ * r * (A * r) := by
        have : Λ * AQ * r * V * u = Λ * AQ * r * (V * u) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hvu (by positivity)
      have b1' : Λ * AQ * r * (A * r) ≤ Λ * AQ * A * r := by
        have : 0 ≤ Λ * AQ * A * r := by positivity
        nlinarith
      have b2 : Λ * AQ * r * (V / l) * u ≤ Λ * AQ * r * (2 * A) := by
        have : Λ * AQ * r * (V / l) * u = Λ * AQ * r * (V / l * u) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hvlu (by positivity)
      have b3 : W * V * LQ * u ≤ 2 * Λ * (A * r) * LQ := by
        have : W * V * LQ * u = W * V * u * LQ := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hW1' hLQ
      have : Num * u = 2 * (Λ * AQ * r * V * u + W * V * LQ * u) +
          2 * (Λ * AQ * r * (V / l) * u + W * V * LQ * u) := by rw [hNum]; ring
      rw [this]; linarith
    have hNumU : Num * U ≤ 16 * (A + 2) ^ 2 * (AQ + LQ) * Λ * r := by
      have c1 : Num * U ≤ Num * (2 * u) := mul_le_mul_of_nonneg_left (hUu hu1.le) hNum0
      have c2 : (6 * A * AQ + 8 * A * LQ) * Λ * r * 2 ≤ 16 * (A + 2) ^ 2 * (AQ + LQ) * Λ * r := by
        have hAA : A ≤ (A + 2) ^ 2 := by
          have h0 : 0 ≤ A ^ 2 + 3 * A + 4 := by positivity
          have h1 : (A + 2) ^ 2 = A ^ 2 + 4 * A + 4 := by ring
          linarith
        have : 0 ≤ Λ * r := by positivity
        have d1 : 12 * A * AQ ≤ 16 * (A + 2) ^ 2 * AQ := by
          have := mul_le_mul_of_nonneg_right hAA (show 0 ≤ 16 * AQ by positivity)
          have h2 : 0 ≤ A * AQ := by positivity
          linarith
        have d2 : 16 * A * LQ ≤ 16 * (A + 2) ^ 2 * LQ := by
          have := mul_le_mul_of_nonneg_right hAA (show 0 ≤ 16 * LQ by positivity)
          linarith
        have d1' := mul_le_mul_of_nonneg_right d1 this
        have d2' := mul_le_mul_of_nonneg_right d2 this
        linarith
      linarith
    refine hsum.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hNr : 0 ≤ N * r ^ 2 := by positivity
    calc Num * (N * r ^ 2 * U) = (Num * U) * (N * r ^ 2) := by ring
      _ ≤ (16 * (A + 2) ^ 2 * (AQ + LQ) * Λ * r) * (N * r ^ 2) :=
          mul_le_mul_of_nonneg_right hNumU hNr
      _ = _ := by ring

/-- **Gradient clauses of `eq:cap`, generic form** (rev4 `caps_g_lip`):
`|∇_x P^l_unc| + l⁻¹ |∇_v P^l_unc| ≤ 16 (A+2)² (A_Q + L_Q) Λ/(N r²)`, `A = 24 (L+1)`, with the gain
`⟨u⟩⁻¹` when `r ≤ 2l`.  The gradients are bounded by local Lipschitz constants
(`norm_gradient_le_of_lip`): moving `x` (resp. `v`) by `d < r/2` moves the path by `2d` (resp. `2d`,
and the position by `2ld`, `pathAt_sub_le_gen`), and `capsDiff_gen` bounds the change of `P^l_unc`
by the visit time `V` of `|R_s| ≤ 3r` (`visitTimeR_bounds`) and the visit bound `W` of `ψ`
(`capAux_psi_visit`); then `capGrad_arith`. -/
theorem capGrad_gen {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    {t l L Λ AQ LQ r : ℝ} {N : ℕ} (hN : 1 ≤ N) (hL : 0 ≤ L) (hl0 : 0 < l)
    (hk : (L + 1) * 3 * l ≤ 1 / 32)
    (hLip : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ x y : Pos,
      ‖selfField c.ω c.f (t + s) x - selfField c.ω c.f (t + s) y‖ ≤ L * ‖x - y‖)
    (hΛ0 : 0 ≤ Λ) (hψb : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ w, ‖c.ψ (t + s) w‖ ≤ Λ)
    (hψl : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ a b, ‖c.ψ (t + s) a - c.ψ (t + s) b‖ ≤ Λ * ‖a - b‖)
    (hψc : ∀ w, ContinuousOn (fun s => c.ψ (t + s) (c.pathAt t s w)) (Set.Icc 0 l))
    (hr0 : 0 < r) (hr1 : r ≤ 1) {Q : Pos → Pos} (hQc : Continuous Q) (hAQ : 0 ≤ AQ)
    (hQb : ∀ x, ‖Q x‖ ≤ AQ / r ^ 2) (hQ0 : ∀ x, 2 * r < ‖x‖ → Q x = 0) (hLQ : 0 ≤ LQ)
    (hQl : ∀ x y, ‖Q x - Q y‖ ≤ LQ / r ^ 3 * ‖x - y‖) (z z' : Phase) :
    (‖gradX (c.primPUncQ Q N l t) z z'‖ + l⁻¹ * ‖gradV (c.primPUncQ Q N l t) z z'‖ ≤
      16 * (24 * (L + 1) + 2) ^ 2 * (AQ + LQ) * Λ / (N * r ^ 2)) ∧
    (r ≤ 2 * l →
      ‖gradX (c.primPUncQ Q N l t) z z'‖ + l⁻¹ * ‖gradV (c.primPUncQ Q N l t) z z'‖ ≤
        16 * (24 * (L + 1) + 2) ^ 2 * (AQ + LQ) * Λ / (N * r ^ 2 * angleBr (z.2 - z'.2))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hl1 : l ≤ 1 := by nlinarith
  have hLl : L * l ≤ 1 / 2 := by nlinarith
  have hLl2 : L * l ^ 2 ≤ 1 / 4 := by
    have : L * l ^ 2 = (L * l) * l := by ring
    rw [this]
    have : 0 ≤ L * l := by positivity
    nlinarith
  set u := ‖z.2 - z'.2‖ with hu
  set A := 24 * (L + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  set V := visitTimeR c (3 * r) l t z z' with hV
  obtain ⟨hV0, hVl, hVu⟩ := visitTimeR_bounds hchar hL hl0 hk hLip hr0 z z'
  set W := min (2 * Λ) (Λ * (A + 2) * (r + u)) with hWdef
  have hW0 : 0 ≤ W := le_min (by positivity) (by positivity)
  have hW := fun s hs hsS => capAux_psi_visit hchar hL hl0 hk hLip hΛ0 hψb hψl hr0 z z' s hs hsS
  have hr2 : 0 < r / 2 := half_pos hr0
  -- the `x`-gradient
  have gX : ‖gradX (c.primPUncQ Q N l t) z z'‖ ≤
      (N : ℝ)⁻¹ * (2 * (Λ * AQ / r ^ 2 + W * LQ / r ^ 3) * V) := by
    apply norm_gradient_le_of_lip (by positivity)
    filter_upwards [Metric.ball_mem_nhds z.1 hr2] with x hx
    rw [mem_ball_iff_norm] at hx
    have hd0 : 0 ≤ ‖x - z.1‖ := norm_nonneg _
    have hp := fun s (hs : s ∈ Set.Icc (0 : ℝ) l) =>
      pathAt_sub_le_gen hchar hL hl0.le hLl hLl2 hLip (x, z.2) z hs
    have key := capsDiff_gen hchar hN hl0 hΛ0 hψl hψc hr0 hQc hQb hQ0 hLQ hQl z z' (x, z.2) hW0 hW
      (ρ := 2 * ‖x - z.1‖) (ρx := 2 * ‖x - z.1‖) (by linarith)
      (fun s hs => by simpa using (hp s hs).1)
      (fun s hs => by
        rw [norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub]
        have h1 := (hp s hs).1
        have h2 := (hp s hs).2
        simp only [sub_self, norm_zero, mul_zero, add_zero, zero_add] at h1 h2
        exact ⟨h1, by linarith⟩)
    rw [Real.norm_eq_abs]
    refine key.trans (le_of_eq ?_)
    ring
  -- the `v`-gradient
  have gV : ‖gradV (c.primPUncQ Q N l t) z z'‖ ≤
      (N : ℝ)⁻¹ * (2 * (Λ * AQ / r ^ 2 + W * LQ * l / r ^ 3) * V) := by
    apply norm_gradient_le_of_lip (by positivity)
    filter_upwards [Metric.ball_mem_nhds z.2 hr2] with v hv
    rw [mem_ball_iff_norm] at hv
    have hd0 : 0 ≤ ‖v - z.2‖ := norm_nonneg _
    have hp := fun s (hs : s ∈ Set.Icc (0 : ℝ) l) =>
      pathAt_sub_le_gen hchar hL hl0.le hLl hLl2 hLip (z.1, v) z hs
    have hld : l * ‖v - z.2‖ ≤ ‖v - z.2‖ := mul_le_of_le_one_left hd0 hl1
    have key := capsDiff_gen hchar hN hl0 hΛ0 hψl hψc hr0 hQc hQb hQ0 hLQ hQl z z' (z.1, v) hW0 hW
      (ρ := 2 * ‖v - z.2‖) (ρx := 2 * (l * ‖v - z.2‖)) (by linarith)
      (fun s hs => by simpa using (hp s hs).1)
      (fun s hs => by
        rw [norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub]
        have h1 := (hp s hs).1
        have h2 := (hp s hs).2
        simp only [sub_self, norm_zero, zero_add] at h1 h2
        exact ⟨by linarith, by linarith⟩)
    rw [Real.norm_eq_abs]
    refine key.trans (le_of_eq ?_)
    ring
  have hU1 := one_le_angleBr (z.2 - z'.2)
  exact capGrad_arith hNpos hΛ0 hAQ hLQ hA0 hr0 hr1 hl0 hl1 hU1 (fun h => angleBr_le_two h)
    (fun h => angleBr_le_two_mul h) hV0 hVl hVu hW0 (min_le_left _ _) (min_le_right _ _) gX gV

/-- For one environment: `ψ_s` is differentiable, bounded and Lipschitz with one constant `B₁`, for
all `s ∈ (-1, T+1)` (`capEnv_facts` with `σ = 1`). -/
theorem PairEnv.psi_facts {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ s ∈ Set.Ioo (-1 : ℝ) (T + 1), Differentiable ℝ (e.ψ s) ∧
      (∀ z, ‖e.ψ s z‖ ≤ B₁) ∧ (∀ z z', ‖e.ψ s z - e.ψ s z'‖ ≤ B₁ * dist z z') ∧
      ∀ z, ‖fderiv ℝ (e.ψ s) z‖ ≤ B₁ := by
  obtain ⟨_, _, -, -, Cs, hEnv⟩ := capEnv_facts hD
  obtain ⟨-, -, -, -, -, -, hψb, hψd, -⟩ := hEnv f φ N Kε ob hS
  subst he
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hT := hD.T_pos
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  refine ⟨Cs 1 * (N : ℝ) ^ (1 : ℝ),
    (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hψb 1 one_pos 0 h0 0), fun s hs => ?_⟩
  have hs' := Set.Ioo_subset_Icc_self hs
  have hd : Differentiable ℝ (e.ψ s) := fun z => by
    have hpair : DifferentiableAt ℝ (fun y : Phase => (s, y)) z := by fun_prop
    exact (hψd s hs z).comp z hpair
  have hfd : ∀ z, ‖fderiv ℝ (e.ψ s) z‖ ≤ Cs 1 * (N : ℝ) ^ (1 : ℝ) := fun z =>
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hψb 1 one_pos s hs' z)
  refine ⟨hd, fun z => (le_add_of_nonneg_right (norm_nonneg _)).trans (hψb 1 one_pos s hs' z),
    fun z z' => ?_, hfd⟩
  rw [dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := e.ψ s) (s := Set.univ)
    (fun x _ => hd x) (fun x _ => hfd x) convex_univ (Set.mem_univ z') (Set.mem_univ z)

end CoulombCutoff
