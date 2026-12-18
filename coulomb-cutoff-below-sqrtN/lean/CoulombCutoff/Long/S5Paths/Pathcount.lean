module

public import CoulombCutoff.Long.S5Paths.Partner

/-!
# rev3 §5.3: counting encounters (`eq:pathcount`, node B.5.7)

Realises `eq:pathcount` (rev3 L1688-1696, "we claim"): for each `i, J, l` the number of distinct `j`
coming within `l` of `i` at relative speed in `[U, 2U]` during `J` is at most
`L^{-δ} N l U H η`, for the global scales (`J = [0,T]`, `H = 1`, dyadic `U ∈ [L^{-4.73}, R]`) and the
local scales (`R ≤ U ≤ N²`, `H = R/min(U,1)`).  The shell bound `C/(N l U)` converts it into an
impulse `≤ C L^{-δ} H η`; summing over `J` and dyadic scales gives `O(L^{-δ} η log² N) = o(η)`.
Deduction from `eq:partner` (B.5.8): net of cardinality `exp(O(L^θ log N))` at precision `H ξ`,
`eq:pathtube` with radius `C(l + Hξ)`, binomial tails (L1720-1750).

Lean form: `PathProb`, up to the stops, for every scale (`IsPathScale`), every `i` and every
`l ∈ [ε, b]`, counted by `encounterCountLong` (distinct `j`, D14).
Differs from the paper: the count is over `[a, min(a + L_J, ts)]` (the part reached before the stops,
L1693-1694); the printed "for each `i, J, l`" is read for `l ∈ [ε, b]`.  Justification: the claim is
used only through the shell bound `C/(N l U)` on the dyadic shells of radius `l ∈ [ε, b]`
("dyadic shells up to `b`, including the ball at `ε`", L1635: `G` vanishes beyond `b`, and the
ball of radius `ε` is the shell `l = ε`), and its proof divides by `N l U H η` using `ε ≤ l ≤ b`
(the terms `b/η` and `1/l ≤ 1/ε = N η²`, L1737-1745).  For `l → 0` the printed bound
`L^{-δ} N l U H η` tends to `0` while a single encounter at distance below `l` is likely, so the
statement for all `l > 0` is false; for large `l` (`l ≳ L^{δ} η`, `U ≥ 1`) the expected count
`N H U min(U³,1) l²` (`eq:pathtube`) exceeds the linear bound.

Main declarations: `PathCountStatement`, `pathcount_of_partner`, `pathcount_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `f_in dz` is a probability measure for a datum of `eq:data` (as `nearAux_isProb`,
`ProofPathsAux.lean`, which is downstream of this file). -/
theorem pathcount_isProb {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) :
    IsProbabilityMeasure (initialMeasure fin) := by
  refine ⟨?_⟩
  unfold initialMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hD.integrable
      (Filter.Eventually.of_forall fun z => hD.nonneg z), hD.integral_eq_one]
  simp

/-- **`eq:pathcount`** (rev3 L1688-1696; B.5.7); see the module docstring. -/
def PathCountStatement : Prop :=
  PathProb fun N pd _ _ Δ _ ts Z₀ =>
    ∃ U H a LJ : ℝ, IsPathScale (rangeOf pd.β) N pd.T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
    ∃ l : ℝ, cutoffScale pd.β N ≤ l ∧ l ≤ (rangeOf pd.β).bsc N ∧
      lScale N ^ (-deltaPath) * N * l * U * H * etaScale pd.β N <
        (encounterCountLong pd.Φ Z₀ i a (min (a + LJ) ts) l U : ℝ)

/-! ### Decomposition of `pathcount_of_partner`

`eq:pathcount` is composed from `PartnerStatement` (the partners with large error, applied with a
comparison constant `C_c'`), a net statement `PathcountNetStatement` (the binomial estimate over a
net of representatives `e` of `e_i`, from `PathtubeStatement`) and a deterministic statement
`PathcountDetStatement` (the reduction of the encounters of `i` to these and the exponent
arithmetic `b_over_eta`, `pathcount_theta_term_std/ext`, `pathcount_M_term_std/ext`).
-/

open Classical in
/-- The labels `j ≠ i` within phase distance `C_c U` of `i` at the start `a` whose reference
position from the actual mark approaches that of `i` displaced by the path `e` within
`C_c (l + Hξ)` at some elapsed time of `[0, min(L_J, ts - a)]` (rev3 L1720-1735). -/
noncomputable def netPartners {N : ℕ} (pd : PathData N) (Z₀ : Config N) (Cc U H a LJ ts l : ℝ)
    (i : Fin N) (e : ℝ → Pos) : Finset (Fin N) :=
  (Finset.univ.erase i).filter (fun j =>
    phaseDist (pd.Φ a Z₀ i) (pd.Φ a Z₀ j) ≤ Cc * U ∧
    ∃ s ∈ Set.Icc (0 : ℝ) (min LJ (ts - a)),
      ‖refPos pd.φ a s (pd.Φ a Z₀ i) + e s - refPos pd.φ a s (pd.Φ a Z₀ j)‖ ≤
        Cc * (l + H * (rangeOf pd.β).xi pd.β N H U))

/-- The partner good event of `PartnerStatement` at a fixed scale and centre `i`: at most
`C ℳ log² N` possible partners (constant `C_c`) have `|e_j| > C_c H ξ` at some elapsed time. -/
def partnerGood {N : ℕ} (pd : PathData N) (Cc C ts : ℝ) (Z₀ : Config N) (U H a LJ : ℝ)
    (i : Fin N) : Prop :=
  open Classical in
  (((pd.partners Z₀ Cc U H a LJ i).filter (fun j =>
    ∃ s ∈ Set.Icc (0 : ℝ) (min LJ (ts - a)),
      Cc * H * (rangeOf pd.β).xi pd.β N H U < ‖pd.errPos Z₀ a s j‖)).card : ℝ) ≤
    C * (rangeOf pd.β).Mcal N H U * Real.log N ^ 2

/-- **The net estimate** (rev3 L1720-1750; B.5.7): for every `C_c' ≥ 1` there are constants `C₂`,
`C` such that, up to the stops, outside `initialLaw`-probability `C N^{-D}`, for every scale,
centre `i`, `l ∈ [ε, b]` and every `C_c' η`-Lipschitz path `e` with `e(0) = 0`, the number of
`netPartners` is at most `C₂ (N H U min(U³,1)(l + Hξ)² + ℳ)`. -/
def PathcountNetStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs Δ Cc₂ D : ℝ, 0 < B → 0 < Cs → 0 < Δ → 1 ≤ Cc₂ → 0 < D → ∃ C₂ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
          (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
            B Cs ts Z₀ ∧
          ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
          ∃ l : ℝ, cutoffScale β N ≤ l ∧ l ≤ (rangeOf β).bsc N ∧
          ∃ e : ℝ → Pos, e 0 = 0 ∧
            (∀ s s', ‖e s - e s'‖ ≤ Cc₂ * etaScale β N * |s - s'|) ∧
            C₂ * (N * H * U * min (U ^ 3) 1 * (l + H * (rangeOf β).xi β N H U) ^ 2 +
                (rangeOf β).Mcal N H U) <
              ((netPartners
                (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N)
                Z₀ Cc₂ U H a LJ ts l i e).card : ℝ)} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D))

/-- rev3 L1720-1750 (B.5.7), leaf (risk H).  Informal proof: the net of `exp(O(L^θ log N))`
representatives `e` of `e_i` at precision `Hξ` (sampling at step `cHξ/η`, `e(0) = 0`, Lipschitz
`C_c' η`); for a fixed representative and fixed `z_i` the marks `z_j` (`j ≠ i`) are independent
under the product law at `a` (global start; transfer of laws, `ℳ ≥ 𝒫`, at local starts) and
`PathtubeStatement` (`W = U`, radius `C(l + Hξ) ≤ C H U`, `b ≪ H U`) bounds the probability of
`j ∈ netPartners` by `p ≤ C H U min(U³,1)(l + Hξ)²`; the binomial tail
`P(Bin(N, p) ≥ 2 N p + ℳ') ≤ e^{-c ℳ'}` with `ℳ' = C₂ ℳ`, and the net size
`exp(O(L^θ log N)) ≤ e^{o(ℳ)}` (`theta_add_z_lt_std/ext`: `ℳ ≥ 𝒫 L^{-z_*}`), union over the
`O(N²)` starts and `N` centres and the dyadic `l`. -/
theorem pathcount_net (hpt : PathtubeStatement) : PathcountNetStatement := by
  sorry

/-- **The deterministic reduction of `eq:pathcount`** (rev3 L1720-1750; B.5.7): for the datum and
`B, C_s, Δ, C_c` there is `C_c' ≥ 1` such that for all constants `C₁, C₂` and `N ≥ N₀`: up to the
stops, if at most `C₁ ℳ log² N` possible partners (constant `C_c'`) have large error and every
`C_c' η`-Lipschitz path `e` has at most `C₂(N H U min(U³,1)(l + Hξ)² + ℳ)` `netPartners`, then the
encounters of `i` are at most `L^{-δ} N l U H η`. -/
def PathcountDetStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs Δ Cc : ℝ, 0 < B → 0 < Cs → 0 < Δ → 1 ≤ Cc →
  ∃ Cc₂ : ℝ, 1 ≤ Cc₂ ∧ ∀ C₁ C₂ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ Φ : ℝ → Config N → Config N,
    IsParticleFlow Kε Φ → ∀ Z₀ : Config N, ∀ ts ∈ Set.Icc (0 : ℝ) T,
    (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
      B Cs ts Z₀ →
    ∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ≤ ts → ∀ i : Fin N, ∀ l : ℝ,
      cutoffScale β N ≤ l → l ≤ (rangeOf β).bsc N →
    partnerGood (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N)
      Cc₂ C₁ ts Z₀ U H a LJ i →
    (∀ e : ℝ → Pos, e 0 = 0 → (∀ s s', ‖e s - e s'‖ ≤ Cc₂ * etaScale β N * |s - s'|) →
      ((netPartners
        (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N)
        Z₀ Cc₂ U H a LJ ts l i e).card : ℝ) ≤
        C₂ * (N * H * U * min (U ^ 3) 1 * (l + H * (rangeOf β).xi β N H U) ^ 2 +
          (rangeOf β).Mcal N H U)) →
    (encounterCountLong Φ Z₀ i a (min (a + LJ) ts) l U : ℝ) ≤
      lScale N ^ (-deltaPath) * N * l * U * H * etaScale β N

/-- rev3 L1720-1750 (B.5.7), leaf (risk H; deterministic).  Informal proof: a `j` met by `i`
within `l` at relative speed in `[U, 2U]` at an elapsed time `s ≤ min(L_J, ts - a)` is, by
stability from the start (`BeforeStop`: the marks stay within `C_s η` of the reference paths, the
reference flow is Lipschitz), a possible partner of `i` with constant `C_c'`
(`U/C_c' ≤ d(z_i, z_j) ≤ C_c' U`, reference approach `≤ C_c' Hη`).  Either its error
`|e_j(s)| > C_c' H ξ` (at most `C₁ ℳ log² N` such `j`) or
`|x_s(z_i) + e_i(s) - x_s(z_j)| ≤ l + |e_j| ≤ C_c'(l + Hξ)`, so `j ∈ netPartners` for the path
`e = e_i` (`e_i(0) = 0`, `|\dot e_i| ≤ C_c' η` by `BeforeStop`).  Hence the count is
`≤ C₁ ℳ log² N + C₂(N H U min(U³,1)(l + Hξ)² + ℳ)`, which is `≤ L^{-δ} N l U H η` for `N ≥ N₀`
by `b_over_eta` (`b ≪ η`, `Hξ ≲ l`-term), `pathcount_theta_term_std/ext`
(`N η³ H² min(U³,1) L^{-2θ} ≤ L^{-1.465}`, resp. `L^{-0.04}`), `pathcount_M_term_std/ext`
(`ℳ η/(U H) ≤ L^{-0.007}`, resp. `L^{-0.009} < L^{-δ}`) and `log² N = O(L^{δ'})`. -/
theorem pathcount_det : PathcountDetStatement := by
  sorry

open Classical in
/-- **`eq:pathcount` from `eq:partner`** (rev3 L1720-1750; B.5.7): net of the possible errors at
precision `Hξ` (size `exp(O(L^θ log N))`, `theta_add_z_lt_std/ext`), `eq:pathtube` with radius
`C(l + Hξ)` for each representative conditionally on `z_i`, binomial tails, the comparison of laws
at local starts, and the exponents `b_over_eta`, `pathcount_theta_term_std/ext`,
`pathcount_M_term_std/ext` (B.5.12).  Composed from `hp`, `pathcount_net hpt` and
`pathcount_det`. -/
theorem pathcount_of_partner (hp : PartnerStatement) (hpt : PathtubeStatement) :
    PathCountStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc D hB hCs hΔ hCc hDp
  obtain ⟨Cc₂, hCc₂, hdet⟩ := pathcount_det ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc hB hCs hΔ hCc
  obtain ⟨C₁, h1⟩ := hp ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc₂ D hB hCs hΔ hCc₂ hDp
  obtain ⟨C₂, C₃, h2⟩ := pathcount_net hpt ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc₂ D hB hCs hΔ
    hCc₂ hDp
  obtain ⟨N₀, hN₀⟩ := hdet C₁ C₂
  refine ⟨max C₁ 0 + max C₃ 0 + ((N₀ : ℝ) + 1) ^ D, ?_⟩
  intro f φ N Kε hsol Φ hΦ
  have hN2 : 2 ≤ N := hsol.two_le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNr : (0 : ℝ) < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hNpos _
  have hN0D : (0 : ℝ) ≤ ((N₀ : ℝ) + 1) ^ D := Real.rpow_nonneg (by positivity) _
  by_cases hN : N₀ ≤ N
  · have hA := h1 f φ N Kε hsol Φ hΦ
    have hE := h2 f φ N Kε hsol Φ hΦ
    have hA' := hA.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left C₁ (0 : ℝ)) hNr.le))
    have hE' := hE.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left C₃ (0 : ℝ)) hNr.le))
    set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩
      with hpd
    refine le_trans (measure_mono (t :=
      {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
        ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
          C₁ * (rangeOf β).Mcal N H U * Real.log N ^ 2 <
            (((pd.partners Z₀ Cc₂ U H a LJ i).filter (fun j =>
              ∃ s ∈ Set.Icc (0 : ℝ) (min LJ (ts - a)),
                Cc₂ * H * (rangeOf β).xi β N H U < ‖pd.errPos Z₀ a s j‖)).card : ℝ)} ∪
      {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
        ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
        ∃ l : ℝ, cutoffScale β N ≤ l ∧ l ≤ (rangeOf β).bsc N ∧
        ∃ e : ℝ → Pos, e 0 = 0 ∧
          (∀ s s', ‖e s - e s'‖ ≤ Cc₂ * etaScale β N * |s - s'|) ∧
          C₂ * (N * H * U * min (U ^ 3) 1 * (l + H * (rangeOf β).xi β N H U) ^ 2 +
              (rangeOf β).Mcal N H U) <
            ((netPartners pd Z₀ Cc₂ U H a LJ ts l i e).card : ℝ)}) ?_)
      ((measure_union_le _ _).trans ?_)
    · rintro Z₀ ⟨ts, hts, hbs, U, H, a, LJ, hsc, hat, i, l, hε, hb, hlt⟩
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hcon
      obtain ⟨hcA, hcE⟩ := hcon
      refine absurd hlt (not_lt.2 (hN₀ f φ N Kε hsol hN Φ hΦ Z₀ ts hts hbs U H a LJ hsc hat i l
        hε hb ?_ ?_))
      · exact not_lt.1 fun hno => hcA ⟨ts, hts, hbs, U, H, a, LJ, hsc, hat, i, hno⟩
      · intro e he0 hel
        by_contra hno
        exact hcE ⟨ts, hts, hbs, U, H, a, LJ, hsc, hat, i, l, hε, hb, e, he0, hel, not_le.1 hno⟩
    · refine (add_le_add hA' hE').trans ?_
      rw [← ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) hNr.le)
        (mul_nonneg (le_max_right _ _) hNr.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [le_max_right C₁ 0, le_max_right C₃ 0]
  · have : IsProbabilityMeasure (initialMeasure fin) := pathcount_isProb hP.datum
    have : IsProbabilityMeasure (initialLaw fin N) := by unfold initialLaw; infer_instance
    refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlt : (N : ℝ) ≤ (N₀ : ℝ) + 1 := by
      have : N < N₀ := not_le.1 hN
      have : (N : ℝ) ≤ N₀ := by exact_mod_cast this.le
      linarith
    have hge : 1 ≤ ((N₀ : ℝ) + 1) ^ D * (N : ℝ) ^ (-D) := by
      have h := Real.rpow_le_rpow hNpos.le hlt hDp.le
      have e : ((N₀ : ℝ) + 1) ^ D * (N : ℝ) ^ (-D) = ((N₀ : ℝ) + 1) ^ D / (N : ℝ) ^ D := by
        rw [Real.rpow_neg hNpos.le]; ring
      rw [e, le_div_iff₀ (Real.rpow_pos_of_pos hNpos _)]
      linarith
    nlinarith [le_max_right C₁ 0, le_max_right C₃ 0,
      mul_nonneg (le_max_right C₁ 0) hNr.le, mul_nonneg (le_max_right C₃ 0) hNr.le]

/-- rev3 `eq:pathcount` (L1688-1696; B.5.7): `pathcount_of_partner` applied to `partner_bound`
(B.5.8) and `pathtube_bound` (B.5.5). -/
theorem pathcount_bound : PathCountStatement :=
  pathcount_of_partner partner_bound pathtube_bound

end CoulombCutoff
