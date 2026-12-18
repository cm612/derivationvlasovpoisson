module

public import CoulombCutoff.Long.S5Paths.PathcountAux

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

open Classical in
/-- The `netPartners` of `i` lie in the tube count of the marks `Φ_a(Z₀)` at the start, on any
interval `[0, L_J']` containing `[0, min(L_J, ts - a)]`. -/
theorem netPartners_subset {N : ℕ} (pd : PathData N) (Z₀ : Config N) (Cc U H a LJ ts l : ℝ)
    (i : Fin N) (e : ℝ → Pos) {LJ' : ℝ} (hLJ' : min LJ (ts - a) ≤ LJ') :
    netPartners pd Z₀ Cc U H a LJ ts l i e ⊆ (Finset.univ.erase i).filter (fun j =>
      (pd.Φ a Z₀ i, pd.Φ a Z₀ j) ∈
        tubeRel pd.φ a LJ' e (Cc * U) (Cc * (l + H * (rangeOf pd.β).xi pd.β N H U))) := by
  intro j hj
  simp only [netPartners, Finset.mem_filter] at hj ⊢
  obtain ⟨hj1, hd, s, hs, hss⟩ := hj
  exact ⟨hj1, hd, s, ⟨hs.1, hs.2.trans hLJ'⟩, hss⟩

open Classical in
/-- rev3 L1720-1750 (B.5.7).  Route: the bad event is split by `IsPathScale`.  Global scales
(`a = 0`, `H = 1`, `L_J = T`, the `N` values `U = L^{-eSlow} 2^k`): the marks `Φ_0(Z₀) = Z₀` are
i.i.d. `f_in dz ≤ (1 + C_g) g_0 dz` (`midAux_initial_le`), and `net_start_bound` applies under
`initialLaw` directly.  Local scales: `net_start_bound` for the product law `μ_a^{⊗N}` on
`[0, min(H, T - a)]` (the counts are monotone in `L_J`), with `C₂ ≥ B + 1` and `ℳ ≥ 𝒫 ≥ p`
(`Pcal_le_Mcal_local`, `pLong_le_Pcal`) absorbing the transfer cost, then `eq:transfer` and the
union over the `O(N²)` starts (`initialLaw_scale_union`). -/
theorem pathcount_net (hpt : PathtubeStatement) : PathcountNetStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc₂ D hB hCs hΔ hCc₂ hD
  have hT := hP.T_pos
  have hCg := hP.moll_const.1
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨K₀, N₁, hKs⟩ := net_start_bound hP hpt hCc₂ hD
  set C₂ : ℝ := max K₀ (B + 1) with hC₂
  have hK₀C₂ : K₀ ≤ C₂ := le_max_left _ _
  have hBC₂ : B + 1 ≤ C₂ := le_max_right _ _
  set Q : ℝ := (⌈T / Δ⌉₊ : ℝ) + 1 with hQ
  set K : ℝ := 1 + 3 * Q * (Δ + 2) with hK
  have hQ0 : 0 ≤ Q := by positivity
  have hK0 : 0 ≤ K := by positivity
  set N₃ : ℕ := max N₁ 2 with hN₃
  refine ⟨C₂, K + 1 + (N₃ : ℝ) ^ D, ?_⟩
  intro f φ N Kε hS Φ hΦ
  have hN2 := hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNr : (0 : ℝ) < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hN0 _
  have hprobm : IsProbabilityMeasure (initialMeasure fin) := midAux_isProb hP.datum
  have hprob : IsProbabilityMeasure (initialLaw fin N) := by
    unfold initialLaw; infer_instance
  by_cases hsmall : N < N₃
  · refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (N : ℝ) ^ D ≤ (N₃ : ℝ) ^ D :=
      Real.rpow_le_rpow hN0.le (by exact_mod_cast hsmall.le) hD.le
    have h2 : (0 : ℝ) < (N : ℝ) ^ D := Real.rpow_pos_of_pos hN0 _
    rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv, le_div_iff₀ h2]
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg N₃) D]
  push Not at hsmall
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans hsmall
  set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩
    with hpd
  set ε := cutoffScale β N with hε
  set b := (rangeOf β).bsc N with hb
  set η := etaScale β N with hη
  -- the product-law event at a start, on `[0, LJ']`
  set Ev : ℝ → ℝ → ℝ → ℝ → Set (Config N) := fun U H a LJ' => {Z | ∃ i : Fin N, ∃ l : ℝ,
      ε ≤ l ∧ l ≤ b ∧ ∃ e : ℝ → Pos, e 0 = 0 ∧
      (∀ s s', ‖e s - e s'‖ ≤ Cc₂ * η * |s - s'|) ∧
      C₂ * (N * H * U * min (U ^ 3) 1 * (l + H * (rangeOf β).xi β N H U) ^ 2 +
          (rangeOf β).Mcal N H U) <
        (((Finset.univ.erase i).filter (fun j => (Z i, Z j) ∈ tubeRel φ a LJ' e (Cc₂ * U)
          (Cc₂ * (l + H * (rangeOf β).xi β N H U)))).card : ℝ)} with hEv
  -- local starts
  set S : ℝ → ℝ → ℝ → Set (Config N) := fun U H a =>
    {Z | (∃ LJ₀ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ₀) ∧
      Z ∈ Ev U H a (min H (T - a))} with hSdef
  have hglue := initialLaw_scale_union hP hS hΦ B Cs Δ hΔ S
    ((N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * pLong β κ N))) (fun U H a _ ha => by
      by_cases hex : ∃ LJ₀ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ₀
      swap
      · have : S U H a = ∅ := by
          ext Z; simp only [hSdef, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hex h.1
        rw [this, measure_empty]; exact zero_le
      obtain ⟨LJ₀, hl⟩ := hex
      obtain ⟨⟨k, hk⟩, -, hHdef, -, h0, hLH, -⟩ := id hl
      have hU0 : 0 < U := by
        rw [hk]
        have : 0 < (rangeOf β).Rsc N := Real.rpow_pos_of_pos (by
          have := one_lt_lScale hN2; linarith) _
        positivity
      have hH0 : 0 ≤ H := h0.trans hLH
      have hμ := vlasovMeasure_ref_isProb hP hS ha
      have hLJ'0 : 0 ≤ min H (T - a) := le_min hH0 (by linarith [ha.2])
      have hLJ'H : min H (T - a) ≤ max T 1 * H :=
        (min_le_left _ _).trans (le_mul_of_one_le_left hH0 (le_max_right _ _))
      have hLJ'T : a + min H (T - a) ≤ T := by have := min_le_right H (T - a); linarith
      have hb := hKs C₂ hK₀C₂ f φ N Kε hS hN₁ Δ U H a LJ₀ (Or.inr hl) ha (min H (T - a)) hLJ'0
        hLJ'H hLJ'T (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a) hμ
        (fun S' => le_mul_of_one_le_left (by positivity)
          (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)))
      refine (measure_mono (fun Z hZ => hZ.2 : S U H a ⊆ Ev U H a (min H (T - a)))).trans
        (hb.trans (ENNReal.ofReal_le_ofReal ?_))
      have hM4 := Pcal_le_Mcal_local (β := β) hN2 hU0 hHdef
      have hpP := pLong_le_Pcal hP.β_mem hP.κ_mem hN2
      have hp0 : 0 ≤ pLong β κ N := by
        unfold pLong; exact Real.rpow_nonneg (by have := one_lt_lScale hN2; linarith) _
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have : B * pLong β κ N ≤ (C₂ - 1 / 2) * (rangeOf β).Mcal N H U := by
        have h1 : pLong β κ N ≤ (rangeOf β).Mcal N H U := hpP.trans hM4
        have h2 : B ≤ C₂ - 1 / 2 := by linarith
        exact mul_le_mul h2 h1 hp0 (by linarith)
      linarith)
  have hloc : initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
      ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ Φ a Z₀ ∈ S U H a} ≤
      ENNReal.ofReal (K * (N : ℝ) ^ (-D)) := by
    refine hglue.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard := scaleFamily_card_le (rangeOf β) N T Δ
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hcard' : ((scaleFamily (rangeOf β) N T Δ).card : ℝ) ≤ K * (N : ℝ) ^ 2 := by
      have h1 : (⌈Δ * N⌉₊ : ℝ) + 1 ≤ (Δ + 2) * N := by
        have := Nat.ceil_lt_add_one (show 0 ≤ Δ * (N : ℝ) by positivity)
        nlinarith
      have h2 : ((scaleFamily (rangeOf β) N T Δ).card : ℝ) ≤
          N + 3 * N * ((⌈T / Δ⌉₊ + 1) * (⌈Δ * N⌉₊ + 1)) := by exact_mod_cast hcard
      refine h2.trans ?_
      have h3 : (N : ℝ) * ((⌈T / Δ⌉₊ + 1) * (⌈Δ * N⌉₊ + 1)) ≤ N * (Q * ((Δ + 2) * N)) := by
        gcongr
      have h4 : (N : ℝ) ≤ N ^ 2 := by nlinarith
      nlinarith [mul_nonneg hN0.le hQ0]
    have hpw : (N : ℝ) ^ (-(D + 2)) = (N : ℝ) ^ (-D) * ((N : ℝ) ^ 2)⁻¹ := by
      rw [show -(D + 2) = -D + -(2 : ℝ) by ring, Real.rpow_add hN0,
        Real.rpow_neg hN0.le (2 : ℝ), Real.rpow_two]
    have hee : Real.exp (B * pLong β κ N) * Real.exp (-(B * pLong β κ N)) = 1 := by
      rw [← Real.exp_add]; simp
    have hNN : (N : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹ = 1 := by field_simp
    calc ((scaleFamily (rangeOf β) N T Δ).card : ℝ) * (Real.exp (B * pLong β κ N) *
          ((N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * pLong β κ N))))
        ≤ (K * (N : ℝ) ^ 2) * (Real.exp (B * pLong β κ N) *
          ((N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * pLong β κ N)))) := by gcongr
      _ = K * (N : ℝ) ^ (-D) * ((N : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹) *
          (Real.exp (B * pLong β κ N) * Real.exp (-(B * pLong β κ N))) := by rw [hpw]; ring
      _ = K * (N : ℝ) ^ (-D) := by rw [hNN, hee]; ring
  -- global scales
  set G : ℕ → Set (Config N) := fun k =>
    {Z | lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k ≤ (rangeOf β).Rsc N ∧
      Z ∈ Ev (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) 1 0 T} with hG
  have hglob : initialLaw fin N (⋃ k ∈ Finset.range N, G k) ≤
      ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range N, initialLaw fin N (G k) ≤
        ENNReal.ofReal ((N : ℝ) ^ (-(D + 2))) := by
      intro k _
      by_cases hUR : lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k ≤ (rangeOf β).Rsc N
      swap
      · have : G k = ∅ := by
          ext Z; simp only [hG, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hUR h.1
        rw [this, measure_empty]; exact zero_le
      have hsc : IsPathScale (rangeOf β) N T Δ (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) 1 0 T :=
        Or.inl ⟨rfl, rfl, rfl, ⟨k, rfl⟩, hUR⟩
      have hb := hKs C₂ hK₀C₂ f φ N Kε hS hN₁ Δ _ 1 0 T hsc ⟨le_refl _, hT.le⟩ T hT.le
        (by rw [mul_one]; exact le_max_left _ _) (by linarith) (initialMeasure fin) hprobm
        (fun S' => midAux_initial_le hP.datum hP.moll_const (by omega) hS.char S')
      refine (measure_mono (fun Z hZ => hZ.2 :
        G k ⊆ Ev (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) 1 0 T)).trans ?_
      unfold initialLaw
      refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
      have hM0 : 0 ≤ (rangeOf β).Mcal N 1 (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) := by
        have := global_Mcal_ge (β := β) (T := T) hN2 rfl hUR
        exact le_trans (Real.rpow_nonneg (by have := one_lt_lScale hN2; linarith) _) this
      have h1 : Real.exp (-((C₂ - 1 / 2) *
          (rangeOf β).Mcal N 1 (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k))) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith)
      have h2 : (0 : ℝ) ≤ (N : ℝ) ^ (-(D + 2)) := by positivity
      nlinarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hN0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpw : (N : ℝ) * (N : ℝ) ^ (-(D + 2)) ≤ (N : ℝ) ^ (-D) := by
      rw [show -(D + 2) = -D + -(2 : ℝ) by ring, Real.rpow_add hN0,
        Real.rpow_neg hN0.le (2 : ℝ), Real.rpow_two]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      have : (N : ℝ) * ((N : ℝ) ^ (-D) * ((N : ℝ) ^ 2)⁻¹) = (N : ℝ) ^ (-D) * (N : ℝ)⁻¹ := by
        field_simp
      rw [this]
      exact mul_le_of_le_one_right hNr.le (inv_le_one_of_one_le₀ hN1)
    exact hpw
  -- the cover
  have hcover : {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
      ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
      ∃ l : ℝ, cutoffScale β N ≤ l ∧ l ≤ (rangeOf β).bsc N ∧
      ∃ e : ℝ → Pos, e 0 = 0 ∧
        (∀ s s', ‖e s - e s'‖ ≤ Cc₂ * etaScale β N * |s - s'|) ∧
        C₂ * (N * H * U * min (U ^ 3) 1 * (l + H * (rangeOf β).xi β N H U) ^ 2 +
            (rangeOf β).Mcal N H U) <
          ((netPartners pd Z₀ Cc₂ U H a LJ ts l i e).card : ℝ)} ⊆
      {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
        ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ Φ a Z₀ ∈ S U H a} ∪
      ⋃ k ∈ Finset.range N, G k := by
    rintro Z₀ ⟨ts, hts, hbs, U, H, a, LJ, hscale, hats, i, l, hεl, hlb, e, he0, hel, hlt⟩
    rcases hscale with hg | hl
    · obtain ⟨hH, ha, hLJ, ⟨k, hk⟩, hUR⟩ := hg
      subst hH ha hk
      right
      refine Set.mem_biUnion (Finset.mem_range.2 (global_index_lt hr hN2 hUR)) ⟨hUR, ?_⟩
      refine ⟨i, l, hεl, hlb, e, he0, hel, lt_of_lt_of_le hlt ?_⟩
      rw [Nat.cast_le]
      have hsub := netPartners_subset pd Z₀ Cc₂ (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) 1 0 LJ
        ts l i e (LJ' := T) (by rw [hLJ]; exact min_le_left _ _)
      rw [show pd.Φ 0 Z₀ = Z₀ from hΦ.zero Z₀] at hsub
      exact Finset.card_le_card hsub
    · left
      refine ⟨ts, hts, hbs, U, H, a, LJ, Or.inr hl, hats, ⟨LJ, hl⟩, i, l, hεl, hlb, e, he0, hel,
        lt_of_lt_of_le hlt ?_⟩
      rw [Nat.cast_le]
      obtain ⟨-, -, -, -, -, hLH, -⟩ := hl
      have hsub := netPartners_subset pd Z₀ Cc₂ U H a LJ ts l i e (LJ' := min H (T - a))
        (min_le_min hLH (by linarith [hts.2]))
      exact Finset.card_le_card hsub
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hloc hglob).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) hNr.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : (0 : ℝ) ≤ (N₃ : ℝ) ^ D * (N : ℝ) ^ (-D) := by positivity
  nlinarith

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

open Classical in
/-- rev3 L1720-1750 (B.5.7).  Route: with `L_p = max(Lip, 1)` the Lipschitz constant of the
reference flow (`pathAux_consts`), `C_st = (1 + 2L_p) C_s`, `C_e = C_st max(T,1)` and
`C_c' = max(8 L_p, 1 + 2 C_e, C_st)`.  Up to the stops every particle stays within `C_st η` of the
reference path from its actual mark at `a` (`pathcount_stab`), so the error `e_j` is
`C_st η`-Lipschitz with `e_j(0) = 0` (`pathcount_errPos_lip`) and `|e_j(s)| ≤ C_e H η` on
`[0, min(L_J, ts - a)]` (`L_J ≤ max(T,1) H`).  Let `j` meet `i` at the elapsed time `s` within `l`
at relative speed in `[U, 2U]`.  Since `4 C_st η ≤ U` and `2l ≤ U` (`pathcount_det_exp`,
`pathcount_net_exp`), `U/C_c' ≤ d(z_i, z_j) ≤ C_c' U` (`pathcount_encounter_dist`).  If
`l ≥ Hη`, then `|x_s(z_i) + e_i(s) - x_s(z_j)| ≤ l + |e_j(s)| ≤ (1 + C_e) l`, so `j` is a
`netPartner` of the path `e = e_i` clamped to `[0, min(L_J, ts - a)]` (`C_c' η`-Lipschitz,
`e(0) = 0`).  If `l < Hη`, then `|x_s(z_i) - x_s(z_j)| ≤ l + 2 C_e Hη ≤ C_c' Hη`, so `j` is a
possible partner; either `|e_j| > C_c' Hξ` somewhere (counted by `partnerGood`) or
`|e_j(s)| ≤ C_c' Hξ` and `j` is a `netPartner`.  The count is then at most
`C₁ ℳ log² N + C₂ (N H U min(U³,1)(l + Hξ)² + ℳ) ≤ L^{-δ} N l U H η` (`pathcount_det_exp`). -/
theorem pathcount_det : PathcountDetStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc hB hCs hΔ hCc
  obtain ⟨G, R, Lip, -, -, hLip0, hcon⟩ := pathAux_consts hP
  have hT := hP.T_pos
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  obtain ⟨Lp, hLp⟩ : ∃ Lp : ℝ, Lp = max Lip 1 := ⟨_, rfl⟩
  have hLp1 : 1 ≤ Lp := by rw [hLp]; exact le_max_right _ _
  have hLipLp : Lip ≤ Lp := by rw [hLp]; exact le_max_left _ _
  have hLp0 : 0 ≤ Lp := by linarith
  obtain ⟨Cst, hCst⟩ : ∃ Cst : ℝ, Cst = (1 + 2 * Lp) * Cs := ⟨_, rfl⟩
  have hCst0 : 0 ≤ Cst := by rw [hCst]; exact mul_nonneg (by linarith) hCs.le
  obtain ⟨Ce, hCe⟩ : ∃ Ce : ℝ, Ce = Cst * max T 1 := ⟨_, rfl⟩
  have hT1 : 0 ≤ max T 1 := le_trans zero_le_one (le_max_right _ _)
  have hCe0 : 0 ≤ Ce := by rw [hCe]; exact mul_nonneg hCst0 hT1
  obtain ⟨Cc₂, hCc₂⟩ : ∃ Cc₂ : ℝ, Cc₂ = max (8 * Lp) (max (1 + 2 * Ce) Cst) := ⟨_, rfl⟩
  have hC8 : 8 * Lp ≤ Cc₂ := by rw [hCc₂]; exact le_max_left _ _
  have hCe' : 1 + 2 * Ce ≤ Cc₂ := by
    rw [hCc₂]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hCst' : Cst ≤ Cc₂ := by rw [hCc₂]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hCc₂1 : 1 ≤ Cc₂ := by linarith
  refine ⟨Cc₂, hCc₂1, ?_⟩
  intro C₁ C₂
  obtain ⟨N₁, hN₁⟩ := pathcount_det_exp hP.β_mem C₁ C₂ (4 * Cst)
  obtain ⟨N₂, hN₂⟩ := pathcount_net_exp hP.β_mem
  refine ⟨max N₁ N₂, ?_⟩
  intro f φ N Kε hsol hN Φ hΦ Z₀ ts hts hbs U H a LJ hsc hat i l hεl hlb hpg hnet
  set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩
    with hpd
  have hN2 : 2 ≤ N := hsol.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨hKη, hexp⟩ := hN₁ N ((le_max_left _ _).trans hN) T Δ U H a LJ hsc
  obtain ⟨-, -, -, h2b, -⟩ := hN₂ N ((le_max_right _ _).trans hN) T Δ U H a LJ hsc
  obtain ⟨hH0, hH1, hU0, -⟩ := slow_path_exp hP.β_mem hN2 hsc
  obtain ⟨ha0, hLJ0, haLJ, hLJH⟩ := pathcount_scale_basic hsc hH0 hΔ hT
  obtain ⟨-, -, hLipφ⟩ := hcon f φ N Kε hsol
  have hLipφ' : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lp * ‖z - z'‖ := fun s hs t ht z z' =>
    (hLipφ s hs t ht z z').trans (mul_le_mul_of_nonneg_right hLipLp (norm_nonneg _))
  have hcomp : ∀ s t r z, φ s t (φ t r z) = φ s r z :=
    IsVlasovCharacteristic.comp hω hsol.sol hsol.char
  have hself : ∀ t z, φ t t z = z := hsol.char.self
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hε0 : 0 < cutoffScale β N := Real.rpow_pos_of_pos hN0 _
  have hη0 : 0 < etaScale β N := Real.rpow_pos_of_pos (mul_pos hN0 hε0) _
  have hl0 : 0 ≤ l := hε0.le.trans hεl
  have hξ0 : 0 ≤ (rangeOf β).xi β N H U := by
    unfold PathRange.xi; exact mul_nonneg hη0.le (Real.rpow_pos_of_pos hL0 _).le
  have hHξ0 : 0 ≤ H * (rangeOf β).xi β N H U := mul_nonneg hH0.le hξ0
  have h2l : 2 * l ≤ U := by
    have : H * U ≤ U := mul_le_of_le_one_left hU0.le hH1
    linarith
  have h4c : 4 * (Cst * etaScale β N) ≤ U := by linarith only [hKη]
  have htsT : ts ≤ T := hts.2
  have hstop : ∀ t ∈ Set.Icc (0 : ℝ) ts, ∀ j, phaseDist (Φ t Z₀ j) (φ t 0 (Z₀ j)) ≤
      Cs * etaScale β N := fun t ht j => (hbs t ht).2 j
  have hstab : ∀ t, a ≤ t → t ≤ ts → ∀ j, phaseDist (Φ t Z₀ j) (φ t a (Φ a Z₀ j)) ≤
      Cst * etaScale β N := by
    intro t hat' htt j
    have := pathcount_stab hLipφ' hLp0 hcomp hstop htsT ha0 hat' htt j
    rw [hCst, mul_assoc]; exact this
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = min LJ (ts - a) := ⟨_, rfl⟩
  have hσ : 0 ≤ σ := by rw [hσd]; exact le_min hLJ0 (by linarith)
  have hσLJ : σ ≤ LJ := by rw [hσd]; exact min_le_left _ _
  have hσts : σ ≤ ts - a := by rw [hσd]; exact min_le_right _ _
  -- the errors `e_j`
  have herrLip : ∀ j, ∀ s ∈ Set.Icc (0 : ℝ) σ, ∀ s' ∈ Set.Icc (0 : ℝ) σ,
      ‖((Φ (a + s) Z₀ j).1 - refPos φ a s (Φ a Z₀ j)) -
        ((Φ (a + s') Z₀ j).1 - refPos φ a s' (Φ a Z₀ j))‖ ≤ Cst * etaScale β N * |s - s'| :=
    fun j => pathcount_errPos_lip pd hΦ hsol.char Z₀ a σ _ j
      (fun s hs => hstab (a + s) (by linarith [hs.1]) (by linarith [hs.2]) j)
  have herr0 : ∀ j, (Φ (a + 0) Z₀ j).1 - refPos φ a 0 (Φ a Z₀ j) = 0 := by
    intro j; simp only [refPos, add_zero, hself, sub_self]
  have herrB : ∀ j, ∀ s ∈ Set.Icc (0 : ℝ) σ,
      ‖(Φ (a + s) Z₀ j).1 - refPos φ a s (Φ a Z₀ j)‖ ≤ Ce * H * etaScale β N := by
    intro j s hs
    have h1 := herrLip j s hs 0 ⟨le_rfl, hσ⟩
    rw [herr0, sub_zero, sub_zero, abs_of_nonneg hs.1] at h1
    have h2 : s ≤ max T 1 * H := hs.2.trans (hσLJ.trans hLJH)
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hCst0 hη0.le)
    calc _ ≤ Cst * etaScale β N * s := h1
      _ ≤ Cst * etaScale β N * (max T 1 * H) := h3
      _ = Ce * H * etaScale β N := by rw [hCe]; ring
  -- the path `e = e_i`, clamped to `[0, σ]`
  obtain ⟨e, he⟩ : ∃ e : ℝ → Pos, e = fun s =>
      (Φ (a + (Set.projIcc 0 σ hσ s : ℝ)) Z₀ i).1 -
        refPos φ a (Set.projIcc 0 σ hσ s : ℝ) (Φ a Z₀ i) := ⟨_, rfl⟩
  have heval : ∀ s ∈ Set.Icc (0 : ℝ) σ,
      e s = (Φ (a + s) Z₀ i).1 - refPos φ a s (Φ a Z₀ i) := by
    intro s hs; rw [he]; simp only [Set.projIcc_of_mem hσ hs]
  have he0 : e 0 = 0 := by rw [heval 0 ⟨le_rfl, hσ⟩, herr0]
  have hel : ∀ s s', ‖e s - e s'‖ ≤ Cc₂ * etaScale β N * |s - s'| := by
    intro s s'
    simp only [he]
    refine (herrLip i _ (Set.projIcc 0 σ hσ s).2 _ (Set.projIcc 0 σ hσ s').2).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCst' hη0.le)
      (Set.abs_projIcc_sub_projIcc hσ) (abs_nonneg _) (mul_nonneg (by linarith) hη0.le)
  -- the possible partners with large error
  obtain ⟨A, hAdef⟩ : ∃ A : Finset (Fin N), A = (pd.partners Z₀ Cc₂ U H a LJ i).filter (fun j =>
      ∃ s ∈ Set.Icc (0 : ℝ) (min LJ (ts - a)),
        Cc₂ * H * (rangeOf pd.β).xi pd.β N H U < ‖pd.errPos Z₀ a s j‖) := ⟨_, rfl⟩
  -- every encounter is counted
  have hsubset : (Finset.univ.erase i).filter (fun j => ∃ t ∈ Set.Icc a (min (a + LJ) ts),
      ‖(Φ t Z₀ i).1 - (Φ t Z₀ j).1‖ ≤ l ∧ ‖(Φ t Z₀ i).2 - (Φ t Z₀ j).2‖ ∈ Set.Icc U (2 * U)) ⊆
      A ∪ netPartners pd Z₀ Cc₂ U H a LJ ts l i e := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨hji, t, ht, hx, hv⟩ := hj
    have hji' : j ≠ i := (Finset.mem_erase.1 hji).1
    have hat' : a ≤ t := ht.1
    have htLJ : t ≤ a + LJ := ht.2.trans (min_le_left _ _)
    have htts : t ≤ ts := ht.2.trans (min_le_right _ _)
    have hsσ : t - a ∈ Set.Icc (0 : ℝ) σ :=
      ⟨by linarith, by rw [hσd]; exact le_min (by linarith) (by linarith)⟩
    have hsσ' : t - a ∈ Set.Icc (0 : ℝ) (min LJ (ts - a)) := by rw [← hσd]; exact hsσ
    have hta : a + (t - a) = t := by ring
    have hci := hstab t hat' htts i
    have hcj := hstab t hat' htts j
    obtain ⟨hd1, hd2⟩ := pathcount_encounter_dist hLipφ' hLp0 hcomp hself
      ⟨ha0, by linarith⟩ ⟨by linarith, by linarith⟩ hci hcj
    have hdZ : phaseDist (Φ t Z₀ i) (Φ t Z₀ j) =
        ‖(Φ t Z₀ i).1 - (Φ t Z₀ j).1‖ + ‖(Φ t Z₀ i).2 - (Φ t Z₀ j).2‖ := rfl
    have hdz0 : 0 ≤ phaseDist (Φ a Z₀ i) (Φ a Z₀ j) :=
      add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hUle : U ≤ phaseDist (Φ t Z₀ i) (Φ t Z₀ j) := by
      rw [hdZ]; linarith [hv.1, norm_nonneg ((Φ t Z₀ i).1 - (Φ t Z₀ j).1)]
    have hZle : phaseDist (Φ t Z₀ i) (Φ t Z₀ j) ≤ l + 2 * U := by
      rw [hdZ]; linarith [hv.2]
    -- the distance of the marks
    have hlow : U / Cc₂ ≤ phaseDist (Φ a Z₀ i) (Φ a Z₀ j) := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < Cc₂)]
      have := mul_le_mul_of_nonneg_right hC8 hdz0
      linarith
    have hup : phaseDist (Φ a Z₀ i) (Φ a Z₀ j) ≤ Cc₂ * U := by
      have h1 : 2 * (Cst * etaScale β N) + phaseDist (Φ t Z₀ i) (Φ t Z₀ j) ≤ 3 * U := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * Lp)
      have h3 := mul_le_mul_of_nonneg_right hC8 hU0.le
      have h4 := mul_nonneg hLp0 hU0.le
      linarith
    -- the reference positions
    have hei : e (t - a) = (Φ t Z₀ i).1 - refPos φ a (t - a) (Φ a Z₀ i) := by
      rw [heval _ hsσ, hta]
    have hej := herrB j (t - a) hsσ
    rw [hta] at hej
    have hei' := herrB i (t - a) hsσ
    rw [hta] at hei'
    have hnorm1 : ‖refPos φ a (t - a) (Φ a Z₀ i) + e (t - a) - refPos φ a (t - a) (Φ a Z₀ j)‖ ≤
        l + ‖(Φ t Z₀ j).1 - refPos φ a (t - a) (Φ a Z₀ j)‖ := by
      have hid : refPos φ a (t - a) (Φ a Z₀ i) + e (t - a) - refPos φ a (t - a) (Φ a Z₀ j) =
          ((Φ t Z₀ i).1 - (Φ t Z₀ j).1) + ((Φ t Z₀ j).1 - refPos φ a (t - a) (Φ a Z₀ j)) := by
        rw [hei]; abel
      rw [hid]
      exact (norm_add_le _ _).trans (by linarith)
    have hnorm2 : ‖refPos φ a (t - a) (Φ a Z₀ i) - refPos φ a (t - a) (Φ a Z₀ j)‖ ≤
        l + 2 * (Ce * H * etaScale β N) := by
      have hid : refPos φ a (t - a) (Φ a Z₀ i) - refPos φ a (t - a) (Φ a Z₀ j) =
          ((Φ t Z₀ i).1 - (Φ t Z₀ j).1) - ((Φ t Z₀ i).1 - refPos φ a (t - a) (Φ a Z₀ i)) +
            ((Φ t Z₀ j).1 - refPos φ a (t - a) (Φ a Z₀ j)) := by abel
      rw [hid]
      have h1 := norm_add_le (((Φ t Z₀ i).1 - (Φ t Z₀ j).1) -
        ((Φ t Z₀ i).1 - refPos φ a (t - a) (Φ a Z₀ i)))
        ((Φ t Z₀ j).1 - refPos φ a (t - a) (Φ a Z₀ j))
      have h2 := norm_sub_le ((Φ t Z₀ i).1 - (Φ t Z₀ j).1)
        ((Φ t Z₀ i).1 - refPos φ a (t - a) (Φ a Z₀ i))
      linarith
    rw [Finset.mem_union]
    by_cases hlη : H * etaScale β N ≤ l
    · -- large `l`: a `netPartner`
      right
      refine Finset.mem_filter.2 ⟨hji, hup, t - a, hsσ', ?_⟩
      show ‖refPos φ a (t - a) (Φ a Z₀ i) + e (t - a) - refPos φ a (t - a) (Φ a Z₀ j)‖ ≤
        Cc₂ * (l + H * (rangeOf β).xi β N H U)
      have h1 : Ce * H * etaScale β N ≤ Ce * l := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlη hCe0
      have h2 := mul_le_mul_of_nonneg_right hCe' hl0
      have h3 : 0 ≤ Cc₂ * (H * (rangeOf β).xi β N H U) := mul_nonneg (by linarith) hHξ0
      have h4 := mul_nonneg hCe0 hl0
      linarith
    · push Not at hlη
      by_cases hall : ∀ s ∈ Set.Icc (0 : ℝ) σ,
          ‖(Φ (a + s) Z₀ j).1 - refPos φ a s (Φ a Z₀ j)‖ ≤ Cc₂ * H * (rangeOf β).xi β N H U
      · -- small error: a `netPartner`
        right
        have hb := hall (t - a) hsσ
        rw [hta] at hb
        refine Finset.mem_filter.2 ⟨hji, hup, t - a, hsσ', ?_⟩
        show ‖refPos φ a (t - a) (Φ a Z₀ i) + e (t - a) - refPos φ a (t - a) (Φ a Z₀ j)‖ ≤
          Cc₂ * (l + H * (rangeOf β).xi β N H U)
        have h2 : l ≤ Cc₂ * l := le_mul_of_one_le_left hl0 hCc₂1
        linarith
      · -- large error: a possible partner counted by `partnerGood`
        left
        push Not at hall
        obtain ⟨s', hs', hlarge⟩ := hall
        rw [hAdef]
        have hs'' : s' ∈ Set.Icc (0 : ℝ) (min LJ (ts - a)) := by rw [← hσd]; exact hs'
        refine Finset.mem_filter.2 ⟨?_, s', hs'', ?_⟩
        · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hji', hlow, hup, t - a,
            ⟨hsσ.1, by linarith [hsσ.2]⟩, ?_⟩
          show ‖refPos φ a (t - a) (Φ a Z₀ i) - refPos φ a (t - a) (Φ a Z₀ j)‖ ≤
            Cc₂ * H * etaScale β N
          have h1 := mul_le_mul_of_nonneg_right hCe' (mul_nonneg hH0.le hη0.le)
          linarith
        · show Cc₂ * H * (rangeOf β).xi β N H U <
            ‖(Φ (a + s') Z₀ j).1 - refPos φ a s' (Φ a Z₀ j)‖
          exact hlarge
  -- the count
  have hcard : (encounterCountLong Φ Z₀ i a (min (a + LJ) ts) l U : ℝ) ≤
      (A.card : ℝ) + ((netPartners pd Z₀ Cc₂ U H a LJ ts l i e).card : ℝ) := by
    have h1 : encounterCountLong Φ Z₀ i a (min (a + LJ) ts) l U ≤
        (A ∪ netPartners pd Z₀ Cc₂ U H a LJ ts l i e).card := Finset.card_le_card hsubset
    have h2 := Finset.card_union_le A (netPartners pd Z₀ Cc₂ U H a LJ ts l i e)
    exact_mod_cast h1.trans h2
  have hA : (A.card : ℝ) ≤ C₁ * (rangeOf β).Mcal N H U * Real.log N ^ 2 := by
    rw [hAdef]; exact hpg
  have hBn := hnet e he0 hel
  have hM0 : 0 ≤ (rangeOf β).Mcal N H U := by
    unfold PathRange.Mcal PathRange.Pcal
    exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hL0 _).le (Real.rpow_pos_of_pos hL0 _).le)
      (le_trans zero_le_one (le_max_right _ _))
  have hX0 : 0 ≤ (N : ℝ) * H * U * min (U ^ 3) 1 * (l + H * (rangeOf β).xi β N H U) ^ 2 +
      (rangeOf β).Mcal N H U := by
    have h1 : 0 ≤ min (U ^ 3) 1 := le_min (pow_nonneg hU0.le 3) zero_le_one
    have h2 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hN0.le hH0.le) hU0.le) h1)
      (sq_nonneg (l + H * (rangeOf β).xi β N H U))
    linarith
  have hA' : C₁ * (rangeOf β).Mcal N H U * Real.log N ^ 2 ≤
      max C₁ 0 * (rangeOf β).Mcal N H U * Real.log N ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0) (sq_nonneg _)
  have hB' := mul_le_mul_of_nonneg_right (le_max_left C₂ 0) hX0
  have hfin := hexp l hεl hlb
  linarith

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
