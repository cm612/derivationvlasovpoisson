module

public import CoulombCutoff.Long.S7Fluct.Pairings
public import CoulombCutoff.Long.S7Fluct.BallCountAux
public import CoulombCutoff.Long.S1Intro.Vacuum
public import CoulombCutoff.Long.S4Pair.Assembly
public import CoulombCutoff.Long.S5Paths.ProofPaths

/-!
# Ball counting at the scale `R_*` (rev3 §7)

Realises the high-frequency preparation in the proof of Theorem 4 (rev3 L2282-2288; node B.7.5,
R3.7.5): put `R_* := (N/p²)^{1/4}`. Since `N R_*^{-6} ≪ 1` and `η R_* ≪ 1`, with probability
`1 - O_D(N^{-D})` any ball of radius `1/R_*` contains `O_D(1)` of the marks `S_t(Z_i(t))`,
simultaneously in time (by `eq:max`, inverse stability and the conditional binomial bound at time
zero).

Lean form: `rStar β κ N = (N/p²)^{1/4}`, `p = pLong β κ N`;
* `rStar_exponents`: the two printed exponent claims, `N R_*^{-6} ≤ L^{-c}` and `η R_* ≤ L^{-c}`
  (`≪` as in B.2.11: pure powers of `N`, constant `1`, `c > 0` depending on `β, κ`);
* `ball_count_bound`: for `D > 0` there are `C` with the `initialLaw`-outer measure of the set of
  `Z₀` for which some `t ∈ [0,T]` and some centre `c ∈ ℝ⁶` have more than `C` marks
  `S_t(Z_i(t)) = xShear (-t) (Z_i(t))` in the open Euclidean ball `{ζ : |ζ - c| < 1/R_*}`
  at most `C N^{-D}`.

Reading: the ball is the Euclidean ball of `ℝ⁶` (`phaseNormSq`), not the product-metric ball of
`Phase`; "`O_D(1)`" and the failure probability share the constant `C`; the hypotheses are those
of Theorem 1 (`LongData`, `LongSolution`, `K_ε` of the class `eq:core`, flow `Φ`), `N ≥ 2` (D6),
outer measure (D3).

Proof of `ball_count_bound`: `ball_count_of_main` from Theorem 1 (`eq:max`, via
`long_main_of_pieces`), the flow bounds `vp_bounds_long`, `crowd_transfer` and the time-zero leaf
`ball_count_initial` (`BallCountAux.lean`). Theorem 4 thus depends on Theorem 1, as in the paper.

Main declarations: `rStar`, `rStar_exponents`, `ball_count_of_main`, `ball_count_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `R_* = (N/p²)^{1/4}` (rev3 L2282; B.7.5). -/
noncomputable def rStar (β κ : ℝ) (N : ℕ) : ℝ := ((N : ℝ) / pLong β κ N ^ 2) ^ (1 / 4 : ℝ)

/-- `N R_*^{-6} ≪ 1` and `η R_* ≪ 1` (rev3 L2283, R3.7.5; B.7.5). -/
theorem rStar_exponents {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) * rStar β κ N ^ (-(6 : ℝ)) ≤ lScale N ^ (-c) ∧
      etaScale β N * rStar β κ N ≤ lScale N ^ (-c) := by
  obtain ⟨hβ1, hβ2⟩ := hβ
  obtain ⟨hκ1, hκ2⟩ := hκ
  -- bounds on the exponent `a`
  have ha_lo : (168 * β - 42) / 11 ≤ aExp β κ := by
    have : aStar β ≤ aZero β := le_max_left _ _
    have h2 : aStar β = (168 * β - 42) / 11 := by unfold aStar yExp; ring
    unfold aExp; linarith
  have ha_hi : aExp β κ ≤ 6 := by
    have : aZero β ≤ 11 / 2 := by
      unfold aZero aStar yExp
      refine max_le ?_ ?_ <;> linarith
    unfold aExp; linarith
  refine ⟨1 / 2, by norm_num, fun N hN => ?_⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hNp : (0 : ℝ) < N := by linarith
  have hp : pLong β κ N = (N : ℝ) ^ (aExp β κ / 42) := by
    unfold pLong lScale
    rw [← Real.rpow_mul hN0]; ring_nf
  have hR : rStar β κ N = (N : ℝ) ^ ((1 - aExp β κ / 21) / 4) := by
    unfold rStar
    rw [hp, ← Real.rpow_two, ← Real.rpow_mul hN0]
    have : (N : ℝ) / (N : ℝ) ^ (aExp β κ / 42 * 2) = (N : ℝ) ^ (1 - aExp β κ / 42 * 2) := by
      rw [Real.rpow_sub hNp, Real.rpow_one]
    rw [this, ← Real.rpow_mul hN0]
    congr 1; ring
  have hL : ∀ c : ℝ, lScale N ^ (-c) = (N : ℝ) ^ (-c / 42) := by
    intro c; unfold lScale; rw [← Real.rpow_mul hN0]; congr 1; ring
  have hη : etaScale β N = (N : ℝ) ^ (-((1 - β) / 2)) := by
    unfold etaScale cutoffScale
    have h1 : (N : ℝ) * (N : ℝ) ^ (-β) = (N : ℝ) ^ (1 - β) := by
      rw [sub_eq_add_neg, Real.rpow_add hNp, Real.rpow_one]
    rw [h1, ← Real.rpow_mul hN0]
    congr 1; ring
  rw [hR, hL]
  constructor
  · rw [← Real.rpow_mul hN0]
    have h1 : (N : ℝ) * (N : ℝ) ^ ((1 - aExp β κ / 21) / 4 * -6) =
        (N : ℝ) ^ (1 + (1 - aExp β κ / 21) / 4 * -6) := by
      rw [Real.rpow_add hNp, Real.rpow_one]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hN' (by linarith)
  · rw [hη, ← Real.rpow_add hNp]
    exact Real.rpow_le_rpow_of_exponent_le hN' (by linarith)

/-- **Ball counting from Theorem 1** (rev3 L2282-2288; B.7.5): the statement of `ball_count_bound`
for any proof of `LongMainStatement`. On the event of `eq:max`, for `N ≥ N₀` a crowded ball of radius
`1/R_*` of marks `S_t Z_i(t)` gives (`crowd_transfer`, `(1 + T) C η R_* ≤ L^{-c} ≤ 1`) a crowded
Euclidean ball of radius `3 max(C_φ, 1) (1 + T)/R_*` of initial points, excluded by
`ball_count_initial` (`N r⁶ ≲ N R_*^{-6} ≤ N^{-c/42}`); for `N < N₀` no ball holds more than `N₀`
marks. -/
theorem ball_count_of_main (hmain : LongMainStatement) :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ D : ℝ, 0 < D → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      initialLaw fin N {Z₀ | ∃ t ∈ Set.Icc (0 : ℝ) T, ∃ ζ : Phase,
        C < ((Finset.univ.filter (fun i : Fin N =>
          phaseNormSq (xShear (-t) (Φ t Z₀ i) - ζ) < (rStar β κ N)⁻¹ ^ 2)).card : ℝ)} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  intro ω T β c κ W n fin ϕ Cg hD C₀ D hDpos
  have hω := hD.sign
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  have hT := hD.time_pos
  have hβ := hD.beta_mem
  have hκ := hD.kappa_mem
  have hfin := hD.datum
  obtain ⟨C₁, hC₁⟩ := hmain ω hω T hT β hβ c hD.c_pos C₀ D 1 hDpos one_pos W n fin hfin
  obtain ⟨Cv, α, hCv⟩ := vp_bounds_long ω hω T hT W n fin hfin
  obtain ⟨c₀, hc₀, hRS⟩ := rStar_exponents hβ hκ
  set L : ℝ := max Cv 1 with hLdef
  have hL : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
  set K₁ : ℝ := 3 * L * (1 + T) with hK₁def
  have hK₁ : 0 < K₁ := by positivity
  obtain ⟨C₂, hC₂⟩ := BallCountAux.ball_count_initial W n fin hfin (K₁ ^ 6) (c₀ / 42) D (by positivity) hDpos
  set B : ℝ := (1 + T) * |C₁| + 1 with hBdef
  have hB : 1 ≤ B := by have := abs_nonneg C₁; nlinarith
  set N₀ : ℕ := ⌈B ^ (42 / c₀)⌉₊ with hN₀def
  refine ⟨max C₁ 0 + max C₂ 0 + N₀, fun f φ hS N hN Kε hK Φ hΦ => ?_⟩
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  have hC₂C : C₂ ≤ max C₁ 0 + max C₂ 0 + N₀ := by
    have := le_max_left C₂ 0; have := le_max_right C₁ 0
    have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
    linarith
  -- small `N`: no ball can hold more than `N₀` marks
  by_cases hsmall : N < N₀
  · refine le_trans (measure_mono (t := ∅) ?_) (by simp)
    rintro Z₀ ⟨t, ht, ζ, hlt⟩
    have hcard : ((Finset.univ.filter (fun i : Fin N =>
        phaseNormSq (xShear (-t) (Φ t Z₀ i) - ζ) < (rStar β κ N)⁻¹ ^ 2)).card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have : (N : ℝ) < N₀ := by exact_mod_cast hsmall
    have := le_max_right C₁ 0; have := le_max_right C₂ 0
    linarith
  push Not at hsmall
  -- large `N`: `(1 + T) |C₁| η ≤ 1/R_*`
  obtain ⟨hRS1, hRS2⟩ := hRS N (by omega)
  have hLN : lScale N ^ (-c₀) * B ≤ 1 := by
    have hNB : B ^ (42 / c₀) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hsmall)
    have h1 : B ≤ (N : ℝ) ^ (c₀ / 42) := by
      have := Real.rpow_le_rpow (by positivity) hNB (by positivity : 0 ≤ c₀ / 42)
      rwa [← Real.rpow_mul (by positivity), div_mul_div_cancel₀ (by positivity),
        div_self (by positivity), Real.rpow_one] at this
    have h2 : lScale N ^ (-c₀) = ((N : ℝ) ^ (c₀ / 42))⁻¹ := by
      unfold lScale
      rw [← Real.rpow_mul hNpos.le, ← Real.rpow_neg hNpos.le]; ring_nf
    rw [h2, inv_mul_le_iff₀ (by positivity), mul_one]; exact h1
  have hRs0 : 0 < rStar β κ N := by unfold rStar pLong lScale; positivity
  have heta : 0 ≤ etaScale β N := by unfold etaScale cutoffScale; positivity
  have hδ : ∀ t ∈ Set.Icc (0 : ℝ) T, (1 + |t|) * (C₁ * etaScale β N) ≤ (rStar β κ N)⁻¹ := by
    intro t ht
    rw [abs_of_nonneg ht.1]
    have h1 : (1 + t) * (C₁ * etaScale β N) ≤ (1 + T) * |C₁| * etaScale β N := by
      have := le_abs_self C₁
      have : (1 + t) ≤ 1 + T := by linarith [ht.2]
      have : C₁ * etaScale β N ≤ |C₁| * etaScale β N := mul_le_mul_of_nonneg_right (le_abs_self _) heta
      calc (1 + t) * (C₁ * etaScale β N) ≤ (1 + t) * (|C₁| * etaScale β N) :=
            mul_le_mul_of_nonneg_left this (by linarith [ht.1])
        _ ≤ (1 + T) * (|C₁| * etaScale β N) :=
            mul_le_mul_of_nonneg_right (by linarith [ht.2]) (by positivity)
        _ = _ := by ring
    refine h1.trans ?_
    have hX : (1 + T) * |C₁| * etaScale β N * rStar β κ N ≤ 1 := by
      have hc1 : 0 ≤ (1 + T) * |C₁| := by positivity
      calc (1 + T) * |C₁| * etaScale β N * rStar β κ N
          = (1 + T) * |C₁| * (etaScale β N * rStar β κ N) := by ring
        _ ≤ (1 + T) * |C₁| * lScale N ^ (-c₀) := mul_le_mul_of_nonneg_left hRS2 hc1
        _ ≤ B * lScale N ^ (-c₀) :=
            mul_le_mul_of_nonneg_right (by rw [hBdef]; linarith) (by unfold lScale; positivity)
        _ ≤ 1 := by rw [mul_comm]; exact hLN
    calc (1 + T) * |C₁| * etaScale β N
        = (1 + T) * |C₁| * etaScale β N * rStar β κ N * (rStar β κ N)⁻¹ := by
          field_simp
      _ ≤ 1 * (rStar β κ N)⁻¹ := mul_le_mul_of_nonneg_right hX (inv_nonneg.2 hRs0.le)
      _ = _ := one_mul _
  -- the radius at time zero
  set r : ℝ := K₁ * (rStar β κ N)⁻¹ with hrdef
  have hr : 0 < r := by positivity
  have hNr6 : (N : ℝ) * r ^ 6 ≤ K₁ ^ 6 * (N : ℝ) ^ (-(c₀ / 42)) := by
    have e1 : (N : ℝ) * r ^ 6 = K₁ ^ 6 * ((N : ℝ) * rStar β κ N ^ (-(6 : ℝ))) := by
      rw [hrdef, Real.rpow_neg hRs0.le]; norm_cast; ring
    have e2 : lScale N ^ (-c₀) = (N : ℝ) ^ (-(c₀ / 42)) := by
      unfold lScale; rw [← Real.rpow_mul hNpos.le]; ring_nf
    rw [e1, ← e2]
    exact mul_le_mul_of_nonneg_left hRS1 (by positivity)
  have hB2 := hC₂ N hN r hr hNr6
  obtain ⟨-, hB1, -⟩ := hC₁ f hS.solution hS.initial hS.dispersion φ hS.characteristic N hN Kε hK Φ hΦ
  have hB := hCv f hS.solution hS.initial φ hS.characteristic
  have hsub : {Z₀ | ∃ t ∈ Set.Icc (0 : ℝ) T, ∃ ζ : Phase,
        max C₁ 0 + max C₂ 0 + N₀ < ((Finset.univ.filter (fun i : Fin N =>
          phaseNormSq (xShear (-t) (Φ t Z₀ i) - ζ) < (rStar β κ N)⁻¹ ^ 2)).card : ℝ)} ⊆
      {Z₀ | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
              phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ C₁ * etaScale β N) ∧
            ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < jointDensity Φ fin t (Φ t Z₀) ∧
              0 < ∏ i, f t (Φ t Z₀ i) ∧
              |logRatio Φ f fin t Z₀| ≤ C₁ * (N : ℝ) ^ (alphaBeta β + 1))} ∪
      {Z₀ | ∃ ζ : Phase, C₂ < ((Finset.univ.filter (fun i : Fin N =>
          phaseNormSq (Z₀ i - ζ) < r ^ 2)).card : ℝ)} := by
    rintro Z₀ ⟨t, ht, ζ, hlt⟩
    by_cases hg : Z₀ ∈ {Z₀ | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
              phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ C₁ * etaScale β N) ∧
            ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < jointDensity Φ fin t (Φ t Z₀) ∧
              0 < ∏ i, f t (Φ t Z₀ i) ∧
              |logRatio Φ f fin t Z₀| ≤ C₁ * (N : ℝ) ^ (alphaBeta β + 1))}
    · exact Or.inl hg
    right
    simp only [Set.mem_ofPred_eq, not_not] at hg
    have hmax := hg.1
    have htT : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h0T : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith, by linarith⟩
    have hlip : ∀ a b, ‖φ 0 t a - φ 0 t b‖ ≤ L * ‖a - b‖ := fun a b =>
      (vacuum_flow_lipschitz hB h0T htT a b).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    refine ⟨φ 0 t (xShear t ζ), lt_of_le_of_lt hC₂C (lt_of_lt_of_le hlt ?_)⟩
    suffices hsubF : (Finset.univ.filter (fun i : Fin N =>
        phaseNormSq (xShear (-t) (Φ t Z₀ i) - ζ) < (rStar β κ N)⁻¹ ^ 2)) ⊆
        (Finset.univ.filter (fun i : Fin N =>
          phaseNormSq (Z₀ i - φ 0 t (xShear t ζ)) < r ^ 2)) by
      exact_mod_cast Finset.card_le_card hsubF
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hinv : φ 0 t (xShear t (xShear (-t) (φ t 0 (Z₀ i)))) = Z₀ i := by
      have e : xShear t (xShear (-t) (φ t 0 (Z₀ i))) = φ t 0 (Z₀ i) := by
        simp only [xShear, neg_smul]; ext <;> simp
      rw [e, IsVlasovCharacteristic.comp hω' hS.solution hS.characteristic,
        hS.characteristic.self]
    have hct := BallCountAux.crowd_transfer hL hlip hinv (hmax i t ht) (hδ t ht)
      (inv_nonneg.2 hRs0.le) hi
    refine lt_of_lt_of_le hct ?_
    rw [hrdef, hK₁def]
    have : 1 + |t| ≤ 1 + T := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
    have h0 : 0 ≤ 3 * L * (1 + |t|) * (rStar β κ N)⁻¹ := by positivity
    refine pow_le_pow_left₀ h0 ?_ 2
    have := inv_nonneg.2 hRs0.le
    have := hL.le
    calc 3 * L * (1 + |t|) * (rStar β κ N)⁻¹ ≤ 3 * L * (1 + T) * (rStar β κ N)⁻¹ := by gcongr
      _ = _ := rfl
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hB1 hB2).trans ?_
  have hx : 0 ≤ (N : ℝ) ^ (-D) := by positivity
  have h1 : C₁ * (N : ℝ) ^ (-D) ≤ max C₁ 0 * (N : ℝ) ^ (-D) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  have h2 : C₂ * (N : ℝ) ^ (-D) ≤ max C₂ 0 * (N : ℝ) ^ (-D) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  refine (add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (0 : ℝ) ≤ N₀ * (N : ℝ) ^ (-D) := by positivity
  nlinarith

/-- **Ball counting** (rev3 L2282-2288, R3.7.5; B.7.5): with probability `1 - O_D(N^{-D})` every
Euclidean ball of radius `1/R_*` contains at most `C` of the marks `S_t(Z_i(t))`, for all `t ∈ [0,T]`. -/
theorem ball_count_bound :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ D : ℝ, 0 < D → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      initialLaw fin N {Z₀ | ∃ t ∈ Set.Icc (0 : ℝ) T, ∃ ζ : Phase,
        C < ((Finset.univ.filter (fun i : Fin N =>
          phaseNormSq (xShear (-t) (Φ t Z₀ i) - ζ) < (rStar β κ N)⁻¹ ^ 2)).card : ℝ)} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D)) :=
  ball_count_of_main (long_main_of_pieces log_correction_of_pieces paths_of_section5)

end CoulombCutoff
