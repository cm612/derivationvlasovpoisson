module

public import CoulombCutoff.Long.S3Shift.RowsB
public import CoulombCutoff.Long.S3Shift.Defs
public import CoulombCutoff.Long.S3Shift.Projection
public import CoulombCutoff.Long.S3Shift.Bj
public import CoulombCutoff.Infra.Potential.LogLipschitz
public import CoulombCutoff.Short.S4Average.Caps
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Auxiliary lemmas for `eq:inverse` (rev3 §3.2, B.3.7)

Pieces of the proof of `velocityChange_exists` (rev3 L1000-1016, R3.3.7; node B.3.7):

* `dPair_ball_bound`, `dPair_ball_lipschitz`: on the ball `|ṽ - v| ≤ ε/(32 m)` (the paper's
  `c_1 ε/m` with `c_1 ≤ 1/32`), `|d_{ik}(Z̃)| ≲ B^+_{ik}(Z)` and `d_{ik}` is Lipschitz in the
  two velocities with constant `≲ (m/ε) B^+_{ik}(Z)` ("the reference positions move by at most
  `ε/4` for `|s| ≤ m` if `c_1` is small; hence the enlarged majorants at `Z` control those at
  `Z̃`", L1008-1011);
* `exists_unique_fixed_ball`: the Banach fixed point theorem on a closed sup-norm ball of
  velocity configurations (Mathlib `ContractingWith.fixedPoint`);
* `occupation_persist`: `eq:occ` persists, with the constant `C₂` multiplied by `729`, under a
  velocity change of size `≤ L^{-5}` (covering `B_{2r}` by `729` balls of radius `r`, L1016);
* `etaScale_le_lScale`: `η ≤ L^{-5}`;
* `relPos_disp`, `relPos_ball_disp`: `|x_{-s}(x, ṽ) - x_{-s}(x, v)| ≤ 2m |ṽ - v|` for `s ≤ m`
  (`AvgCtx.pathAt_fst_sub_le`, from `visit_core_two`);
* `cutoffKernel_local_lip`, `AvgCtx.shiftK_local_lip`: local Lipschitz bounds for `K_ε`, `K^m`.

Differs from the paper: the paper does not name the constants; here `c_1⁰ = 1/32` and the
enlargement constant of `eq:occ` is `K = 729`.

Main declarations: `dPair_ball_bound`, `dPair_ball_lipschitz`, `exists_unique_fixed_ball`,
`occupation_persist`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `η ≤ L^{-5}` for `β ≤ 14/25`, `N ≥ 1` (`η = L^{-21(1-β)}`). -/
theorem etaScale_le_lScale {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {N : ℕ}
    (hN : 1 ≤ N) : etaScale β N ≤ lScale N ^ (-5 : ℝ) := by
  obtain ⟨hx, hx1, -, -, hlη, -⟩ := largecost_logs β 0 hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hεp : 0 < cutoffScale β N := Real.rpow_pos_of_pos hNp _
  have hηp : 0 < etaScale β N := Real.rpow_pos_of_pos (mul_pos hNp hεp) _
  rw [← Real.log_le_log_iff hηp (Real.rpow_pos_of_pos hx _), hlη, Real.log_rpow hx]
  have h0 := Real.log_nonneg hx1
  have h1 : 0 ≤ 21 * (1 - β) - 5 := by linarith [hβ.2]
  nlinarith [mul_nonneg h1 h0]

/-- The grid `{(k - 4)/2 : k ∈ {0, …, 8}}³ ⊂ ℝ³` used to cover `B_2(0)` by unit balls. -/
noncomputable def occGrid : Finset Pos :=
  (Finset.univ : Finset (Fin 3 → Fin 9)).image
    (fun k => (WithLp.toLp 2 (fun j => (((k j : ℕ) : ℝ) - 4) / 2) : Pos))

/-- The grid has at most `9³ = 729` points. -/
theorem occGrid_card : occGrid.card ≤ 729 := by
  classical
  unfold occGrid
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_univ]

/-- Every point of the open ball `B_2(0)` is within distance `< 1` of a grid point. -/
theorem exists_occGrid {u : Pos} (hu : ‖u‖ < 2) : ∃ a ∈ occGrid, ‖u - a‖ < 1 := by
  have hc : ∀ j, |u.ofLp j| < 2 := fun j => by
    have := PiLp.norm_apply_le u j
    rw [Real.norm_eq_abs] at this
    linarith
  have hpos : ∀ j, 0 ≤ 2 * u.ofLp j + 9 / 2 := fun j => by
    have := (abs_lt.1 (hc j)).1; linarith
  have hlt : ∀ j, ⌊2 * u.ofLp j + 9 / 2⌋₊ < 9 := fun j => by
    rw [Nat.floor_lt (hpos j)]
    have := (abs_lt.1 (hc j)).2; push_cast; linarith
  set k : Fin 3 → Fin 9 := fun j => ⟨⌊2 * u.ofLp j + 9 / 2⌋₊, hlt j⟩ with hk
  set a : Pos := WithLp.toLp 2 (fun j => (((k j : ℕ) : ℝ) - 4) / 2) with ha
  refine ⟨a, Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩, ?_⟩
  have hcoord : ∀ j, ‖(u - a).ofLp j‖ ^ 2 ≤ 1 / 16 := fun j => by
    have hval : a.ofLp j = (((k j : ℕ) : ℝ) - 4) / 2 := rfl
    have e : ((k j : ℕ) : ℝ) = (⌊2 * u.ofLp j + 9 / 2⌋₊ : ℝ) := rfl
    rw [WithLp.ofLp_sub, Pi.sub_apply, hval, e, Real.norm_eq_abs, sq_abs]
    have h1 := Nat.floor_le (hpos j)
    have h2 := Nat.lt_floor_add_one (2 * u.ofLp j + 9 / 2)
    set F : ℝ := (⌊2 * u.ofLp j + 9 / 2⌋₊ : ℝ)
    have h3 : -(1 / 4 : ℝ) ≤ u.ofLp j - (F - 4) / 2 := by linarith
    have h4 : u.ofLp j - (F - 4) / 2 ≤ 1 / 4 := by linarith
    nlinarith
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos, Fin.sum_univ_three]
  have := hcoord 0; have := hcoord 1; have := hcoord 2
  linarith

/-- Covering step: a point of `B_{2r}(v)` lies in one of the balls `B_r(v + r a)`,
`a ∈ occGrid`. -/
theorem occ_cover {r : ℝ} (hr0 : 0 < r) {w v : Pos} (h : ‖w - v‖ < 2 * r) :
    ∃ a ∈ occGrid, ‖w - (v + r • a)‖ < r := by
  have hun : ‖r⁻¹ • (w - v)‖ < 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0, inv_mul_lt_iff₀ hr0]
    linarith
  obtain ⟨a, ha, hua⟩ := exists_occGrid hun
  refine ⟨a, ha, ?_⟩
  have e : w - (v + r • a) = r • (r⁻¹ • (w - v) - a) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]; abel
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
  calc r * ‖r⁻¹ • (w - v) - a‖ < r * 1 := mul_lt_mul_of_pos_left hua hr0
    _ = r := mul_one r

/-- **`eq:occ` persists** (rev3 L1016; B.3.7): a velocity change of size `≤ L^{-5}` keeping the
positions maps `OccupationCondition β C₁ C₂` into `OccupationCondition β C₁ (729 C₂)`.
Proof: `B_r(v) ∋ ṽ_i` gives `v_i ∈ B_{2r}(v)`, covered by the `729` balls `B_r(v + r a)`,
`a ∈ occGrid`, each counted by `eq:occ` at `Z` with the same `r`. -/
theorem occupation_persist {β C₁ C₂ : ℝ} {N : ℕ} {Z Zt : Config N}
    (h1 : ∀ i, (Zt i).1 = (Z i).1) (h2 : ∀ i, ‖(Zt i).2 - (Z i).2‖ ≤ lScale N ^ (-5 : ℝ))
    (hZ : OccupationCondition β C₁ C₂ Z) : OccupationCondition β C₁ (729 * C₂) Zt := by
  intro x v r hr1 hr2
  set X : ℝ := C₂ * (Real.log N + N * etaScale β N ^ 3 * r ^ 3) with hXdef
  have hX : 0 ≤ X := le_trans (Nat.cast_nonneg _) (hZ x v r hr1 hr2)
  let S : Finset (Fin N) := (Finset.univ : Finset (Fin N)).filter
    (fun i => ‖(Zt i).1 - x‖ < C₁ * etaScale β N ∧ ‖(Zt i).2 - v‖ < r)
  let T : Pos → Finset (Fin N) := fun a => (Finset.univ : Finset (Fin N)).filter
    (fun i => ‖(Z i).1 - x‖ < C₁ * etaScale β N ∧ ‖(Z i).2 - (v + r • a)‖ < r)
  show (S.card : ℝ) ≤ _
  by_cases hr0 : 0 < r
  · have hsub : S ⊆ occGrid.biUnion T := by
      intro i hi
      have hi' := (Finset.mem_filter.1 hi).2
      have hx := hi'.1
      have hv := hi'.2
      have hvi : ‖(Z i).2 - v‖ < 2 * r := by
        calc ‖(Z i).2 - v‖ = ‖((Z i).2 - (Zt i).2) + ((Zt i).2 - v)‖ := by congr 1; abel
          _ ≤ ‖(Z i).2 - (Zt i).2‖ + ‖(Zt i).2 - v‖ := norm_add_le _ _
          _ < r + r := by
            rw [norm_sub_rev]
            exact add_lt_add_of_le_of_lt ((h2 i).trans hr1) hv
          _ = 2 * r := by ring
      have hc := occ_cover hr0 hvi
      rw [Finset.mem_biUnion]
      refine hc.imp fun a ha => ⟨ha.1, ?_⟩
      have hx' : ‖(Z i).1 - x‖ < C₁ * etaScale β N := by
        have e : ‖(Z i).1 - x‖ = ‖(Zt i).1 - x‖ := by rw [h1 i]
        exact e.trans_lt hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx', ha.2⟩
    have hT' : ∀ a, ((T a).card : ℝ) ≤ X := fun a => hZ x (v + r • a) r hr1 hr2
    calc (S.card : ℝ) ≤ ((occGrid.biUnion T).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ a ∈ occGrid, ((T a).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ occGrid, X := Finset.sum_le_sum fun a _ => hT' a
      _ = occGrid.card * X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 729 * X := by
          have : (occGrid.card : ℝ) ≤ 729 := by exact_mod_cast occGrid_card
          exact mul_le_mul_of_nonneg_right this hX
      _ = 729 * C₂ * (Real.log N + N * etaScale β N ^ 3 * r ^ 3) := by rw [hXdef]; ring
  · have hS0 : S = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun i _ h => ?_
      exact hr0 ((norm_nonneg _).trans_lt h.2)
    rw [hS0, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ 729 * X := by positivity
    linarith [show 729 * X = 729 * C₂ * (Real.log N + N * etaScale β N ^ 3 * r ^ 3) by
      rw [hXdef]; ring]

/-- **Banach fixed point on a closed sup-norm ball** of velocity configurations (B.3.7): a map
of the ball `max_i |V_i - v₀_i| ≤ r` into itself which is `q`-Lipschitz for the sup distance,
`q < 1`, has a unique fixed point in the ball (Mathlib `ContractingWith.fixedPoint`). -/
theorem exists_unique_fixed_ball {N : ℕ} (v₀ : Fin N → Pos) {r q : ℝ} (hr : 0 ≤ r)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (F : (Fin N → Pos) → (Fin N → Pos))
    (hmaps : ∀ V : Fin N → Pos, (∀ i, ‖V i - v₀ i‖ ≤ r) → ∀ i, ‖F V i - v₀ i‖ ≤ r)
    (hlip : ∀ V V' : Fin N → Pos, (∀ i, ‖V i - v₀ i‖ ≤ r) → (∀ i, ‖V' i - v₀ i‖ ≤ r) →
      ∀ i, ‖F V i - F V' i‖ ≤ q * dist V V') :
    ∃! V : Fin N → Pos, (∀ i, ‖V i - v₀ i‖ ≤ r) ∧ F V = V := by
  set s : Set (Fin N → Pos) := Metric.closedBall v₀ r with hs
  have hmem : ∀ V, V ∈ s ↔ ∀ i, ‖V i - v₀ i‖ ≤ r := fun V => by
    rw [hs, Metric.mem_closedBall, dist_pi_le_iff hr]
    simp only [dist_eq_norm]
  have : IsClosed s := Metric.isClosed_closedBall
  have : CompleteSpace s := IsClosed.completeSpace_coe
  have : Nonempty s := ⟨⟨v₀, (hmem v₀).2 fun i => by simp [hr]⟩⟩
  let G : s → s := fun V => ⟨F V, (hmem _).2 (hmaps V ((hmem V).1 V.2))⟩
  have hG : ContractingWith (Real.toNNReal q) G := by
    refine ⟨Real.toNNReal_lt_one.2 hq1, LipschitzWith.of_dist_le_mul fun V V' => ?_⟩
    rw [Real.coe_toNNReal q hq0, Subtype.dist_eq, Subtype.dist_eq]
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    rw [dist_eq_norm]
    exact hlip V V' ((hmem V).1 V.2) ((hmem V').1 V'.2) i
  set V₀ := ContractingWith.fixedPoint G hG with hV₀
  have hfix : G V₀ = V₀ := ContractingWith.fixedPoint_isFixedPt hG
  refine ⟨V₀.1, ⟨(hmem _).1 V₀.2, congrArg Subtype.val hfix⟩, ?_⟩
  rintro V ⟨hV, hFV⟩
  have hVs : V ∈ s := (hmem V).2 hV
  have hfix' : Function.IsFixedPt G ⟨V, hVs⟩ := Subtype.ext hFV
  have := ContractingWith.fixedPoint_unique hG hfix'
  exact congrArg Subtype.val this

/-- `B^+_{ik} ≥ 0` for `C ≥ 0`, `m ≥ 0`. -/
theorem AvgCtx.bPlusPair_nonneg (c : AvgCtx) (hχ : IsCutoffProfile c.χ) {Cb : ℝ} (hCb : 0 ≤ Cb)
    (ε : ℝ) (N : ℕ) {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (z z' : Phase) :
    0 ≤ c.bPlusPair Cb ε N m t z z' := by
  unfold AvgCtx.bPlusPair
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hm fun s _ => ?_)
  exact mul_nonneg (hχ.zero_le _) (inv_nonneg.2 (by positivity))

/-- `B^+_i ≥ 0`. -/
theorem AvgCtx.bPlusRow_nonneg (c : AvgCtx) (hχ : IsCutoffProfile c.χ) {Cb : ℝ} (hCb : 0 ≤ Cb)
    (ε : ℝ) {N : ℕ} {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (Z : Config N) (i : Fin N) :
    0 ≤ c.bPlusRow Cb ε m t Z i :=
  Finset.sum_nonneg fun k _ => c.bPlusPair_nonneg hχ hCb ε N hm t (Z i) (Z k)

/-- `0 < e ≤ 42 β` for the exponent `e` of `m = L^{-e}`. -/
theorem eExp_pos_le {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) : 0 < eExp β κ ∧ eExp β κ ≤ 42 * β := by
  have hy0 : 0 ≤ yExp β := by unfold yExp; linarith [hβ.1]
  have hy1 : yExp β ≤ 21 / 2 := by unfold yExp; linarith [hβ.2]
  have ha : 42 / 11 ≤ aStar β := by unfold aStar; linarith
  have hyβ : 42 * β = 21 + yExp β := by unfold yExp; ring
  unfold eExp eZero
  refine ⟨?_, ?_⟩
  · have := le_max_right (21 - 3 * aStar β / 2) ((21 + 3 * yExp β) / 2)
    linarith [hκ.1]
  · have h1 : max (21 - 3 * aStar β / 2) ((21 + 3 * yExp β) / 2) ≤ 42 * β - 12 * κ :=
      max_le (by linarith [hκ.2]) (by linarith [hκ.2])
    linarith

/-- `m ≤ δ` eventually, `δ > 0`. -/
theorem eventually_mLong_le {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → mLong β κ N ≤ δ := by
  obtain ⟨N₀, hN₀⟩ := eventually_le_lScale_rpow δ⁻¹ (eExp_pos_le hβ hκ).1
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have h1 := hN₀ N ((le_max_left _ _).trans hN)
  have hNp : (0 : ℝ) < N := by
    have : 1 ≤ N := (le_max_right _ _).trans hN
    exact_mod_cast this
  have hL : 0 < lScale N := Real.rpow_pos_of_pos hNp _
  rw [mLong, Real.rpow_neg hL.le]
  rw [inv_le_comm₀ (Real.rpow_pos_of_pos hL _) hδ]
  exact h1

/-- **Displacement of a characteristic under a change of velocity**: for a field which is
`L_f`-Lipschitz at the times `t + σ`, `|σ| ≤ l`, `L_f l² ≤ 1/4`:
`|x_σ(x, v) - x_σ(x, v')| ≤ 2 l |v - v'|` for `|σ| ≤ l` (`visit_core_two` with `R_0 = 0`). -/
theorem AvgCtx.pathAt_fst_sub_le {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    {t Lf l : ℝ} (hL : 0 ≤ Lf) (hl : 0 ≤ l) (hLl : Lf * l ^ 2 ≤ 1 / 4)
    (hLip : ∀ σ ∈ Set.Icc (-l) l, ∀ x y : Pos,
      ‖selfField c.ω c.f (t + σ) x - selfField c.ω c.f (t + σ) y‖ ≤ Lf * ‖x - y‖)
    (x v v' : Pos) {σ : ℝ} (hσ : σ ∈ Set.Icc (-l) l) :
    ‖(c.pathAt t σ (x, v)).1 - (c.pathAt t σ (x, v')).1‖ ≤ 2 * l * ‖v - v'‖ := by
  have hRd : ∀ s, HasDerivAt (fun s => c.relPos t s (x, v) (x, v'))
      (c.relVel t s (x, v) (x, v')) s := fun s =>
    (AvgCtx.pathAt_hasDerivAt_char hchar t _ s).1.sub
      (AvgCtx.pathAt_hasDerivAt_char hchar t _ s).1
  have hWd : ∀ s, HasDerivAt (fun s => c.relVel t s (x, v) (x, v'))
      (selfField c.ω c.f (t + s) (c.pathAt t s (x, v)).1 -
        selfField c.ω c.f (t + s) (c.pathAt t s (x, v')).1) s := fun s =>
    (AvgCtx.pathAt_hasDerivAt_char hchar t _ s).2.sub
      (AvgCtx.pathAt_hasDerivAt_char hchar t _ s).2
  obtain ⟨M, hM1, hM2, -, -⟩ := visit_core_two _ _ _ Lf l hL hl hLl hRd hWd
    (fun s hs => hLip s hs _ _)
  have hR0 : c.relPos t 0 (x, v) (x, v') = 0 := by
    rw [AvgCtx.relPos_zero_char hchar]; simp
  have hW0 : c.relVel t 0 (x, v) (x, v') = v - v' := by
    simp [AvgCtx.relVel, AvgCtx.pathAt, hchar.self]
  rw [hR0, hW0, norm_zero, zero_add] at hM2
  calc ‖(c.pathAt t σ (x, v)).1 - (c.pathAt t σ (x, v')).1‖ =
        ‖c.relPos t σ (x, v) (x, v')‖ := rfl
    _ ≤ M := hM1 σ hσ
    _ ≤ 2 * (l * ‖v - v'‖) := hM2
    _ = 2 * l * ‖v - v'‖ := by ring

/-- **Relative displacement under a change of velocities**: for `N ≥ N₀`, `t ∈ [0, T]`,
`s ∈ [0, m]`: `|R_{-s}((x, v₁), (x', v₁')) - R_{-s}((x, v₂), (x', v₂'))| ≤ 2m (|v₁ - v₂| + |v₁' - v₂'|)`
(`AvgCtx.pathAt_fst_sub_le` with `L_f m² ≤ 1/4`, `m ≤ 1`). -/
theorem relPos_disp :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x x' v₁ v₁' v₂ v₂' : Pos,
      ∀ s ∈ Set.Icc (0 : ℝ) (mLong β κ N),
      ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relPos t (-s) (x, v₁) (x', v₁') -
          (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relPos t (-s) (x, v₂) (x', v₂')‖ ≤
        2 * mLong β κ N * (‖v₁ - v₂‖ + ‖v₁' - v₂'‖) := by
  intro ω T β c κ W n fin ϕ Cg hD χ
  obtain ⟨C1, α, hV⟩ := vp_bounds_long ω hD.sign T hD.time_pos W n fin hD.datum
  set Lf : ℝ := |C1| with hLf
  have hL0 : 0 ≤ Lf := abs_nonneg _
  obtain ⟨N₀, hN₀⟩ := eventually_mLong_le hD.beta_mem hD.kappa_mem
    (show (0 : ℝ) < 1 / (4 * (Lf + 1)) by positivity)
  refine ⟨max N₀ 1, ?_⟩
  intro f φ hsol N hN t ht x x' v₁ v₁' v₂ v₂' s hs
  have hVB := hV f hsol.solution hsol.initial φ hsol.characteristic
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  have hchar : IsVlasovCharacteristic cx.ω cx.f cx.φ := hsol.characteristic
  have hNp : (0 : ℝ) < N := by
    have : 1 ≤ N := (le_max_right _ _).trans hN
    exact_mod_cast this
  set m := mLong β κ N with hmd
  have hm : 0 < m := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
  have hmδ : m ≤ 1 / (4 * (Lf + 1)) := hN₀ N ((le_max_left _ _).trans hN)
  have hm1 : m ≤ 1 := hmδ.trans (by rw [div_le_one (by positivity)]; linarith)
  have hLm : Lf * m ^ 2 ≤ 1 / 4 := by
    have h1 : m * (4 * (Lf + 1)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hmδ
    nlinarith
  have hLip : ∀ σ ∈ Set.Icc (-m) m, ∀ x y : Pos,
      ‖selfField cx.ω cx.f (t + σ) x - selfField cx.ω cx.f (t + σ) y‖ ≤ Lf * ‖x - y‖ := by
    intro σ hσ x y
    have hmem : t + σ ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hσ.1], by linarith [ht.2, hσ.2]⟩
    have hd : Differentiable ℝ (selfField ω f (t + σ)) :=
      (hVB.field_contDiff _ hmem).differentiable (by norm_num)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := selfField ω f (t + σ))
      (s := Set.univ) (C := Lf) (fun x _ => hd x)
      (fun x _ => (hVB.fderiv_field_le _ hmem x).trans (le_abs_self C1))
      convex_univ (Set.mem_univ _) (Set.mem_univ _)
  have hσ : -s ∈ Set.Icc (-m) m := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h1 := AvgCtx.pathAt_fst_sub_le hchar hL0 hm.le hLm hLip x v₁ v₂ hσ
  have h2 := AvgCtx.pathAt_fst_sub_le hchar hL0 hm.le hLm hLip x' v₁' v₂' hσ
  have e : cx.relPos t (-s) (x, v₁) (x', v₁') - cx.relPos t (-s) (x, v₂) (x', v₂') =
      ((cx.pathAt t (-s) (x, v₁)).1 - (cx.pathAt t (-s) (x, v₂)).1) -
        ((cx.pathAt t (-s) (x', v₁')).1 - (cx.pathAt t (-s) (x', v₂')).1) := by
    simp only [AvgCtx.relPos]; abel
  rw [e]
  calc _ ≤ ‖(cx.pathAt t (-s) (x, v₁)).1 - (cx.pathAt t (-s) (x, v₂)).1‖ +
        ‖(cx.pathAt t (-s) (x', v₁')).1 - (cx.pathAt t (-s) (x', v₂')).1‖ := norm_sub_le _ _
    _ ≤ 2 * m * ‖v₁ - v₂‖ + 2 * m * ‖v₁' - v₂'‖ := add_le_add h1 h2
    _ = 2 * m * (‖v₁ - v₂‖ + ‖v₁' - v₂'‖) := by ring

/-- **Relative displacement on the ball**: for `N ≥ N₀`, `t ∈ [0, T]`, `s ∈ [0, m]` and velocities
within `ε/(32 m)`, `|R̃_{-s} - R_{-s}| ≤ ε/8`. -/
theorem relPos_ball_disp :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' : Phase, ∀ v v' : Pos,
      ‖v - z.2‖ ≤ cutoffScale β N / (32 * mLong β κ N) →
      ‖v' - z'.2‖ ≤ cutoffScale β N / (32 * mLong β κ N) →
      ∀ s ∈ Set.Icc (0 : ℝ) (mLong β κ N),
      ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relPos t (-s) (z.1, v) (z'.1, v') -
          (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relPos t (-s) z z'‖ ≤
        cutoffScale β N / 8 := by
  intro ω T β c κ W n fin ϕ Cg hD χ
  obtain ⟨N₀, hN₀⟩ := relPos_disp ω T β c κ W n fin ϕ Cg hD χ
  refine ⟨max N₀ 1, ?_⟩
  intro f φ hsol N hN t ht z z' v v' hv hv' s hs
  have hNp : (0 : ℝ) < N := by
    have : 1 ≤ N := (le_max_right _ _).trans hN
    exact_mod_cast this
  have hm : 0 < mLong β κ N := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
  have h := hN₀ f φ hsol N ((le_max_left _ _).trans hN) t ht z.1 z'.1 v v' z.2 z'.2 s hs
  refine h.trans ?_
  have hb : 2 * mLong β κ N * (cutoffScale β N / (32 * mLong β κ N) +
      cutoffScale β N / (32 * mLong β κ N)) = cutoffScale β N / 8 := by
    field_simp; ring
  rw [← hb]
  gcongr

/-- **Size of `d_{ik}` on the ball** (rev3 L1008-1011; B.3.7): there are `K₁ ≥ 0` and `N₀` such
that for `N ≥ N₀`, every solution, kernel of the class `eq:core`, `t ∈ [0, T]`, and velocities
`ṽ, ṽ'` with `|ṽ - v|, |ṽ' - v'| ≤ ε/(32 m)`:
`|d_{ik}((x, ṽ), (x', ṽ'))| ≤ K₁ B^+_{ik}((x, v), (x', v'))` (`B^+` with the given `C > 0`).
Informal proof: for `s ≤ m`, `|x_{-s}(x, ṽ) - x_{-s}(x, v)| ≤ 2 s |ṽ - v| ≤ ε/16`
(`visit_core_two` with `R_0 = 0`, `L m² ≤ 1/4` for `N` large), so `|R̃_{-s} - R_{-s}| ≤ ε/8`.
`K^m(R̃) = 0` unless `|R̃| ≤ 2m`, and then `|R| ≤ 2m + ε/8 ≤ 4m`, where `χ(|R|/4m) = 1`;
`|K^m(R̃)| ≤ 4 max(1, |C₀|) (ε + |R̃|)^{-2}` (`cutoffKernel_norm_le_s3`) and
`ε + |R̃| ≥ (7/8)(ε + |R|)`, `(ε + |R|)² ≥ ε² + |R|²`; integrate over `s ∈ [0, m]`
(`K₁ = 8 max(1, |C₀|)/C`). -/
theorem dPair_ball_bound :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ Cb : ℝ, 0 < Cb →
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' : Phase, ∀ v v' : Pos,
      ‖v - z.2‖ ≤ cutoffScale β N / (32 * mLong β κ N) →
      ‖v' - z'.2‖ ≤ cutoffScale β N / (32 * mLong β κ N) →
      ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).dPair Kε N (mLong β κ N) t
          (z.1, v) (z'.1, v')‖ ≤
        K₁ * (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPlusPair Cb
          (cutoffScale β N) N (mLong β κ N) t z z' := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  obtain ⟨N₀, hN₀⟩ := relPos_ball_disp ω T β c κ W n fin ϕ Cg hD χ
  have hω : |ω| ≤ 1 := by
    have h0 := hD.sign
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
    rcases h0 with h | h <;> simp [h]
  set Cm : ℝ := max 1 |C₀| with hCm
  have hCm0 : 0 < Cm := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨8 * Cm / Cb, by positivity, max N₀ 1, ?_⟩
  intro f φ hsol N hN Kε hK t ht z z' v v' hv hv'
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  set m := mLong β κ N with hmd
  set ε := cutoffScale β N with hεd
  have hm : 0 < m := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
  have hε : 0 < ε := Real.rpow_pos_of_pos hNp _
  have hεm : ε ≤ m := cutoffScale_le_mLong hD.beta_mem hD.kappa_mem hN1
  have hdisp := fun s (hs : s ∈ Set.Icc (0 : ℝ) m) =>
    hN₀ f φ hsol N ((le_max_left _ _).trans hN) t ht z z' v v' hv hv' s hs
  set Rt : ℝ → Pos := fun s => cx.relPos t (-s) (z.1, v) (z'.1, v') with hRt
  set R : ℝ → Pos := fun s => cx.relPos t (-s) z z' with hR
  have hRc : Continuous R := shiftCtx_relPos_neg_continuous hsol.characteristic χ _ t z z'
  have hχc : Continuous χ := hχ.contDiff.continuous
  set h : ℝ → ℝ := fun s => χ (‖R s‖ / (4 * m)) * (ε ^ 2 + ‖R s‖ ^ 2)⁻¹ with hh
  have hhc : Continuous h :=
    (hχc.comp (hRc.norm.div_const _)).mul ((continuous_const.add (hRc.norm.pow 2)).inv₀
      fun s => (add_pos_of_pos_of_nonneg (pow_pos hε 2) (sq_nonneg _)).ne')
  have hh0 : ∀ s, 0 ≤ h s := fun s =>
    mul_nonneg (hχ.zero_le _) (inv_nonneg.2 (by positivity))
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) m,
      ‖(1 - s / m) • cx.shiftK Kε m (Rt s)‖ ≤ 8 * Cm * h s := by
    intro s hs
    have hd : ‖Rt s - R s‖ ≤ ε / 8 := hdisp s hs
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by rw [sub_nonneg, div_le_one hm]; exact hs.2)]
    have h1s : 1 - s / m ≤ 1 := by have : 0 ≤ s / m := div_nonneg hs.1 hm.le; linarith
    refine (mul_le_of_le_one_left (norm_nonneg _) h1s).trans ?_
    have hχ' : IsCutoffProfile cx.χ := hχ
    simp only [AvgCtx.shiftK]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ'.zero_le _)]
    by_cases hbig : 2 ≤ ‖Rt s‖ / m
    · rw [hχ'.eq_zero _ hbig, zero_mul]; exact mul_nonneg (by positivity) (hh0 s)
    · rw [not_le] at hbig
      have hRt2 : ‖Rt s‖ < 2 * m := by rwa [div_lt_iff₀ hm] at hbig
      have hsub := norm_sub_norm_le (R s) (Rt s)
      rw [norm_sub_rev] at hsub
      have hR4 : ‖R s‖ / (4 * m) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hχR : χ (‖R s‖ / (4 * m)) = 1 := hχ.eq_one _ hR4
      have hKb := cutoffKernel_norm_le_s3 hK hω hε (Rt s)
      have hle : ε ^ 2 + ‖R s‖ ^ 2 ≤ 2 * (ε + ‖Rt s‖) ^ 2 := by
        have h0 := norm_nonneg (R s)
        have h0' := norm_nonneg (Rt s)
        nlinarith
      have hpow : (ε + ‖Rt s‖) ^ (-(2 : ℝ)) ≤ 2 * (ε ^ 2 + ‖R s‖ ^ 2)⁻¹ := by
        rw [Real.rpow_neg (by positivity), Real.rpow_two]
        calc ((ε + ‖Rt s‖) ^ 2)⁻¹ = 2 * (2 * (ε + ‖Rt s‖) ^ 2)⁻¹ := by
              have : (ε + ‖Rt s‖) ^ 2 ≠ 0 := by positivity
              field_simp
          _ ≤ 2 * (ε ^ 2 + ‖R s‖ ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hle) (by norm_num)
      calc cx.χ (‖Rt s‖ / m) * ‖Kε (Rt s)‖ ≤ 1 * (4 * Cm * (ε + ‖Rt s‖) ^ (-(2 : ℝ))) :=
            mul_le_mul (hχ'.le_one _) hKb (norm_nonneg _) zero_le_one
        _ ≤ 1 * (4 * Cm * (2 * (ε ^ 2 + ‖R s‖ ^ 2)⁻¹)) := by gcongr
        _ = 8 * Cm * h s := by rw [hh]; simp only []; rw [hχR]; ring
  have hint : ‖∫ s in (0 : ℝ)..m, (1 - s / m) • cx.shiftK Kε m (Rt s)‖ ≤
      ∫ s in (0 : ℝ)..m, 8 * Cm * h s :=
    intervalIntegral.norm_integral_le_of_norm_le hm.le
      (Filter.Eventually.of_forall fun s hs => hpt s ⟨hs.1.le, hs.2⟩)
      ((continuous_const.mul hhc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hint
  unfold AvgCtx.dPair AvgCtx.bPlusPair
  rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  calc (N : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..m, (1 - s / m) • cx.shiftK Kε m (Rt s)‖
      ≤ (N : ℝ)⁻¹ * (8 * Cm * ∫ s in (0 : ℝ)..m, h s) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 8 * Cm / Cb * (Cb / N * ∫ s in (0 : ℝ)..m, h s) := by
        field_simp

/-- **Local Lipschitz bound for `K_ε`**: for a kernel of the class `eq:core`, `|ω| ≤ 1`, and
`|a - b| ≤ ε/2`: `|K_ε(a) - K_ε(b)| ≤ 27 max(1, |C₀|) |a - b| / (ε + |a|)³` (Coulomb kernel for
`|a| ≥ 2ε`, `norm_coulombKernel_sub_le`; the Lipschitz constant `C₀ ε^{-3}` for `|a| < 2ε`). -/
theorem cutoffKernel_local_lip {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε)
    (hω : |ω| ≤ 1) (hε : 0 < ε) {a b : Pos} (hab : ‖a - b‖ ≤ ε / 2) :
    ‖Kε a - Kε b‖ ≤ 27 * max 1 |C₀| * ‖a - b‖ / (ε + ‖a‖) ^ 3 := by
  have ha0 := norm_nonneg a
  have hab0 := norm_nonneg (a - b)
  have hea : 0 < ε + ‖a‖ := by positivity
  rw [le_div_iff₀ (by positivity)]
  by_cases h2 : 2 * ε ≤ ‖a‖
  · have hb : ε ≤ ‖b‖ := by
      have := norm_sub_norm_le a b; linarith
    rw [hK.eq_outside a (by linarith), hK.eq_outside b hb]
    have hapos : 0 < ‖a‖ := by linarith
    have hne : a ≠ 0 := norm_pos_iff.1 hapos
    have h := norm_coulombKernel_sub_le ω hne (by linarith)
    have h3 : (ε + ‖a‖) ^ 3 ≤ (27 / 8) * ‖a‖ ^ 3 := by
      have : ε + ‖a‖ ≤ (3 / 2) * ‖a‖ := by linarith
      calc (ε + ‖a‖) ^ 3 ≤ ((3 / 2) * ‖a‖) ^ 3 := pow_le_pow_left₀ hea.le this 3
        _ = _ := by ring
    calc ‖coulombKernel ω a - coulombKernel ω b‖ * (ε + ‖a‖) ^ 3
        ≤ (8 * |ω| * ‖a - b‖ * (‖a‖ ^ 3)⁻¹) * ((27 / 8) * ‖a‖ ^ 3) :=
          mul_le_mul h h3 (by positivity) (by positivity)
      _ = 27 * |ω| * ‖a - b‖ := by field_simp
      _ ≤ 27 * max 1 |C₀| * ‖a - b‖ := by
          gcongr; exact hω.trans (le_max_left _ _)
  · rw [not_le] at h2
    have h := hK.lipschitz a b
    have h' : ‖Kε a - Kε b‖ ≤ |C₀| * (ε ^ 3)⁻¹ * ‖a - b‖ :=
      h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
        (by positivity)) hab0)
    have h3 : (ε + ‖a‖) ^ 3 ≤ 27 * ε ^ 3 := by
      calc (ε + ‖a‖) ^ 3 ≤ (3 * ε) ^ 3 := pow_le_pow_left₀ hea.le (by linarith) 3
        _ = _ := by ring
    calc ‖Kε a - Kε b‖ * (ε + ‖a‖) ^ 3 ≤ (|C₀| * (ε ^ 3)⁻¹ * ‖a - b‖) * (27 * ε ^ 3) :=
          mul_le_mul h' h3 (by positivity) (by positivity)
      _ = 27 * |C₀| * ‖a - b‖ := by field_simp
      _ ≤ 27 * max 1 |C₀| * ‖a - b‖ := by gcongr; exact le_max_right _ _

/-- **Local Lipschitz bound for `K^m = χ(|·|/m) K_ε`**: with `L_χ` a Lipschitz constant of `χ`,
for `|a - b| ≤ ε/2` and `ε + |a| ≤ 4m`:
`|K^m(a) - K^m(b)| ≤ (16 L_χ + 27) max(1, |C₀|) |a - b| / (ε + |a|)³`. -/
theorem AvgCtx.shiftK_local_lip (c : AvgCtx) (hχ : IsCutoffProfile c.χ) {Lχ : ℝ} (hLχ0 : 0 ≤ Lχ)
    (hLχ : ∀ x y, |c.χ x - c.χ y| ≤ Lχ * |x - y|) {ω ε C₀ : ℝ} {Kε : Pos → Pos}
    (hK : IsCutoffKernel ω ε C₀ Kε) (hω : |ω| ≤ 1) (hε : 0 < ε) {m : ℝ} (hm : 0 < m)
    {a b : Pos} (hab : ‖a - b‖ ≤ ε / 2) (ha : ε + ‖a‖ ≤ 4 * m) :
    ‖c.shiftK Kε m a - c.shiftK Kε m b‖ ≤
      (16 * Lχ + 27) * max 1 |C₀| * ‖a - b‖ / (ε + ‖a‖) ^ 3 := by
  set Cm : ℝ := max 1 |C₀| with hCm
  have hCm0 : 0 < Cm := lt_of_lt_of_le one_pos (le_max_left _ _)
  have ha0 := norm_nonneg a
  have hab0 := norm_nonneg (a - b)
  have hea : 0 < ε + ‖a‖ := by positivity
  have e : c.shiftK Kε m a - c.shiftK Kε m b =
      (c.χ (‖a‖ / m) - c.χ (‖b‖ / m)) • Kε a + c.χ (‖b‖ / m) • (Kε a - Kε b) := by
    simp only [AvgCtx.shiftK, sub_smul, smul_sub]; abel
  have hχd : |c.χ (‖a‖ / m) - c.χ (‖b‖ / m)| ≤ Lχ * ‖a - b‖ / m := by
    refine (hLχ _ _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (abs_norm_sub_norm_le a b) hm.le) hLχ0
  have hKa : ‖Kε a‖ ≤ 4 * Cm / (ε + ‖a‖) ^ 2 := by
    have := cutoffKernel_norm_le_s3 hK hω hε a
    rwa [Real.rpow_neg hea.le, Real.rpow_two, ← div_eq_mul_inv] at this
  have hKab := cutoffKernel_local_lip hK hω hε hab
  have hm' : 1 / m ≤ 4 / (ε + ‖a‖) := by
    rw [div_le_div_iff₀ hm hea]; linarith
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (hχ.zero_le (‖b‖ / m))]
  have t1 : |c.χ (‖a‖ / m) - c.χ (‖b‖ / m)| * ‖Kε a‖ ≤
      16 * Lχ * Cm * ‖a - b‖ / (ε + ‖a‖) ^ 3 := by
    calc |c.χ (‖a‖ / m) - c.χ (‖b‖ / m)| * ‖Kε a‖
        ≤ (Lχ * ‖a - b‖ / m) * (4 * Cm / (ε + ‖a‖) ^ 2) :=
          mul_le_mul hχd hKa (norm_nonneg _) (by positivity)
      _ = (Lχ * ‖a - b‖ * (4 * Cm / (ε + ‖a‖) ^ 2)) * (1 / m) := by ring
      _ ≤ (Lχ * ‖a - b‖ * (4 * Cm / (ε + ‖a‖) ^ 2)) * (4 / (ε + ‖a‖)) :=
          mul_le_mul_of_nonneg_left hm' (by positivity)
      _ = 16 * Lχ * Cm * ‖a - b‖ / (ε + ‖a‖) ^ 3 := by field_simp; ring
  have t2 : c.χ (‖b‖ / m) * ‖Kε a - Kε b‖ ≤ 27 * Cm * ‖a - b‖ / (ε + ‖a‖) ^ 3 :=
    (mul_le_of_le_one_left (norm_nonneg _) (hχ.le_one _)).trans hKab
  calc _ ≤ 16 * Lχ * Cm * ‖a - b‖ / (ε + ‖a‖) ^ 3 + 27 * Cm * ‖a - b‖ / (ε + ‖a‖) ^ 3 :=
        add_le_add t1 t2
    _ = (16 * Lχ + 27) * Cm * ‖a - b‖ / (ε + ‖a‖) ^ 3 := by ring

/-- **Lipschitz bound of `d_{ik}` on the ball** (rev3 L1011-1013, "its Lipschitz constant is
`O(c)`"; B.3.7): there are `K₂ ≥ 0` and `N₀` such that for `N ≥ N₀`, every solution, kernel of
the class `eq:core`, `t ∈ [0, T]`, and velocities `ṽ₁, ṽ₂` (resp. `ṽ₁', ṽ₂'`) within
`ε/(32 m)` of `v` (resp. `v'`):
`|d_{ik}((x, ṽ₁), (x', ṽ₁')) - d_{ik}((x, ṽ₂), (x', ṽ₂'))|
  ≤ K₂ (m/ε) B^+_{ik}((x, v), (x', v')) (|ṽ₁ - ṽ₂| + |ṽ₁' - ṽ₂'|)`.
Informal proof: as in `dPair_ball_bound`, `|R̃_{j,-s} - R_{-s}| ≤ ε/8` and
`|R̃_{1,-s} - R̃_{2,-s}| ≤ 2 s (|ṽ₁ - ṽ₂| + |ṽ₁' - ṽ₂'|)` (`visit_core_two`); the local Lipschitz
bound `|K^m(a) - K^m(b)| ≲ (ε + |a|)^{-3} |a - b|` for `|a - b| ≤ ε/2` (from
`IsCutoffKernel.lipschitz` when `|a| < 2ε`, `norm_coulombKernel_sub_le` when `|a| ≥ 2ε`, and the
Lipschitz bound of `χ` with `1/m ≲ (ε + |a|)^{-1}` on the support `|a| ≤ 3m`); the difference
vanishes unless `|R| ≤ 4m`, where `χ(|R|/4m) = 1`; `(ε + |R|)^{-3} ≤ ε^{-1}(ε + |R|)^{-2}`,
`s ≤ m`; integrate over `s ∈ [0, m]` (`K₂ = 4 (16 L_χ + 27) max(1, |C₀|)/C`). -/
theorem dPair_ball_lipschitz :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ Cb : ℝ, 0 < Cb →
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' : Phase, ∀ v₁ v₁' v₂ v₂' : Pos,
      ‖v₁ - z.2‖ ≤ cutoffScale β N / (32 * mLong β κ N) →
      ‖v₁' - z'.2‖ ≤ cutoffScale β N / (32 * mLong β κ N) →
      ‖v₂ - z.2‖ ≤ cutoffScale β N / (32 * mLong β κ N) →
      ‖v₂' - z'.2‖ ≤ cutoffScale β N / (32 * mLong β κ N) →
      ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).dPair Kε N (mLong β κ N) t
            (z.1, v₁) (z'.1, v₁') -
          (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).dPair Kε N (mLong β κ N) t
            (z.1, v₂) (z'.1, v₂')‖ ≤
        K₂ * (mLong β κ N / cutoffScale β N) *
          (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPlusPair Cb
            (cutoffScale β N) N (mLong β κ N) t z z' * (‖v₁ - v₂‖ + ‖v₁' - v₂'‖) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  obtain ⟨N₀, hN₀⟩ := relPos_ball_disp ω T β c κ W n fin ϕ Cg hD χ
  obtain ⟨N₃, hN₃⟩ := relPos_disp ω T β c κ W n fin ϕ Cg hD χ
  obtain ⟨Lχ, hLχ0, hLχ⟩ := profile_lipschitz hχ
  have hω : |ω| ≤ 1 := by
    have h0 := hD.sign
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
    rcases h0 with h | h <;> simp [h]
  set Cm : ℝ := max 1 |C₀| with hCm
  have hCm0 : 0 < Cm := lt_of_lt_of_le one_pos (le_max_left _ _)
  set G : ℝ := (16 * Lχ + 27) * Cm with hG
  have hG0 : 0 < G := by positivity
  refine ⟨4 * G / Cb, by positivity, max (max N₀ N₃) 1, ?_⟩
  intro f φ hsol N hN Kε hK t ht z z' v₁ v₁' v₂ v₂' h1 h1' h2 h2'
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNa : N₀ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNb : N₃ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  have hχ' : IsCutoffProfile cx.χ := hχ
  set m := mLong β κ N with hmd
  set ε := cutoffScale β N with hεd
  have hm : 0 < m := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
  have hε : 0 < ε := Real.rpow_pos_of_pos hNp _
  have hεm : ε ≤ m := cutoffScale_le_mLong hD.beta_mem hD.kappa_mem hN1
  set R1 : ℝ → Pos := fun s => cx.relPos t (-s) (z.1, v₁) (z'.1, v₁') with hR1
  set R2 : ℝ → Pos := fun s => cx.relPos t (-s) (z.1, v₂) (z'.1, v₂') with hR2
  set R : ℝ → Pos := fun s => cx.relPos t (-s) z z' with hR
  set Δ : ℝ := ‖v₁ - v₂‖ + ‖v₁' - v₂'‖ with hΔ
  have hΔ0 : 0 ≤ Δ := by positivity
  have hd1 : ∀ s ∈ Set.Icc (0 : ℝ) m, ‖R1 s - R s‖ ≤ ε / 8 := fun s hs =>
    hN₀ f φ hsol N hNa t ht z z' v₁ v₁' h1 h1' s hs
  have hd2 : ∀ s ∈ Set.Icc (0 : ℝ) m, ‖R2 s - R s‖ ≤ ε / 8 := fun s hs =>
    hN₀ f φ hsol N hNa t ht z z' v₂ v₂' h2 h2' s hs
  have hd12 : ∀ s ∈ Set.Icc (0 : ℝ) m, ‖R1 s - R2 s‖ ≤ 2 * m * Δ := fun s hs =>
    hN₃ f φ hsol N hNb t ht z.1 z'.1 v₁ v₁' v₂ v₂' s hs
  have hRc : Continuous R := shiftCtx_relPos_neg_continuous hsol.characteristic χ _ t z z'
  have hR1c : Continuous R1 := shiftCtx_relPos_neg_continuous hsol.characteristic χ _ t _ _
  have hR2c : Continuous R2 := shiftCtx_relPos_neg_continuous hsol.characteristic χ _ t _ _
  have hχc : Continuous χ := hχ.contDiff.continuous
  have hKc : Continuous Kε := by
    have : LipschitzWith (Real.toNNReal (C₀ * (ε ^ 3)⁻¹)) Kε :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm]
        refine (hK.lipschitz x y).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    exact this.continuous
  have hfc : ∀ Rj : ℝ → Pos, Continuous Rj →
      Continuous fun s => (1 - s / m) • cx.shiftK Kε m (Rj s) := fun Rj hRj =>
    (continuous_const.sub (continuous_id.div_const m)).smul
      ((hχc.comp (hRj.norm.div_const m)).smul (hKc.comp hRj))
  set h : ℝ → ℝ := fun s => χ (‖R s‖ / (4 * m)) * (ε ^ 2 + ‖R s‖ ^ 2)⁻¹ with hh
  have hhc : Continuous h :=
    (hχc.comp (hRc.norm.div_const _)).mul ((continuous_const.add (hRc.norm.pow 2)).inv₀
      fun s => (add_pos_of_pos_of_nonneg (pow_pos hε 2) (sq_nonneg _)).ne')
  have hh0 : ∀ s, 0 ≤ h s := fun s =>
    mul_nonneg (hχ.zero_le _) (inv_nonneg.2 (by positivity))
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) m,
      ‖(1 - s / m) • cx.shiftK Kε m (R1 s) - (1 - s / m) • cx.shiftK Kε m (R2 s)‖ ≤
        4 * G * (m / ε) * Δ * h s := by
    intro s hs
    rw [← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by rw [sub_nonneg, div_le_one hm]; exact hs.2)]
    have h1s : 1 - s / m ≤ 1 := by have : 0 ≤ s / m := div_nonneg hs.1 hm.le; linarith
    refine (mul_le_of_le_one_left (norm_nonneg _) h1s).trans ?_
    have hRHS0 : 0 ≤ 4 * G * (m / ε) * Δ * h s := by
      have := hh0 s; positivity
    by_cases hbig : 2 * m ≤ ‖R1 s‖ ∧ 2 * m ≤ ‖R2 s‖
    · have e1 : cx.shiftK Kε m (R1 s) = 0 := by
        simp only [AvgCtx.shiftK]
        rw [hχ'.eq_zero _ (by rw [le_div_iff₀ hm]; linarith [hbig.1]), zero_smul]
      have e2 : cx.shiftK Kε m (R2 s) = 0 := by
        simp only [AvgCtx.shiftK]
        rw [hχ'.eq_zero _ (by rw [le_div_iff₀ hm]; linarith [hbig.2]), zero_smul]
      rw [e1, e2, sub_zero, norm_zero]; exact hRHS0
    · have hs1 := norm_sub_norm_le (R s) (R1 s)
      have hs2 := norm_sub_norm_le (R s) (R2 s)
      have hs3 := norm_sub_norm_le (R1 s) (R s)
      rw [norm_sub_rev] at hs1 hs2
      have hd1s := hd1 s hs
      have hd2s := hd2 s hs
      have hRm : ‖R s‖ ≤ 2 * m + ε / 8 := by
        rcases not_and_or.1 hbig with hb | hb <;> rw [not_le] at hb <;> linarith
      have hχR : χ (‖R s‖ / (4 * m)) = 1 :=
        hχ.eq_one _ (by rw [div_le_one (by positivity)]; linarith)
      have hR1m : ε + ‖R1 s‖ ≤ 4 * m := by linarith
      have h12 : ‖R1 s - R2 s‖ ≤ ε / 2 := by
        calc ‖R1 s - R2 s‖ = ‖(R1 s - R s) - (R2 s - R s)‖ := by congr 1; abel
          _ ≤ ‖R1 s - R s‖ + ‖R2 s - R s‖ := norm_sub_le _ _
          _ ≤ ε / 2 := by linarith
      have hloc := cx.shiftK_local_lip hχ' hLχ0 hLχ hK hω hε hm h12 hR1m
      have hR0 := norm_nonneg (R s)
      have hR10 := norm_nonneg (R1 s)
      have hcube : ε * (ε ^ 2 + ‖R s‖ ^ 2) ≤ 2 * (ε + ‖R1 s‖) ^ 3 := by
        have hA : ε + ‖R s‖ ≤ (8 / 7) * (ε + ‖R1 s‖) := by linarith
        have hB : (ε + ‖R s‖) ^ 3 ≤ ((8 / 7) * (ε + ‖R1 s‖)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hA 3
        have hC : ε * (ε ^ 2 + ‖R s‖ ^ 2) ≤ (ε + ‖R s‖) ^ 3 := by
          nlinarith [mul_nonneg hε.le hR0, mul_nonneg (mul_nonneg hε.le hR0) hR0,
            pow_nonneg hR0 3]
        have hD' : ((8 / 7) * (ε + ‖R1 s‖)) ^ 3 ≤ 2 * (ε + ‖R1 s‖) ^ 3 := by
          have : 0 ≤ (ε + ‖R1 s‖) ^ 3 := by positivity
          nlinarith
        linarith
      have hpos1 : 0 < (ε + ‖R1 s‖) ^ 3 := by positivity
      have hpos2 : 0 < ε * (ε ^ 2 + ‖R s‖ ^ 2) := by positivity
      calc ‖cx.shiftK Kε m (R1 s) - cx.shiftK Kε m (R2 s)‖
          ≤ G * ‖R1 s - R2 s‖ / (ε + ‖R1 s‖) ^ 3 := hloc
        _ ≤ G * (2 * m * Δ) / (ε + ‖R1 s‖) ^ 3 := by
            gcongr; exact hd12 s hs
        _ ≤ G * (2 * m * Δ) * (2 / (ε * (ε ^ 2 + ‖R s‖ ^ 2))) := by
            rw [div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [inv_eq_one_div, div_le_div_iff₀ hpos1 hpos2]
            linarith
        _ = 4 * G * (m / ε) * Δ * h s := by
            rw [hh]; simp only []; rw [hχR]; field_simp; ring
  have hint : ‖∫ s in (0 : ℝ)..m, ((1 - s / m) • cx.shiftK Kε m (R1 s) -
        (1 - s / m) • cx.shiftK Kε m (R2 s))‖ ≤
      ∫ s in (0 : ℝ)..m, 4 * G * (m / ε) * Δ * h s :=
    intervalIntegral.norm_integral_le_of_norm_le hm.le
      (Filter.Eventually.of_forall fun s hs => hpt s ⟨hs.1.le, hs.2⟩)
      ((continuous_const.mul hhc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hfc R1 hR1c).intervalIntegrable _ _)
      ((hfc R2 hR2c).intervalIntegrable _ _)] at hint
  unfold AvgCtx.dPair AvgCtx.bPlusPair
  rw [← smul_sub, norm_smul, norm_neg, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  calc (N : ℝ)⁻¹ * ‖(∫ s in (0 : ℝ)..m, (1 - s / m) • cx.shiftK Kε m (R1 s)) -
        ∫ s in (0 : ℝ)..m, (1 - s / m) • cx.shiftK Kε m (R2 s)‖
      ≤ (N : ℝ)⁻¹ * (4 * G * (m / ε) * Δ * ∫ s in (0 : ℝ)..m, h s) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 4 * G / Cb * (m / ε) * (Cb / N * ∫ s in (0 : ℝ)..m, h s) * Δ := by
        field_simp

end CoulombCutoff
