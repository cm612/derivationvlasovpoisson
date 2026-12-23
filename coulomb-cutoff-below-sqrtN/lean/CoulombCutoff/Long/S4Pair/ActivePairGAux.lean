module

public import CoulombCutoff.Long.S4Pair.BadPairs
public import CoulombCutoff.Long.S4Pair.Cap
public import CoulombCutoff.Long.S3Shift.Bj
public import CoulombCutoff.Long.S3Shift.TwoAux
public import CoulombCutoff.Long.S3Shift.ShiftImageAux
public import CoulombCutoff.Short.S4Average.ActiveAux

/-!
# rev3 §4.3: shell sums for the `g^τ, h^τ` bounds of `eq:active` (node B.4.8), helper file

Helper of `active_pair_g`, `active_pair_h` (rev3 L1219-1224; = rev4 `gP_tau_le_Hvisit`).

Route: write `K^τ = ∑_{k ≤ K} K_{(k)}` over the dyadic shells (`shellKernelLong_sum`), bound the
gradient of each shell primitive through `eq:cap`, and a shell with a visit through `eq:visit`.
The first step is the leaf `shell_grad_long` (the sum of the shell majorants controls the gradient
of the total): the gradients `gradV`, `gradX` are `0` where the function is not differentiable, so
the additivity `∇(∑ F_k) = ∑ ∇F_k` fails in general, and the proof goes, as in rev4
(`caps_g_lip`, `caps_g_lip_explicit`, `caps_centre_grad_lip`, `AvgCtx.primPB_eq_sum`,
`norm_gradient_le_of_lip`), through the Lipschitz form of the shell bounds.  The gradient form of
`cap_bound_long` alone does not suffice for this step.  Everything after the leaf (the visit
arithmetic, the number of shells, `∑ r_k ≲ τ`) is proved here.

Differs from the paper: the shell radii in the leaf are truncated at `2τ` (`ρ_k = min(r_k, 2τ)`;
`K^τ` is supported in `|x| ≤ 2τ`, so the last shell, `r_K ∈ [2τ, 4τ)`, is treated as a shell of
radius `2τ`), and the visit radius of shell `k` is `2 ρ_k`.

Main declarations: `ShellGradStatement`, `shell_grad_long`, `PairEnv.shell_bound`,
`PairEnv.Hvis_symm`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter
open scoped Classical Topology

/-- Truncated shell radius `ρ_k = min(r_k, 2τ)`. -/
noncomputable def rhoShell (β κ : ℝ) (N k : ℕ) : ℝ :=
  min (shellScaleLong β N k) (2 * tauLong β κ N)

/-- **Shell majorant of `‖g^τ‖` and `‖h^τ‖`** (leaf; rev3 L1219-1224, see the module docstring):
the gradients of `P^τ` are bounded by the sum over the shells `k ≤ K` of the visit term
`C L^σ a/(N ρ_k² ⟨u⟩)` (present only if `|R_s| ≤ 2ρ_k` for some `s ∈ [0, τ]`; `a = τ` for `g`,
`a = 1` for `h`) and the centring term `C L^σ τ ρ_k/N`. -/
def ShellGradStatement : Prop :=
  PairDet fun N σ C e t =>
    0 ≤ C ∧ ∀ z z' : Phase,
      ‖e.gP N (tauLong e.β e.κ N) t z z'‖ ≤
        ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
          ((if ∃ s ∈ Set.Icc (0 : ℝ) (tauLong e.β e.κ N),
              ‖e.ctx.relPos t s z z'‖ ≤ 2 * rhoShell e.β e.κ N k then
            C * lScale N ^ σ * tauLong e.β e.κ N /
              (N * rhoShell e.β e.κ N k ^ 2 * angleBr (z.2 - z'.2)) else 0) +
          C * lScale N ^ σ * tauLong e.β e.κ N * rhoShell e.β e.κ N k / N) ∧
      ‖e.hP N (tauLong e.β e.κ N) t z z'‖ ≤
        ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
          ((if ∃ s ∈ Set.Icc (0 : ℝ) (tauLong e.β e.κ N),
              ‖e.ctx.relPos t s z z'‖ ≤ 2 * rhoShell e.β e.κ N k then
            C * lScale N ^ σ /
              (N * rhoShell e.β e.κ N k ^ 2 * angleBr (z.2 - z'.2)) else 0) +
          C * lScale N ^ σ * tauLong e.β e.κ N * rhoShell e.β e.κ N k / N)

/-- The two coordinate-wise local Lipschitz bounds for the uncentred shell primitive.
Inside the visit condition the constants come from the visit-time estimate, which uses
an enlarged radius. Outside the condition, compactness of the time interval gives a
uniform positive gap from the support, hence local vanishing. -/
theorem pgLocalUncentred {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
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
    r ≤ 2 * l →
      (∀ᶠ x in nhds z.1, ‖c.primPUncQ Q N l t (x, z.2) z' - c.primPUncQ Q N l t z z'‖ ≤
        (if ∃ s ∈ Set.Icc (0 : ℝ) l, ‖c.relPos t s z z'‖ ≤ 2 * r then
          16 * (24 * (L + 1) + 2) ^ 2 * (AQ + LQ) * Λ / (N * r ^ 2 * angleBr (z.2 - z'.2))
          else 0) * ‖x - z.1‖) ∧
      (∀ᶠ v in nhds z.2, ‖c.primPUncQ Q N l t (z.1, v) z' - c.primPUncQ Q N l t z z'‖ ≤
        (if ∃ s ∈ Set.Icc (0 : ℝ) l, ‖c.relPos t s z z'‖ ≤ 2 * r then
          16 * (24 * (L + 1) + 2) ^ 2 * (AQ + LQ) * Λ * l / (N * r ^ 2 * angleBr (z.2 - z'.2))
          else 0) * ‖v - z.2‖) := by
  intro hrl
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
  set X := (N : ℝ)⁻¹ * (2 * (Λ * AQ / r ^ 2 + W * LQ / r ^ 3) * V) with hX
  set Y := (N : ℝ)⁻¹ * (2 * (Λ * AQ / r ^ 2 + W * LQ * l / r ^ 3) * V) with hY
  have hr2 : 0 < r / 2 := half_pos hr0
  have hevX : ∀ᶠ x in nhds z.1,
      ‖c.primPUncQ Q N l t (x, z.2) z' - c.primPUncQ Q N l t z z'‖ ≤
        ((N : ℝ)⁻¹ * (2 * (Λ * AQ / r ^ 2 + W * LQ / r ^ 3) * V)) * ‖x - z.1‖ := by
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
  have hevV : ∀ᶠ v in nhds z.2,
      ‖c.primPUncQ Q N l t (z.1, v) z' - c.primPUncQ Q N l t z z'‖ ≤
        ((N : ℝ)⁻¹ * (2 * (Λ * AQ / r ^ 2 + W * LQ * l / r ^ 3) * V)) * ‖v - z.2‖ := by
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
  have hXY := (capGrad_arith hNpos hΛ0 hAQ hLQ hA0 hr0 hr1 hl0 hl1 hU1 (fun h => angleBr_le_two h)
    (fun h => angleBr_le_two_mul h) hV0 hVl hVu hW0 (min_le_left _ _) (min_le_right _ _)
    (le_refl X) (le_refl Y)).2 hrl
  split_ifs with hvisit
  · have hXP : 0 ≤ X := by rw [hX]; positivity
    have hYP : 0 ≤ Y := by rw [hY]; positivity
    have hinvY : 0 ≤ l⁻¹ * Y := by positivity
    constructor
    · filter_upwards [hevX] with x hx
      exact hx.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    · filter_upwards [hevV] with v hv
      refine hv.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hY' : l⁻¹ * Y ≤ _ := le_trans (le_add_of_nonneg_left hXP) hXY
      have hh := mul_le_mul_of_nonneg_right hY' hl0.le
      rwa [inv_mul_eq_div, div_mul_cancel₀ _ hl0.ne', div_mul_eq_mul_div] at hh
  · push Not at hvisit
    have hR : Continuous fun s => ‖c.relPos t s z z'‖ := by
      exact ((continuous_fst.comp (capAux_continuous_path hchar t z)).sub
        (continuous_fst.comp (capAux_continuous_path hchar t z'))).norm
    obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr hl0.le) hR.continuousOn
    let d := ‖c.relPos t s₀ z z'‖ - 2 * r
    have hd : 0 < d := sub_pos.mpr (hvisit s₀ hs₀)
    have hzero (w : Phase) (hclose : ∀ s ∈ Set.Icc 0 l,
        ‖(c.pathAt t s w).1 - (c.pathAt t s z).1‖ < d) :
        c.primPUncQ Q N l t w z' = 0 := by
      have hz : ∀ s ∈ Set.uIcc (0 : ℝ) l, (1 - s / l) *
          hQ (c.ψ (t+s)) Q (c.pathAt t s w) (c.pathAt t s z') = 0 := by
        intro s hs
        rw [Set.uIcc_of_le hl0.le] at hs
        have hm : ‖c.relPos t s₀ z z'‖ ≤ ‖c.relPos t s z z'‖ := hmin hs
        have hrel : c.relPos t s z z' - c.relPos t s w z' =
            (c.pathAt t s z).1 - (c.pathAt t s w).1 := by unfold AvgCtx.relPos; abel
        have ht' := norm_le_norm_add_norm_sub' (c.relPos t s z z') (c.relPos t s w z')
        rw [hrel, norm_sub_rev] at ht'
        have hf := hclose s hs
        have hqr : 2 * r < ‖c.relPos t s w z'‖ := by dsimp [d] at hf; linarith
        have hQzero := hQ0 _ hqr
        change (1 - s / l) * inner ℝ _ (Q (c.relPos t s w z')) = 0
        rw [hQzero, inner_zero_right, mul_zero]
      unfold AvgCtx.primPUncQ
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) hz]
      simp
    have hz := hzero z (fun _ _ => by simpa using hd)
    constructor
    · filter_upwards [Metric.ball_mem_nhds z.1 (half_pos hd)] with x hx
      rw [mem_ball_iff_norm] at hx
      have hx' := hzero (x, z.2) (fun s hs => by
        have hp := (pathAt_sub_le_gen hchar hL hl0.le hLl hLl2 hLip (x, z.2) z hs).1
        simp only [sub_self, norm_zero, mul_zero, add_zero] at hp
        linarith)
      simp [hx', hz]
    · filter_upwards [Metric.ball_mem_nhds z.2 (half_pos hd)] with v hv
      rw [mem_ball_iff_norm] at hv
      have hv' := hzero (z.1, v) (fun s hs => by
        have hp := (pathAt_sub_le_gen hchar hL hl0.le hLl hLl2 hLip (z.1, v) z hs).1
        simp only [sub_self, norm_zero, zero_add] at hp
        have hld := mul_le_of_le_one_left (norm_nonneg (v - z.2)) hl1
        linarith)
      simp [hv', hz]

/-- Sum the centred shell Lipschitz bounds before taking gradients of the total primitive.
This does not require the individual shell primitives to be differentiable at the base point. -/
theorem shell_grad_long : ShellGradStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨L, K, hL0, hK0, Cs, henv⟩ := capEnv_facts hD
  obtain ⟨Cp, hCp0, hCp⟩ := capAux_projSecond_lip hD.datum.n_gt (K := K)
  obtain ⟨LQ, hLQ0, hLQ⟩ := shellKernelLong_lipschitz hD.profile C₀
  obtain ⟨N₄, hN₄⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1
    (δ := 1 / (96 * (L + 1))) (by positivity)
  let AQ := 4 * (|C₀| + 1)
  let Cunc := 16 * (24 * (L + 1) + 2) ^ 2 * (AQ + LQ) * |Cs (σ / 42)|
  let Ccentre := 2 * Cp * |Cs (σ / 42)| * AQ
  let Ctotal := Cunc + Ccentre
  have hCunc : 0 ≤ Cunc := by dsimp [Cunc, AQ]; positivity
  have hCcentre : 0 ≤ Ccentre := by dsimp [Ccentre, AQ]; positivity
  refine ⟨Ctotal, max N₄ 2, fun f φ N Kε ob hS hN t ht => ⟨by dsimp [Ctotal]; positivity, ?_⟩⟩
  intro z z'
  obtain ⟨hsh, hgK, hgfd, hgC2, hgpos, hprob, hsc, hdiff, hgc⟩ := henv f φ N Kε ob hS
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hN1 : 1 ≤ N := by have := (le_max_right _ _).trans hN; omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set l := tauLong β κ N with hl
  obtain ⟨hl0, hlτ, -⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 (l := l) (Or.inr hl)
  have hk' : (L + 1) * 3 * l ≤ 1 / 32 := by
    have h1 : l ≤ 1 / (96 * (L + 1)) := hlτ.trans (hN₄ N ((le_max_left _ _).trans hN))
    rw [le_div_iff₀ (by positivity)] at h1; nlinarith
  have hl1 : l < 1 := by nlinarith
  have hLl : L * l ≤ 1 / 2 := by nlinarith
  have hLl2 : L * l ^ 2 ≤ 1 / 4 := by
    have : L * l ^ 2 = (L * l) * l := by ring
    rw [this]
    have : 0 ≤ L * l := by positivity
    nlinarith
  have hsmem : ∀ s ∈ Set.Icc (0 : ℝ) l, t + s ∈ Set.Icc (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hsmem' : ∀ s ∈ Set.Icc (0 : ℝ) l, t + s ∈ Set.Ioo (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  set Λ := |Cs (σ / 42)| * lScale N ^ σ with hΛ
  have hΛ0 : 0 ≤ Λ := mul_nonneg (abs_nonneg _) (capAux_lScale_rpow_nonneg N σ)
  have hψb : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, ‖e.ctx.ψ τ z‖ ≤ Λ := fun τ hτ z =>
    (capAux_score_bounds (hsc (σ / 42) (by positivity) τ hτ) z).1

  have hLσ : 0 ≤ lScale N ^ σ := capAux_lScale_rpow_nonneg N σ
  have hang : 0 < angleBr (z.2 - z'.2) := zero_lt_one.trans_le (one_le_angleBr _)
  let I := Finset.range (shellCountLong β κ N + 1)
  let ρ (k : ℕ) := rhoShell β κ N k
  let Q (k : ℕ) := e.shellKernelLong N k
  let U (k : ℕ) (w : Phase) := e.ctx.primPUncQ (Q k) N l t w z'
  let P (k : ℕ) (w : Phase) := e.ctx.primPQ (Q k) N l t w z'
  let vTerm (C : ℝ) (k : ℕ) :=
    if ∃ s ∈ Set.Icc (0 : ℝ) l, ‖e.ctx.relPos t s z z'‖ ≤ 2 * ρ k then
      C * lScale N ^ σ * l / (N * (ρ k) ^ 2 * angleBr (z.2 - z'.2)) else 0
  let xTerm (C : ℝ) (k : ℕ) :=
    if ∃ s ∈ Set.Icc (0 : ℝ) l, ‖e.ctx.relPos t s z z'‖ ≤ 2 * ρ k then
      C * lScale N ^ σ / (N * (ρ k) ^ 2 * angleBr (z.2 - z'.2)) else 0
  let cTerm (C : ℝ) (k : ℕ) := C * lScale N ^ σ * l * ρ k / N
  have hLp : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ x y, ‖selfField e.sctx.ω e.sctx.f (t+s) x -
      selfField e.sctx.ω e.sctx.f (t+s) y‖ ≤ L * ‖x - y‖ :=
    fun s hs x y => hsh.vctx.lip _ (hsmem s hs) x y
  have hQl (k : ℕ) (hk : k ∈ I) : ∀ x y, ‖Q k x - Q k y‖ ≤ LQ / (ρ k) ^ 3 * ‖x - y‖ := by
    have hr := shellScaleLong_pos β hN1 k
    have hρ : 0 < ρ k := lt_min hr (by positivity)
    have hρr : ρ k ≤ shellScaleLong β N k := min_le_left _ _
    have hr4 := shellScaleLong_le_four_tau hD.β_mem hD.κ_mem hN1
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    intro x y
    refine (hLQ e rfl hD.ω_mem N hN1 hS.kernel k hr4 x y).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hLQ0 (by positivity) (pow_le_pow_left₀ hρ.le hρr 3))
      (norm_nonneg _)
  have hQc (k : ℕ) (hk : k ∈ I) : Continuous (Q k) := by
    have hρ : 0 < ρ k := lt_min (shellScaleLong_pos β hN1 k) (by positivity)
    exact cap_continuous_of_lip (by positivity) (hQl k hk)
  have hQb (k : ℕ) (x : Pos) : ‖Q k x‖ ≤ AQ / (ρ k) ^ 2 := by
    have hr := shellScaleLong_pos β hN1 k
    have hρ : 0 < ρ k := lt_min hr (by positivity)
    have hρr : ρ k ≤ shellScaleLong β N k := min_le_left _ _
    have hQk := shellKernelLong_le e hD.profile hD.ω_mem hN1 hS.kernel k x
    by_cases hx : ‖x‖ ≤ 2 * shellScaleLong β N k
    · exact (hQk.1 hx).trans (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_left₀ hρ.le hρr 2))
    · change ‖e.shellKernelLong N k x‖ ≤ _
      rw [hQk.2 (not_le.mp hx), norm_zero]
      positivity
  have hQ0 (k : ℕ) (x : Pos) (hx : 2 * ρ k < ‖x‖) : Q k x = 0 := by
    change 2 * min (shellScaleLong β N k) (2 * l) < ‖x‖ at hx
    by_cases h : shellScaleLong β N k ≤ 2 * l
    · rw [min_eq_left h] at hx
      exact (shellKernelLong_le e hD.profile hD.ω_mem hN1 hS.kernel k x).2 hx
    · rw [min_eq_right (le_of_not_ge h)] at hx
      have hKt : e.Ktau N x = 0 := by
        unfold PairEnv.Ktau PairEnv.Kcut kernelCut
        change χ (‖x‖ / l) • Kε x = 0
        rw [hD.profile.eq_zero _ ((le_div_iff₀ hl0).2 (by linarith)), zero_smul]
      simp [Q, PairEnv.shellKernelLong, hKt]
  have hsum (w : Phase) : e.primP N l t w z' = ∑ k ∈ I, P k w := by
    have hpc : ∀ w, Continuous fun s => e.ctx.pathAt t s w := fun w =>
      capAux_continuous_path (c := e.vctx) hsh.vctx.char t w
    have iU : ∀ k ∈ I, IntervalIntegrable (fun s => e.ctx.Ukernel (Q k) (t + s)
        (e.ctx.pathAt t s w) (e.ctx.pathAt t s z')) volume 0 l := fun k hk =>
      capAux_intervalIntegrable_Ukernel (c := e.ctx) hpc hgc
        (fun τ hτ z => (hgpos τ hτ z).le) hprob (fun τ hτ z => (hdiff τ hτ z).continuousAt) hψb ht
        hl0.le hl1 (hQc k hk) (hQb k) w z'
    have hw : ContinuousOn (fun s : ℝ => 1 - s / l) (Set.uIcc 0 l) := by fun_prop
    have eU : ∫ s in (0 : ℝ)..l, (1 - s / l) * e.ctx.Ukernel (e.Ktau N) (t + s)
          (e.ctx.pathAt t s w) (e.ctx.pathAt t s z') =
        ∑ k ∈ I, ∫ s in (0 : ℝ)..l, (1 - s / l) * e.ctx.Ukernel (Q k) (t + s)
          (e.ctx.pathAt t s w) (e.ctx.pathAt t s z') := by
      rw [← intervalIntegral.integral_finsetSum (fun k hk => (iU k hk).continuousOn_mul hw)]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hl0.le] at hs
      have hmem := hsmem s hs
      have : IsProbabilityMeasure (vlasovMeasure e.ctx.f (t+s)) := hprob _ hmem
      have hK : e.Ktau N = fun x => ∑ k ∈ I, Q k x :=
        funext fun x => (shellKernelLong_sum e hD.profile hN1 x).symm
      conv_lhs => rw [hK]
      rw [AvgCtx.Ukernel, UQ_finset_sum _ _ _ _
        (show Measurable (e.ctx.ψ (t+s)) from
          (show Differentiable ℝ (e.ctx.ψ (t+s)) from fun v =>
            (hdiff _ (hsmem' s hs) v).comp v ((differentiableAt_const _).prodMk differentiableAt_id)).continuous.measurable)
        ⟨Λ, hψb _ hmem⟩ (fun k hk => (hQc k hk).measurable) (fun k hk => ⟨_, hQb k⟩) _ _,
        Finset.mul_sum]
      rfl
    simp only [PairEnv.primP, P, AvgCtx.primPQ, eU, Finset.mul_sum]
  have hpair : ∀ k ∈ I,
      (∀ᶠ x in nhds z.1, ‖P k (x, z.2) - P k z‖ ≤
        (xTerm Ctotal k + cTerm Ctotal k) * ‖x - z.1‖) ∧
      (∀ᶠ v in nhds z.2, ‖P k (z.1, v) - P k z‖ ≤
        (vTerm Ctotal k + cTerm Ctotal k) * ‖v - z.2‖) := by
    intro k hk
    set r := ρ k with hr
    have hr0 : 0 < r := lt_min (shellScaleLong_pos β hN1 k) (by positivity)
    have hrτ : r ≤ 2 * l := min_le_right _ _
    have hr1 : r ≤ 1 := by nlinarith
    have hψl : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ a b, ‖e.ctx.ψ (t+s) a - e.ctx.ψ (t+s) b‖ ≤
      Λ * ‖a - b‖ := fun s hs a b =>
      capAux_score_lip (fun w => hdiff _ (hsmem' s hs) w)
        (fun w => (capAux_score_bounds (hsc (σ/42) (by positivity) _ (hsmem s hs)) w).2) a b
    have hpc : ∀ w, Continuous fun s => e.ctx.pathAt t s w := fun w =>
      capAux_continuous_path (c := e.vctx) hsh.vctx.char t w
    have hψc : ∀ w, ContinuousOn (fun s => e.ctx.ψ (t + s) (e.ctx.pathAt t s w)) (Set.Icc 0 l) :=
      fun w => cap_continuousOn_psi_path (c := e.vctx) hsh.vctx.char
        (fun τ hτ z => (hdiff τ hτ z).continuousAt) ht hl1 w
    have iU : ∀ w, IntervalIntegrable (fun s => e.ctx.Ukernel (Q k) (t + s)
        (e.ctx.pathAt t s w) (e.ctx.pathAt t s z')) MeasureTheory.volume 0 l := fun w =>
      capAux_intervalIntegrable_Ukernel (c := e.ctx) hpc hgc
        (fun τ hτ z => (hgpos τ hτ z).le) hprob (fun τ hτ z => (hdiff τ hτ z).continuousAt) hψb ht
        hl0.le hl1 (hQc k hk) (hQb k) w z'
    have iG : ∀ w, IntervalIntegrable (fun s => hQ (e.ctx.ψ (t + s)) (Q k)
        (e.ctx.pathAt t s w) (e.ctx.pathAt t s z')) MeasureTheory.volume 0 l := by
      intro w
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hl0.le]
      have hR : Continuous fun s => (e.ctx.pathAt t s w).1 - (e.ctx.pathAt t s z').1 :=
        (continuous_fst.comp (hpc w)).sub (continuous_fst.comp (hpc z'))
      exact ((hψc w).sub (hψc z')).inner ((hQc k hk).comp hR).continuousOn
    -- the centring part moves by `≤ C_p Λ A_Q r ρ l/N` when the paths stay `ρ`-close
    have hLipD : ∀ (w : Phase) (ρ : ℝ),
        (∀ s ∈ Set.Icc (0 : ℝ) l, ‖e.ctx.pathAt t s w - e.ctx.pathAt t s z‖ ≤ ρ) →
        |(e.ctx.primPQ (Q k) N l t w z' -
            e.ctx.primPUncQ (Q k) N l t w z') -
          (e.ctx.primPQ (Q k) N l t z z' -
            e.ctx.primPUncQ (Q k) N l t z z')| ≤
          Cp * Λ * AQ * r * ρ * l / N := by
      intro w ρ hp
      refine capCentreDiff_gen hN1 hl0 (iU w) (iG w) (iU z) (iG z) (fun s hs => ?_)
      rw [Set.uIoc_of_le hl0.le] at hs
      have hs' : s ∈ Set.Icc (0 : ℝ) l := ⟨hs.1.le, hs.2⟩
      have hmem := hsmem s hs'
      have hd' : Differentiable ℝ (e.ctx.ψ (t + s)) := fun w =>
        (hdiff _ (hsmem' s hs') w).comp w ((differentiableAt_const _).prodMk differentiableAt_id)
      have hb := capAux_score_bounds (hsc (σ / 42) (by positivity) (t + s) hmem)
      have hψl : ∀ a b, ‖e.ctx.ψ (t + s) a - e.ctx.ψ (t + s) b‖ ≤ Λ * ‖a - b‖ := fun a b =>
        capAux_score_lip (fun w => hdiff _ (hsmem' s hs') w) (fun w => (hb w).2) a b
      have := hCp e.g (t + s) (hgK _ hmem) (hgfd _ hmem)
        ((hgC2 _ hmem).differentiable (by norm_num)) (fun w => (hgpos _ hmem w).le) (hprob _ hmem)
        (e.ctx.ψ (t + s)) Λ hd'.continuous (hψb _ hmem) hψl (Q k) AQ r hr0
        (by positivity) (hQc k hk) (hQb k) (hQ0 k) (e.ctx.pathAt t s w) (e.ctx.pathAt t s z)
      refine this.trans ?_
      exact mul_le_mul_of_nonneg_left (hp s hs') (by positivity)

    obtain ⟨hx, hv⟩ := pgLocalUncentred (c := e.vctx) hsh.vctx.char hN1 hL0 hl0 hk' hLp hΛ0
      (fun s hs => hψb _ (hsmem s hs)) hψl hψc hr0 hr1 (hQc k hk)
      (by positivity) (hQb k) (hQ0 k) hLQ0 (hQl k hk) z z' hrτ
    have hCM : cTerm Ccentre k ≤ cTerm Ctotal k := by
      dsimp only [cTerm, Ctotal]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          hl0.le) hr0.le) hNpos.le
    have hXM : xTerm Cunc k ≤ xTerm Ctotal k := by
      dsimp only [xTerm, Ctotal]
      split_ifs
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
      · exact le_rfl
    have hVM : vTerm Cunc k ≤ vTerm Ctotal k := by
      dsimp only [vTerm, Ctotal]
      split_ifs
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hl0.le) (by positivity)
      · exact le_rfl
    have hclose (w : Phase) (d : ℝ) (hd : 0 ≤ d)
        (hs : ‖w.1 - z.1‖ + l * ‖w.2 - z.2‖ ≤ d)
        (hv : ‖w.2 - z.2‖ ≤ d) :
        ∀ s ∈ Set.Icc (0 : ℝ) l, ‖e.ctx.pathAt t s w - e.ctx.pathAt t s z‖ ≤ 2 * d := by
      intro s hss
      obtain ⟨ha, hb⟩ := pathAt_sub_le_gen (c := e.vctx) hsh.vctx.char hL0 hl0.le hLl hLl2 hLp w z hss
      rw [norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub]
      change ‖(e.vctx.pathAt t s w).1 - (e.vctx.pathAt t s z).1‖ ≤ 2 * d ∧
        ‖(e.vctx.pathAt t s w).2 - (e.vctx.pathAt t s z).2‖ ≤ 2 * d
      exact ⟨by linarith, by linarith⟩
    have hcDiff (w : Phase) (d : ℝ)
        (hp : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖e.ctx.pathAt t s w - e.ctx.pathAt t s z‖ ≤ 2 * d) :
        ‖(P k w - U k w) - (P k z - U k z)‖ ≤ cTerm Ctotal k * d := by
      have hh := hLipD w (2*d) hp
      change |(P k w - U k w) - (P k z - U k z)| ≤ _ at hh
      rw [Real.norm_eq_abs]
      refine hh.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hCM ?_))
      · dsimp [cTerm, Ccentre]; rw [hΛ]; ring
      · have hb := hp 0 ⟨le_rfl, hl0.le⟩
        linarith [(norm_nonneg (e.ctx.pathAt t 0 w - e.ctx.pathAt t 0 z))]
    have hcomb (w : Phase) (d c₁ c₂ : ℝ)
        (hU : ‖U k w - U k z‖ ≤ c₁ * d)
        (hc : ‖(P k w - U k w) - (P k z - U k z)‖ ≤ c₂ * d) :
        ‖P k w - P k z‖ ≤ (c₁ + c₂) * d := by
      rw [show P k w - P k z = (U k w - U k z) + ((P k w - U k w) - (P k z - U k z)) by ring]
      exact (norm_add_le _ _).trans ((add_le_add hU hc).trans_eq (by ring))
    constructor
    · filter_upwards [hx] with x hx
      apply hcomb
      · refine hx.trans (mul_le_mul_of_nonneg_right (?_ : _ ≤ xTerm Ctotal k) (norm_nonneg _))
        refine (le_of_eq ?_).trans hXM
        dsimp only [xTerm, Cunc]
        rw [hΛ]
        change (if ∃ s ∈ Set.Icc (0 : ℝ) l, ‖e.ctx.relPos t s z z'‖ ≤ 2 * ρ k then _ else 0) = _
        split_ifs <;> ring
      · exact hcDiff (x, z.2) _ (hclose _ _ (norm_nonneg _) (by simp) (by simp))
    · filter_upwards [hv] with v hv
      apply hcomb
      · refine hv.trans (mul_le_mul_of_nonneg_right (?_ : _ ≤ vTerm Ctotal k) (norm_nonneg _))
        refine (le_of_eq ?_).trans hVM
        dsimp only [vTerm, Cunc]
        rw [hΛ]
        change (if ∃ s ∈ Set.Icc (0 : ℝ) l, ‖e.ctx.relPos t s z z'‖ ≤ 2 * ρ k then _ else 0) = _
        split_ifs <;> ring
      · exact hcDiff (z.1, v) _ (hclose _ _ (norm_nonneg _)
          (by simpa using mul_le_of_le_one_left (norm_nonneg (v - z.2)) hl1.le) le_rfl)
  have hCtotal : 0 ≤ Ctotal := add_nonneg hCunc hCcentre
  have hx0 (k : ℕ) : 0 ≤ xTerm Ctotal k + cTerm Ctotal k := by
    have hρ : 0 < ρ k := lt_min (shellScaleLong_pos β hN1 k) (by positivity)
    dsimp only [xTerm, cTerm]; split_ifs <;> positivity
  have hv0 (k : ℕ) : 0 ≤ vTerm Ctotal k + cTerm Ctotal k := by
    have hρ : 0 < ρ k := lt_min (shellScaleLong_pos β hN1 k) (by positivity)
    dsimp only [vTerm, cTerm]; split_ifs <;> positivity
  change ‖e.gP N l t z z'‖ ≤ (∑ k ∈ I, (vTerm Ctotal k + cTerm Ctotal k)) ∧
    ‖e.hP N l t z z'‖ ≤ (∑ k ∈ I, (xTerm Ctotal k + cTerm Ctotal k))
  constructor
  · unfold PairEnv.gP gradV
    apply norm_gradient_le_of_lip (Finset.sum_nonneg fun k _ => hv0 k)
    filter_upwards [(Filter.eventually_all_finset I).mpr (fun k hk => (hpair k hk).2)] with v hv
    rw [hsum, hsum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hv)
  · unfold PairEnv.hP gradX
    apply norm_gradient_le_of_lip (Finset.sum_nonneg fun k _ => hx0 k)
    filter_upwards [(Filter.eventually_all_finset I).mpr (fun k hk => (hpair k hk).1)] with x hx
    rw [hsum, hsum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hx)
/-! ### Scale facts -/

theorem pg_lScale_pos {N : ℕ} (hN : 1 ≤ N) : 0 < lScale N :=
  lt_of_lt_of_le one_pos (lScale_one_le hN)

theorem pg_cutoff_pos (β : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < cutoffScale β N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

theorem pg_tau_pos (β κ : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < tauLong β κ N :=
  Real.rpow_pos_of_pos (pg_lScale_pos hN) _

/-- `τ ≤ 1`. -/
theorem pg_tau_le_one {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ) {N : ℕ}
    (hN : 1 ≤ N) : tauLong β κ N ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (lScale_one_le hN)
    (by linarith [gammaExp_pos hβ.1 hκ])

/-- `ε ≤ τ`. -/
theorem pg_cutoff_le_tau {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    cutoffScale β N ≤ tauLong β κ N :=
  (cutoffScale_le_mLong hβ hκ hN).trans (mLong_le_tauLong hβ hκ.1 hN)

/-- `N ε² ≤ 1` (`β ≥ 1/2`). -/
theorem pg_N_eps_sq_le_one {β : ℝ} (hβ : 1 / 2 ≤ β) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * cutoffScale β N ^ 2 ≤ 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hε2 : cutoffScale β N ^ 2 ≤ (N : ℝ)⁻¹ := by
    unfold cutoffScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by push_cast; linarith)
  calc (N : ℝ) * cutoffScale β N ^ 2 ≤ N * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hε2 hNpos.le
    _ = 1 := mul_inv_cancel₀ hNpos.ne'

/-- `N τ r_0² = 1`. -/
theorem pg_N_tau_r0_sq (β κ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * tauLong β κ N * r0Long β κ N ^ 2 = 1 := by
  have h0 : 0 < (N : ℝ) * tauLong β κ N := mul_pos (by exact_mod_cast hN) (pg_tau_pos β κ hN)
  unfold r0Long
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
  norm_num
  exact Real.rpow_neg_one _ ▸ mul_inv_cancel₀ h0.ne'

/-- `ε ≤ r_0`. -/
theorem pg_cutoff_le_r0 {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ) {N : ℕ}
    (hN : 1 ≤ N) : cutoffScale β N ≤ r0Long β κ N := by
  have hε := pg_cutoff_pos β hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hτ := pg_tau_pos β κ hN
  have hr0 : 0 < r0Long β κ N := Real.rpow_pos_of_pos (mul_pos hNpos hτ) _
  have h1 := pg_N_tau_r0_sq β κ hN
  have h2 := pg_N_eps_sq_le_one hβ.1 hN
  have h3 := pg_tau_le_one hβ hκ hN
  refine le_of_sq_le_sq ?_ hr0.le
  -- `ε² ≤ r_0²` from `N τ ε² ≤ 1 = N τ r_0²`
  have : (N : ℝ) * tauLong β κ N * cutoffScale β N ^ 2 ≤ (N : ℝ) * tauLong β κ N * r0Long β κ N ^ 2 := by
    rw [h1]
    calc (N : ℝ) * tauLong β κ N * cutoffScale β N ^ 2 =
          tauLong β κ N * ((N : ℝ) * cutoffScale β N ^ 2) := by ring
      _ ≤ 1 * 1 := mul_le_mul h3 h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  exact le_of_mul_le_mul_left this (mul_pos hNpos hτ)

/-- `1 ≤ M`. -/
theorem pg_one_le_MLong {β : ℝ} (hβ : 1 / 2 ≤ β) {N : ℕ} (hN : 1 ≤ N) : 1 ≤ MLong β N := by
  unfold MLong
  have hpos : 0 < (N : ℝ) * cutoffScale β N ^ 2 := by
    have := pg_cutoff_pos β hN
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  rw [one_le_inv₀ hpos]
  exact pg_N_eps_sq_le_one hβ hN

/-! ### The shells -/

/-- `ρ_k ≥ ε`. -/
theorem pg_cutoff_le_rho {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    cutoffScale β N ≤ rhoShell β κ N k := by
  unfold rhoShell shellScaleLong
  refine le_min ?_ ?_
  · have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have := pg_cutoff_pos β hN
    nlinarith
  · linarith [pg_cutoff_le_tau hβ hκ hN, pg_tau_pos β κ hN]

/-- `ρ_k ≤ 2τ`. -/
theorem pg_rho_le {β κ : ℝ} (N k : ℕ) : rhoShell β κ N k ≤ 2 * tauLong β κ N := min_le_right _ _

/-- `2^K ε < 4τ`. -/
theorem pg_shell_last_lt {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    shellScaleLong β N (shellCountLong β κ N) < 4 * tauLong β κ N := by
  have hε := pg_cutoff_pos β hN
  have hτ := pg_tau_pos β κ hN
  have hy : 1 ≤ 2 * tauLong β κ N / cutoffScale β N := by
    rw [le_div_iff₀ hε]; linarith [pg_cutoff_le_tau hβ hκ hN]
  have hx0 : 0 ≤ Real.logb 2 (2 * tauLong β κ N / cutoffScale β N) :=
    Real.logb_nonneg (by norm_num) hy
  have hlt := Nat.ceil_lt_add_one hx0
  unfold shellScaleLong shellCountLong
  set x := Real.logb 2 (2 * tauLong β κ N / cutoffScale β N) with hx
  have h1 : (2 : ℝ) ^ (⌈x⌉₊ : ℕ) < 2 ^ (x + 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
  have h2 : (2 : ℝ) ^ (x + 1) = 2 * (2 * tauLong β κ N / cutoffScale β N) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, hx,
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    ring
  rw [h2] at h1
  calc (2 : ℝ) ^ ⌈x⌉₊ * cutoffScale β N <
        2 * (2 * tauLong β κ N / cutoffScale β N) * cutoffScale β N :=
        mul_lt_mul_of_pos_right h1 hε
    _ = 4 * tauLong β κ N := by field_simp; ring

/-- `∑_{k ≤ K} ρ_k ≤ 8 τ`. -/
theorem pg_sum_rho_le {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (shellCountLong β κ N + 1), rhoShell β κ N k ≤ 8 * tauLong β κ N := by
  have hlast := pg_shell_last_lt hβ hκ hN
  set K := shellCountLong β κ N
  have hε := pg_cutoff_pos β hN
  have h1 : ∑ k ∈ Finset.range (K + 1), rhoShell β κ N k ≤
      ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k * cutoffScale β N :=
    Finset.sum_le_sum fun k _ => min_le_left _ _
  have h2 : ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k * cutoffScale β N =
      ((2 : ℝ) ^ (K + 1) - 1) * cutoffScale β N := by
    rw [← Finset.sum_mul, geom_sum_eq (by norm_num)]
    norm_num
  have h3 : ((2 : ℝ) ^ (K + 1) - 1) * cutoffScale β N ≤ 2 * ((2 : ℝ) ^ K * cutoffScale β N) := by
    rw [pow_succ]; nlinarith
  unfold shellScaleLong at hlast
  linarith

/-- The number of shells: `K + 1 ≤ 5 log N` (`N ≥ 3`). -/
theorem pg_shellCount_le {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 3 ≤ N) :
    (((shellCountLong β κ N + 1 : ℕ)) : ℝ) ≤ 5 * Real.log N := by
  have hN1 : 1 ≤ N := by omega
  have hε := pg_cutoff_pos β hN1
  have hτ := pg_tau_pos β κ hN1
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNp]
    have := Real.exp_one_lt_d9
    linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hy : 1 ≤ 2 * tauLong β κ N / cutoffScale β N := by
    rw [le_div_iff₀ hε]; linarith [pg_cutoff_le_tau hβ hκ hN1]
  have hx0 : 0 ≤ Real.logb 2 (2 * tauLong β κ N / cutoffScale β N) :=
    Real.logb_nonneg (by norm_num) hy
  have hlt := Nat.ceil_lt_add_one hx0
  unfold shellCountLong
  set x := Real.logb 2 (2 * tauLong β κ N / cutoffScale β N) with hx
  have hyle : 2 * tauLong β κ N / cutoffScale β N ≤ 2 * N := by
    rw [div_le_iff₀ hε]
    have hτ1 := pg_tau_le_one hβ hκ.1 hN1
    have hNe : (N : ℝ) * cutoffScale β N ≥ 1 := by
      have h3 : (N : ℝ) ^ (-1 : ℝ) ≤ cutoffScale β N := by
        unfold cutoffScale
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith [hβ.2])
      rw [Real.rpow_neg_one] at h3
      calc (1 : ℝ) = N * (N : ℝ)⁻¹ := (mul_inv_cancel₀ hNp.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hNp.le
    nlinarith
  have hxle : x ≤ (Real.log 2 + Real.log N) / Real.log 2 := by
    rw [hx, Real.logb]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    calc Real.log (2 * tauLong β κ N / cutoffScale β N) ≤ Real.log (2 * N) :=
          Real.log_le_log (by positivity) hyle
      _ = Real.log 2 + Real.log N := Real.log_mul (by norm_num) hNp.ne'
  have hx2 : x ≤ 1 + 2 * Real.log N := by
    refine hxle.trans ?_
    rw [add_div, div_self (by linarith)]
    have : Real.log N / Real.log 2 ≤ 2 * Real.log N := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  push_cast
  linarith

/-- `log N ≤ C L^σ` (`N ≥ 3`). -/
theorem pg_log_le_lScale {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N → Real.log N ≤ C * lScale N ^ σ := by
  obtain ⟨C, hC, H⟩ := log_sq_le_lScale hσ
  refine ⟨C, hC, fun N hN => ?_⟩
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNp]
    have := Real.exp_one_lt_d9
    linarith
  refine le_trans ?_ (H N (by omega))
  nlinarith

/-! ### The visit step -/

/-- `H` is symmetric. -/
theorem PairEnv.Hvis_symm (e : PairEnv) (N : ℕ) (t : ℝ) (z z' : Phase) :
    e.Hvis N t z z' = e.Hvis N t z' z := by
  have : e.Iint N t z z' = e.Iint N t z' z := by
    unfold PairEnv.Iint
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [e.ctx.norm_relPos_swap t s z z']
  unfold PairEnv.Hvis
  rw [this]

/-- `H ≥ 0` (copy of `PairEnv.Hvis_nonneg`, which is downstream). -/
theorem PairEnv.Hvis_nonneg_aux (e : PairEnv) (N : ℕ) (t : ℝ) (z z' : Phase) :
    0 ≤ e.Hvis N t z z' := by
  by_cases hN : 1 ≤ N
  · have hτ := pg_tau_pos e.β e.κ hN
    have hI : 0 ≤ e.Iint N t z z' := by
      unfold PairEnv.Iint
      refine intervalIntegral.integral_nonneg ?_ fun s _ => ?_
      · have : 0 ≤ Real.log N ^ 2 := sq_nonneg _
        nlinarith
      · positivity
    unfold PairEnv.Hvis
    positivity
  · have : N = 0 := by omega
    subst this
    have hI : 0 ≤ e.Iint 0 t z z' := by
      unfold PairEnv.Iint
      simp [tauLong, lScale]
    unfold PairEnv.Hvis
    positivity

/-- Arithmetic of one shell with a visit: visit bound `min(1, r_0²/(2ρ)²)/u ≤ C_v H` gives
`c a/(N ρ² u) ≤ 4 c max(C_v,1) a M H`. -/
theorem pg_visit_term_le {c a ε r0 ρ N u H Cv : ℝ} {V : Prop} [Decidable V] (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hN : 0 < N) (hε : 0 < ε) (hεr0 : ε ≤ r0) (hερ : ε ≤ ρ) (hu : 1 ≤ u)
    (hH : 0 ≤ H) (hvis : V → min 1 (r0 ^ 2 / (2 * ρ) ^ 2) / u ≤ Cv * H) :
    (if V then c * a / (N * ρ ^ 2 * u) else 0) ≤ 4 * c * max Cv 1 * a * (N * ε ^ 2)⁻¹ * H := by
  have hρ : 0 < ρ := lt_of_lt_of_le hε hερ
  have hC' : 0 < max Cv 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  split_ifs with hV
  · have h1 := hvis hV
    have hH' : (1 / max Cv 1) * min 1 (r0 ^ 2 / (2 * ρ) ^ 2) / u ≤ H := by
      have h2 : Cv * H ≤ max Cv 1 * H := mul_le_mul_of_nonneg_right (le_max_left _ _) hH
      have h3 : min 1 (r0 ^ 2 / (2 * ρ) ^ 2) / u ≤ max Cv 1 * H := h1.trans h2
      rw [div_mul_eq_mul_div, one_mul, div_div, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by linarith)] at h3
      nlinarith
    have := visit_shell_arith (C := 4 * c) (c₈ := 1 / max Cv 1) (τ := a) (N := N) (ε := ε)
      (r₀ := r0) (ρ := 2 * ρ) (r := 2 * ρ) (U := u) (H := H) (by positivity)
      (by positivity) ha hN hε hεr0 (by linarith) le_rfl hu hH'
    calc c * a / (N * ρ ^ 2 * u) = 4 * c * a / (N * (2 * ρ) ^ 2 * u) := by
          field_simp; ring
      _ ≤ 4 * c / (1 / max Cv 1) * a * (N * ε ^ 2)⁻¹ * H := this
      _ = _ := by field_simp
  · have : 0 ≤ 4 * c * max Cv 1 * a * (N * ε ^ 2)⁻¹ * H := by positivity
    exact this

/-- Closing arithmetic: `(K+1) ≤ 5 C_l L^{σ/2}` and `c = C_c L^{σ/2}` give a bound with `L^σ`. -/
theorem pg_orient {Y cnt Lh Ls Cl Cc Cp τ Mv H Nn a : ℝ}
    (hY : Y ≤ cnt * (4 * (Cc * Lh) * Cp * a * Mv * H) + 8 * (Cc * Lh) * τ ^ 2 / Nn)
    (hcnt : cnt ≤ 5 * (Cl * Lh)) (hCc : 0 ≤ Cc) (hCp : 0 ≤ Cp) (hLh : 0 ≤ Lh) (hLs : Lh ≤ Ls)
    (hLL : Lh * Lh = Ls) (hCl : 0 ≤ Cl) (ha : 0 ≤ a) (hM : 0 ≤ Mv) (hH : 0 ≤ H) (hN : 0 < Nn) :
    Y ≤ Ls * ((20 * Cl * Cc * Cp) * (a * Mv * H) + 8 * Cc * τ ^ 2 / Nn) := by
  have h0 : 0 ≤ 4 * (Cc * Lh) * Cp * a * Mv * H := by positivity
  have h1 : cnt * (4 * (Cc * Lh) * Cp * a * Mv * H) ≤
      5 * (Cl * Lh) * (4 * (Cc * Lh) * Cp * a * Mv * H) :=
    mul_le_mul_of_nonneg_right hcnt h0
  have h2 : 5 * (Cl * Lh) * (4 * (Cc * Lh) * Cp * a * Mv * H) =
      Ls * ((20 * Cl * Cc * Cp) * (a * Mv * H)) := by rw [← hLL]; ring
  have h3 : 8 * (Cc * Lh) * τ ^ 2 / Nn ≤ Ls * (8 * Cc * τ ^ 2 / Nn) := by
    have : 8 * (Cc * Lh) * τ ^ 2 / Nn = Lh * (8 * Cc * τ ^ 2 / Nn) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hLs (by positivity)
  nlinarith

/-- **Shell sum with visits** (deterministic part of `active_pair_g/h`): a bound by the shell
majorants of `ShellGradStatement` (`a = τ` or `1`) is `≤ (K+1) 4 c C' a M H + 8 c τ²/N`. -/
theorem PairEnv.shell_bound (e : PairEnv)
    (hβ : e.β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : e.κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ}
    (hN : 1 ≤ N) (t : ℝ) (z z' : Phase) {c a Cv Y : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hCv : ∀ r : ℝ, cutoffScale e.β N ≤ r → r ≤ 4 * tauLong e.β e.κ N →
      (∃ s ∈ Set.Icc (0 : ℝ) (tauLong e.β e.κ N), ‖e.ctx.relPos t s z z'‖ ≤ r) →
        min 1 (r0Long e.β e.κ N ^ 2 / r ^ 2) / angleBr (z.2 - z'.2) ≤ Cv * e.Hvis N t z z')
    (hY : Y ≤ ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
      ((if ∃ s ∈ Set.Icc (0 : ℝ) (tauLong e.β e.κ N),
          ‖e.ctx.relPos t s z z'‖ ≤ 2 * rhoShell e.β e.κ N k then
        c * a / (N * rhoShell e.β e.κ N k ^ 2 * angleBr (z.2 - z'.2)) else 0) +
        c * tauLong e.β e.κ N * rhoShell e.β e.κ N k / N)) :
    Y ≤ ((shellCountLong e.β e.κ N + 1 : ℕ) : ℝ) *
        (4 * c * max Cv 1 * a * MLong e.β N * e.Hvis N t z z') + 8 * c * tauLong e.β e.κ N ^ 2 / N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hε := pg_cutoff_pos e.β hN
  have hτ := pg_tau_pos e.β e.κ hN
  have hH0 := e.Hvis_nonneg_aux N t z z'
  rw [Finset.sum_add_distrib] at hY
  have t1 : ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
      (if ∃ s ∈ Set.Icc (0 : ℝ) (tauLong e.β e.κ N),
          ‖e.ctx.relPos t s z z'‖ ≤ 2 * rhoShell e.β e.κ N k then
        c * a / (N * rhoShell e.β e.κ N k ^ 2 * angleBr (z.2 - z'.2)) else 0) ≤
      ((shellCountLong e.β e.κ N + 1 : ℕ) : ℝ) *
        (4 * c * max Cv 1 * a * MLong e.β N * e.Hvis N t z z') := by
    refine (Finset.sum_le_sum fun k _ => ?_).trans (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    refine pg_visit_term_le (Cv := Cv) (V := ∃ s ∈ Set.Icc (0 : ℝ) (tauLong e.β e.κ N),
          ‖e.ctx.relPos t s z z'‖ ≤ 2 * rhoShell e.β e.κ N k) hc ha hNpos hε
      (pg_cutoff_le_r0 hβ hκ.1 hN) (pg_cutoff_le_rho hβ hκ hN k) (one_le_angleBr _) hH0 ?_ |>.trans
      (le_of_eq (by simp only [MLong]))
    intro hV
    have := hCv (2 * rhoShell e.β e.κ N k)
      (by linarith [pg_cutoff_le_rho hβ hκ hN k]) (by linarith [pg_rho_le (β := e.β) (κ := e.κ) N k]) hV
    exact this
  have t2 : ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
      c * tauLong e.β e.κ N * rhoShell e.β e.κ N k / N ≤ 8 * c * tauLong e.β e.κ N ^ 2 / N := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    calc c * tauLong e.β e.κ N * ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1), rhoShell e.β e.κ N k
        ≤ c * tauLong e.β e.κ N * (8 * tauLong e.β e.κ N) :=
          mul_le_mul_of_nonneg_left (pg_sum_rho_le hβ hκ hN) (by positivity)
      _ = 8 * c * tauLong e.β e.κ N ^ 2 := by ring
  linarith

end CoulombCutoff
