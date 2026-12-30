module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section6.Proofs.PairCapFast
public import ChaosF.Section6.Proofs.PairCapScales

/-! # Job C1 (`mlt_vel`): the relative velocity is controlled by its value at the start.

For two marks `w₀ w₁` the differences `Δx(t) = (φ t s w₀ - φ t s w₁).1`, `Δv(t) = (...).2` satisfy
`Δx' = Δv` and `Δv' = E(x₀) - E(x₁)` with `‖Δv'‖ ≤ Cf ‖Δx‖` (`repulsive_field_lipschitz`).
With `M = sup_{[α,θ]} |Δv|` one gets `|Δx(v)| ≤ r + M τ` and `|Δv(v)| ≤ |Δv(α)| + Cf τ (r + M τ)` on `[α,θ]`,
hence `M ≤ u + Cf τ² (u + M)`; `Cf τ² ≤ 1/4` for large `N` gives `M ≤ 2u`.
-/

@[expose] public section

namespace ChaosF.Proofs

open S6 Set

/-- The scale `τ = scTau N` satisfies `Cf τ² ≤ 1/4` for large `N` (any real `Cf`). -/
theorem mlt_small_tau (Cf : ℝ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, Cf * scTau N ^ 2 ≤ 1 / 4 := by
  obtain ⟨N₀, hN₀⟩ := cap_small_power (100194 * eta) (1 / (4 * max 1 Cf))
    (by unfold eta; norm_num) (by have h1 : (0 : ℝ) < max 1 Cf := lt_of_lt_of_le one_pos (le_max_left _ _); exact one_div_pos.2 (by linarith))
  refine ⟨N₀, fun N hN => ?_⟩
  have hτ : scTau N = (N : ℝ) ^ (-(100194 * eta)) := by
    unfold scTau powScale; congr 1; push_cast; ring
  have hle : scTau N ≤ 1 / (4 * max 1 Cf) := by rw [hτ]; exact hN₀ N hN
  have hpos : 0 ≤ scTau N := by rw [hτ]; exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hm1 : (1 : ℝ) ≤ max 1 Cf := le_max_left _ _
  have hmC : Cf ≤ max 1 Cf := le_max_right _ _
  have hm0 : 0 < max 1 Cf := lt_of_lt_of_le one_pos hm1
  have h4 : max 1 Cf * (1 / (4 * max 1 Cf)) = 1 / 4 := by field_simp [hm0.ne']
  have hmτ : max 1 Cf * scTau N ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hle hm0.le
    rw [h4] at this; exact this
  have h1 : Cf * scTau N ^ 2 ≤ max 1 Cf * scTau N ^ 2 := mul_le_mul_of_nonneg_right hmC (sq_nonneg _)
  have h2 : max 1 Cf * scTau N * scTau N ≤ 1 / 4 * scTau N := mul_le_mul_of_nonneg_right hmτ hpos
  have h3 : scTau N ≤ max 1 Cf * scTau N := le_mul_of_one_le_left hpos hm1
  nlinarith

/-- **Job C1 `mlt_vel`**: for a setup `F`, two marks `w₀ w₁` and a time `t ∈ [α,θ]`, the velocity difference at `t`
is at most twice `u = max (r/τ) |Δv(α)|`, where `r = max R |Δx(t)|`, once `N ≥ N₀` (`N₀` depends on the
constants only). -/
theorem mlt_vel (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (R : ℝ) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (s : ℝ) (N : ℕ), F.Setup s P Bs T pad Cf cf N → N₀ ≤ N →
      ∀ (w₀ w₁ : Phase) (t : ℝ), t ∈ Icc F.α F.θ → ∀ r u : ℝ,
        r = max R ‖(F.E.φ t s w₀ - F.E.φ t s w₁).1‖ →
        u = max (r / scTau N) ‖(F.E.φ F.α s w₀ - F.E.φ F.α s w₁).2‖ →
        ‖(F.E.φ t s w₀ - F.E.φ t s w₁).2‖ ≤ 2 * u := by
  obtain ⟨N₀, hN₀⟩ := mlt_small_tau Cf
  refine ⟨N₀, fun F s N h hN w₀ w₁ t ht r u hr hu => ?_⟩
  simp only [Prod.fst_sub, Prod.snd_sub] at hr hu ⊢
  have hq : Cf * scTau N ^ 2 ≤ 1 / 4 := hN₀ N hN
  have hp := h.env.data.pad_pos
  have hCf : 0 ≤ Cf := h.env.data.C_pos.le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have hτpos : 0 < scTau N := by unfold scTau powScale; exact Real.rpow_pos_of_pos hN0 _
  have hwin : ∀ v ∈ Icc F.α F.θ, v ∈ paddedWindow F.E.T pad := fun v hv =>
    ⟨by linarith [h.ok.start, hv.1], by linarith [h.ok.stop, hv.2]⟩
  have hd : ∀ (w : Phase) (v : ℝ), v ∈ Icc F.α F.θ →
      HasDerivAt (fun u => F.E.φ u s w) ((F.E.φ v s w).2, RepulsiveChaos.E F.E.f v (F.E.φ v s w).1) v :=
    fun w v hv => h.env.flow.deriv s (hwin s h.mem) v (hwin v hv) w
  have hx : ∀ (w : Phase) (v : ℝ), v ∈ Icc F.α F.θ →
      HasDerivAt (fun u => (F.E.φ u s w).1) (F.E.φ v s w).2 v := fun w v hv =>
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hd w v hv)
  have hy : ∀ (w : Phase) (v : ℝ), v ∈ Icc F.α F.θ →
      HasDerivAt (fun u => (F.E.φ u s w).2) (RepulsiveChaos.E F.E.f v (F.E.φ v s w).1) v := fun w v hv =>
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hd w v hv)
  have hXd : ∀ v ∈ Icc F.α F.θ, HasDerivAt (fun u => (F.E.φ u s w₀).1 - (F.E.φ u s w₁).1)
      ((F.E.φ v s w₀).2 - (F.E.φ v s w₁).2) v := fun v hv => (hx w₀ v hv).sub (hx w₁ v hv)
  have hVd : ∀ v ∈ Icc F.α F.θ, HasDerivAt (fun u => (F.E.φ u s w₀).2 - (F.E.φ u s w₁).2)
      (RepulsiveChaos.E F.E.f v (F.E.φ v s w₀).1 - RepulsiveChaos.E F.E.f v (F.E.φ v s w₁).1) v :=
    fun v hv => (hy w₀ v hv).sub (hy w₁ v hv)
  have hL : ∀ v ∈ Icc F.α F.θ, ∀ a b : Pos,
      ‖RepulsiveChaos.E F.E.f v a - RepulsiveChaos.E F.E.f v b‖ ≤ Cf * ‖a - b‖ := fun v hv a b =>
    dns_repulsive_field_lipschitz h.env.data (hwin v hv) a b
  have hdist : ∀ x ∈ Icc F.α F.θ, ∀ y ∈ Icc F.α F.θ, ‖x - y‖ ≤ scTau N := fun x hx' y hy' => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2, h.ok.length]
  have hVc : ContinuousOn (fun u => ‖(F.E.φ u s w₀).2 - (F.E.φ u s w₁).2‖) (Icc F.α F.θ) :=
    fun v hv => ((hVd v hv).continuousAt.norm).continuousWithinAt
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨F.α, ⟨le_rfl, h.ok.order⟩⟩ hVc
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ‖(F.E.φ m s w₀).2 - (F.E.φ m s w₁).2‖ := ⟨_, rfl⟩
  have hVM : ∀ v ∈ Icc F.α F.θ, ‖(F.E.φ v s w₀).2 - (F.E.φ v s w₁).2‖ ≤ M := fun v hv => by
    rw [hMdef]; exact (isMaxOn_iff.1 hmax) v hv
  have hM0 : 0 ≤ M := by rw [hMdef]; exact norm_nonneg _
  have hX0 : ‖(F.E.φ t s w₀).1 - (F.E.φ t s w₁).1‖ ≤ r := by rw [hr]; exact le_max_right _ _
  have hVα : ‖(F.E.φ F.α s w₀).2 - (F.E.φ F.α s w₁).2‖ ≤ u := by rw [hu]; exact le_max_right _ _
  have hru : r ≤ u * scTau N := by
    have : r / scTau N ≤ u := by rw [hu]; exact le_max_left _ _
    exact (div_le_iff₀ hτpos).1 this
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _) hX0
  have hu0 : 0 ≤ u := le_trans (norm_nonneg _) hVα
  -- the position difference stays within `r + M τ` on the interval
  have hXm : ∀ x ∈ Icc F.α F.θ, ‖(F.E.φ x s w₀).1 - (F.E.φ x s w₁).1‖ ≤ r + M * scTau N := by
    intro x hx'
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => (F.E.φ v s w₀).1 - (F.E.φ v s w₁).1)
      (f' := fun v => (F.E.φ v s w₀).2 - (F.E.φ v s w₁).2)
      (s := Icc F.α F.θ) (C := M) (fun v hv => (hXd v hv).hasDerivWithinAt) hVM
      (convex_Icc _ _) ht hx'
    have h2 := hdist x hx' t ht
    have h3 := mul_le_mul_of_nonneg_left h2 hM0
    have h4 := norm_le_insert' ((F.E.φ x s w₀).1 - (F.E.φ x s w₁).1) ((F.E.φ t s w₀).1 - (F.E.φ t s w₁).1)
    linarith
  -- the field along the interval is bounded by `Cf (r + M τ)`
  have hAb : ∀ x ∈ Icc F.α F.θ,
      ‖RepulsiveChaos.E F.E.f x (F.E.φ x s w₀).1 - RepulsiveChaos.E F.E.f x (F.E.φ x s w₁).1‖
        ≤ Cf * (r + M * scTau N) := fun x hx' =>
    (hL x hx' (F.E.φ x s w₀).1 (F.E.φ x s w₁).1).trans (mul_le_mul_of_nonneg_left (hXm x hx') hCf)
  have hVbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => (F.E.φ v s w₀).2 - (F.E.φ v s w₁).2)
      (f' := fun v => RepulsiveChaos.E F.E.f v (F.E.φ v s w₀).1 - RepulsiveChaos.E F.E.f v (F.E.φ v s w₁).1)
      (s := Icc F.α F.θ) (C := Cf * (r + M * scTau N)) (fun v hv => (hVd v hv).hasDerivWithinAt) hAb
      (convex_Icc _ _) ⟨le_rfl, h.ok.order⟩ hm
  have hmα := hdist m hm F.α ⟨le_rfl, h.ok.order⟩
  have hK0 : 0 ≤ Cf * (r + M * scTau N) :=
    mul_nonneg hCf (add_nonneg hr0 (mul_nonneg hM0 hτpos.le))
  have hKm := mul_le_mul_of_nonneg_left hmα hK0
  have e1 : Cf * (r + M * scTau N) * scTau N = Cf * r * scTau N + (Cf * scTau N ^ 2) * M := by ring
  have e2 : Cf * r * scTau N ≤ Cf * (u * scTau N) * scTau N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hru hCf) hτpos.le
  have e3 : Cf * (u * scTau N) * scTau N = (Cf * scTau N ^ 2) * u := by ring
  have e4 : (Cf * scTau N ^ 2) * u ≤ (1 / 4) * u := mul_le_mul_of_nonneg_right hq hu0
  have e5 : (Cf * scTau N ^ 2) * M ≤ (1 / 4) * M := mul_le_mul_of_nonneg_right hq hM0
  have hMle : ‖(F.E.φ m s w₀).2 - (F.E.φ m s w₁).2‖ ≤
      ‖(F.E.φ F.α s w₀).2 - (F.E.φ F.α s w₁).2‖ + ‖(F.E.φ m s w₀).2 - (F.E.φ m s w₁).2 -
        ((F.E.φ F.α s w₀).2 - (F.E.φ F.α s w₁).2)‖ := norm_le_insert' _ _
  have hfin := hVM t ht
  rw [← hMdef] at hMle
  linarith [hVbd, hKm, e1, e2, e3, e4, e5, hMle, hfin, hVα]

end ChaosF.Proofs
