module

public import ChaosF.Section6.Proofs.PairCapFast
public import ChaosF.Section7.RestartDefs

/-! # Point B1: the times of a boundary pair (Job STG, tripbrief part 3, point J)

`stg_bdy_time`: if the reference paths of a fast pair meet within `y` during the step (`pr ≤ y`) and the predictor
difference is at most `κ z` at a time `t₂ ∈ [b, T']`, then both times lie within `C (y + κ z)/u` of `b`.
The predictor error is controlled by `stg_bdy_pos` (position error = integral of the velocity error).
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF.S6 ChaosF.S7
open Set Classical

/-- The position component of a reference path has the velocity component as derivative. -/
theorem stg_rel_fst_deriv {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) :
    ∀ t ∈ Icc F.α F.θ, HasDerivAt (fun u => (F.rel s Z i j u).1) (F.rel s Z i j t).2 t := by
  intro t ht
  have hp := h.env.data.pad_pos
  have hwin (u : ℝ) (hu : u ∈ Icc F.α F.θ) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start, hu.1], by linarith [h.ok.stop, hu.2]⟩
  have hi := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
    (h.env.flow.deriv s (hwin s h.mem) t (hwin t ht) (Z i))
  have hk := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
    (h.env.flow.deriv s (hwin s h.mem) t (hwin t ht) (Z j))
  exact hi.sub hk

/-- The predictor error in position: `z_i - z_j - (x_i - x_j)` is the integral of the velocity error from `s`. -/
theorem stg_bdy_pos {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) (t : ℝ) (ht : t ∈ Icc s F.θ) :
    ‖(F.dz s Z i j t).1 - (F.rel s Z i j t).1‖ ≤ 2 * (scRf N / scTau N) * (t - s) := by
  have hd : ∀ u ∈ Icc s F.θ, HasDerivAt (fun v => (F.dz s Z i j v).1 - (F.rel s Z i j v).1)
      ((F.dz s Z i j u).2 - (F.rel s Z i j u).2) u := fun u hu =>
    (cap_pred_deriv s Z P Bs T pad Cf cf h i j u hu).sub (cap_pred_deriv s Z P Bs T pad Cf cf h j i u hu) |>.sub
      (stg_rel_fst_deriv s Z P Bs T pad Cf cf h i j u ⟨le_trans h.mem.1 hu.1, hu.2⟩)
  have hs0 : (F.dz s Z i j s).1 - (F.rel s Z i j s).1 = 0 := by
    have : F.dz s Z i j s = F.rel s Z i j s := by
      simp [Pred.dz, Pred.pred, Pred.corr, Pred.rel]
    rw [this, sub_self]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun v => (F.dz s Z i j v).1 - (F.rel s Z i j v).1)
    (f' := fun v => (F.dz s Z i j v).2 - (F.rel s Z i j v).2) (s := Icc s F.θ)
    (fun u hu => (hd u hu).hasDerivWithinAt)
    (fun u hu => (cap_pred_rel_errors s Z P Bs T pad Cf cf h i j u hu).2) (convex_Icc _ _)
    ⟨le_rfl, h.mem.2⟩ ht
  simp only [hs0, sub_zero] at hmv
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.1)] at hmv
  exact hmv

/-- **Times of a boundary pair** (point B1). Let `s = from' back`. If `pr(i,j) ≤ y` (with `R_∂ ≤ y`, `y > 0`), the
initial relative speed `w ∈ [u, 2u]` with `b_f/4 ≤ u`, and `‖y_{ij}(t₂)‖ ≤ κ z` at `t₂ ∈ [b, T']`, then there is
`t₁ ∈ [a, b]` with `t₂ - t₁ ≤ (11 y + 3 κ z)/u` (so both `t₁ ≥ b - C M/u` and `t₂ ≤ b + C M/u`). -/
theorem stg_bdy_time {F : Pred} {N : ℕ} (L : Restart N) (back : Bool) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf κ y z u : ℝ) (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hκ : 0 ≤ κ) (hz : 0 ≤ z) (hy : 0 < y) (hyR : scRdir N ≤ y)
    (ha1 : L.I.a ∈ Icc F.α F.θ) (hab : L.I.a ≤ L.I.b) (hsa : L.I.a ≤ L.I.from' back)
    (hsb : L.I.from' back ≤ L.I.b) (hbT : L.I.b ≤ L.T') (hTθ : L.T' ≤ F.θ) (hlen : L.I.b - L.I.a ≤ L.I.h)
    (hCf : 2 * Cf * scTau N ≤ scBf N / 32) (hRτ : 2 * (scRf N / scTau N) ≤ scBf N / 16)
    (hRh : scRf N * L.I.h / scTau N ≤ scRdir N)
    (hu : scBf N / 4 ≤ u) (i j : Fin N)
    (hw1 : u ≤ ‖(F.rel (L.I.from' back) Z i j F.α).2‖) (hw2 : ‖(F.rel (L.I.from' back) Z i j F.α).2‖ ≤ 2 * u)
    (hpr : L.I.pr F.E back (Z i) (Z j) ≤ y) (t₂ : ℝ) (ht₂ : t₂ ∈ Icc L.I.b L.T')
    (hf : ‖(F.dz (L.I.from' back) Z i j t₂).1‖ ≤ κ * z) :
    ∃ t₁ ∈ Icc L.I.a L.I.b, t₂ - t₁ ≤ (11 * y + 3 * κ * z) / u := by
  have hN2 : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) hS.two
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hN2
  have hτ : 0 < scTau N := by unfold scTau powScale; exact Real.rpow_pos_of_pos hn0 _
  have hR : 0 < scRf N := by unfold scRf powScale; exact Real.rpow_pos_of_pos hn0 _
  have hB : 0 < scBf N := by unfold scBf powScale; exact Real.rpow_pos_of_pos hn0 _
  have hu0 : 0 < u := lt_of_lt_of_le (by linarith) hu
  have hκz : 0 ≤ κ * z := mul_nonneg hκ hz
  have hρ : 0 ≤ 2 * (scRf N / scTau N) := by positivity
  have ht1ab : L.I.a ≤ L.I.b := hab
  -- the pair reaches within `2y` at some time `t₁` of the step
  have hne : ((fun v => max (F.E.ε N) ‖(F.rel (L.I.from' back) Z i j v).1‖) '' Icc L.I.a L.I.b).Nonempty :=
    ⟨_, L.I.a, ⟨le_rfl, hab⟩, rfl⟩
  obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hvlt⟩ :=
    exists_lt_of_csInf_lt hne (lt_of_le_of_lt hpr (by linarith : y < 2 * y))
  have hrel1 : ‖(F.rel (L.I.from' back) Z i j t₁).1‖ < 2 * y := lt_of_le_of_lt (le_max_right _ _) hvlt
  have ht1' : t₁ ∈ Icc F.α F.θ := ⟨le_trans ha1.1 ht₁.1, le_trans ht₁.2 (le_trans hbT hTθ)⟩
  have ht2' : t₂ ∈ Icc F.α F.θ := ⟨le_trans ha1.1 (le_trans hab ht₂.1), le_trans ht₂.2 hTθ⟩
  have ht2s : t₂ ∈ Icc (L.I.from' back) F.θ := ⟨le_trans hsb ht₂.1, le_trans ht₂.2 hTθ⟩
  have hD0 : 0 ≤ t₂ - t₁ := sub_nonneg.2 (le_trans ht₁.2 ht₂.1)
  -- velocity: stays within `Q = 2 Cf τ` of the initial relative velocity
  have hV := cap_rel_vel_bound (L.I.from' back) Z P Bs T pad Cf cf hS i j
  have hg : ∀ v ∈ Icc F.α F.θ, HasDerivWithinAt
      (fun v => (F.rel (L.I.from' back) Z i j v).1 - (v - t₁) • (F.rel (L.I.from' back) Z i j t₁).2)
      ((F.rel (L.I.from' back) Z i j v).2 - (F.rel (L.I.from' back) Z i j t₁).2) (Icc F.α F.θ) v := by
    intro v hv
    have hL : HasDerivAt (fun x : ℝ => (x - t₁) • (F.rel (L.I.from' back) Z i j t₁).2)
        (F.rel (L.I.from' back) Z i j t₁).2 v := by
      simpa using ((hasDerivAt_id' v).sub_const t₁).smul_const (F.rel (L.I.from' back) Z i j t₁).2
    exact ((stg_rel_fst_deriv _ Z P Bs T pad Cf cf hS i j v hv).sub hL).hasDerivWithinAt
  have hgb : ∀ v ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z i j v).2 - (F.rel (L.I.from' back) Z i j t₁).2‖
      ≤ 2 * (2 * Cf * scTau N) := by
    intro v hv
    have e : (F.rel (L.I.from' back) Z i j v).2 - (F.rel (L.I.from' back) Z i j t₁).2 =
        ((F.rel (L.I.from' back) Z i j v).2 - (F.rel (L.I.from' back) Z i j F.α).2) -
        ((F.rel (L.I.from' back) Z i j t₁).2 - (F.rel (L.I.from' back) Z i j F.α).2) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith [hV v hv, hV t₁ ht1'])
  have hmvg := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hgb (convex_Icc _ _) ht1' ht2'
  simp only [sub_self, zero_smul, sub_zero] at hmvg
  rw [Real.norm_of_nonneg hD0] at hmvg
  -- lower bound for the position difference
  have hsplit : ‖(t₂ - t₁) • (F.rel (L.I.from' back) Z i j t₁).2‖ ≤
      ‖(F.rel (L.I.from' back) Z i j t₂).1 - (F.rel (L.I.from' back) Z i j t₁).1‖ +
        2 * (2 * Cf * scTau N) * (t₂ - t₁) := by
    have e2 : (t₂ - t₁) • (F.rel (L.I.from' back) Z i j t₁).2 =
        ((F.rel (L.I.from' back) Z i j t₂).1 - (F.rel (L.I.from' back) Z i j t₁).1) -
        ((F.rel (L.I.from' back) Z i j t₂).1 - (t₂ - t₁) • (F.rel (L.I.from' back) Z i j t₁).2 -
          (F.rel (L.I.from' back) Z i j t₁).1) := by abel
    rw [e2]
    linarith [norm_sub_le ((F.rel (L.I.from' back) Z i j t₂).1 - (F.rel (L.I.from' back) Z i j t₁).1)
      ((F.rel (L.I.from' back) Z i j t₂).1 - (t₂ - t₁) • (F.rel (L.I.from' back) Z i j t₁).2 -
          (F.rel (L.I.from' back) Z i j t₁).1)]
  have hVw : ‖(F.rel (L.I.from' back) Z i j F.α).2‖ - 2 * Cf * scTau N ≤ ‖(F.rel (L.I.from' back) Z i j t₁).2‖ := by
    have := norm_sub_norm_le (F.rel (L.I.from' back) Z i j F.α).2 (F.rel (L.I.from' back) Z i j t₁).2
    rw [norm_sub_rev] at this
    linarith [hV t₁ ht1']
  have hlow : (t₂ - t₁) * (‖(F.rel (L.I.from' back) Z i j F.α).2‖ - 2 * Cf * scTau N) ≤
      ‖(F.rel (L.I.from' back) Z i j t₂).1 - (F.rel (L.I.from' back) Z i j t₁).1‖ + 2 * (2 * Cf * scTau N) * (t₂ - t₁) := by
    have h1 := mul_le_mul_of_nonneg_left hVw hD0
    have h2 : ‖(t₂ - t₁) • (F.rel (L.I.from' back) Z i j t₁).2‖ = (t₂ - t₁) * ‖(F.rel (L.I.from' back) Z i j t₁).2‖ := by
      rw [norm_smul, Real.norm_of_nonneg hD0]
    linarith
  -- upper bound for the position difference
  have hz2 := stg_bdy_pos (L.I.from' back) Z P Bs T pad Cf cf hS i j t₂ ht2s
  have hup1 : ‖(F.rel (L.I.from' back) Z i j t₂).1‖ ≤ κ * z + 2 * (scRf N / scTau N) * (t₂ - L.I.from' back) := by
    have htri := norm_sub_le (F.dz (L.I.from' back) Z i j t₂).1
      ((F.dz (L.I.from' back) Z i j t₂).1 - (F.rel (L.I.from' back) Z i j t₂).1)
    rw [sub_sub_cancel] at htri
    linarith
  have hts : t₂ - L.I.from' back ≤ (t₂ - t₁) + L.I.h := by linarith [ht₁.2, ht₁.1]
  have hup : ‖(F.rel (L.I.from' back) Z i j t₂).1 - (F.rel (L.I.from' back) Z i j t₁).1‖ ≤
      κ * z + 2 * (scRf N / scTau N) * (t₂ - t₁) + 4 * y := by
    have htri := norm_sub_le (F.rel (L.I.from' back) Z i j t₂).1 (F.rel (L.I.from' back) Z i j t₁).1
    have hm := mul_le_mul_of_nonneg_left hts hρ
    have hRh2 : 2 * (scRf N / scTau N) * L.I.h ≤ 2 * y := by
      have : 2 * (scRf N / scTau N) * L.I.h = 2 * (scRf N * L.I.h / scTau N) := by ring
      rw [this]; linarith
    nlinarith
  -- conclusion
  have hw : u ≤ ‖(F.rel (L.I.from' back) Z i j F.α).2‖ := hw1
  have hcomb : (t₂ - t₁) * (u - 3 * (2 * Cf * scTau N) - 2 * (scRf N / scTau N)) ≤ κ * z + 4 * y := by
    nlinarith
  have hfin : (t₂ - t₁) * (3 * u / 8) ≤ κ * z + 4 * y := by
    have h3 : u - 3 * (2 * Cf * scTau N) - 2 * (scRf N / scTau N) ≥ 3 * u / 8 := by
      linarith
    nlinarith
  refine ⟨t₁, ht₁, ?_⟩
  rw [le_div_iff₀ hu0]
  nlinarith

end ChaosF.Proofs
