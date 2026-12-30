module

public import ChaosF.Section7.Proofs.StgBdyC
public import ChaosF.Section7.Proofs.QDerivativeTime

/-! # Time localization for a translated fine pair and a past boundary encounter -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7

set_option maxHeartbeats 390000 in
/-- A translated suffix hit forces an earlier step encounter within the same time window. -/
theorem arr_hat_partner_time {F : Pred} {N : ℕ} (L : Restart N) (back : Bool) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf κ y z u : ℝ) (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hκ : 0 ≤ κ) (hz : 0 ≤ z) (hy : 0 < y) (hyR : scRdir N ≤ y)
    (ha1 : L.I.a ∈ Icc F.α F.θ) (hab : L.I.a ≤ L.I.b) (hsa : L.I.a ≤ L.I.from' back)
    (hsb : L.I.from' back ≤ L.I.b) (hbT : L.I.b ≤ L.T') (hTθ : L.T' ≤ F.θ) (hlen : L.I.b - L.I.a ≤ L.I.h)
    (hCf : 2 * Cf * scTau N ≤ scBf N / 32) (hRτ : 2 * (scRf N / scTau N) ≤ scBf N / 16)
    (hRh : scRf N * L.I.h / scTau N ≤ scRdir N)
    (hu : scBf N / 4 ≤ u) (i j : Fin N)
    (hw1 : u ≤ ‖(F.rel (L.I.from' back) Z i j F.α).2‖) (hw2 : ‖(F.rel (L.I.from' back) Z i j F.α).2‖ ≤ 2 * u)
    (hpr : L.I.pr F.E back (Z i) (Z j) ≤ y) (t₂ : ℝ) (ht₂ : t₂ ∈ Icc L.I.b L.T')
    (Q : Pos) (hQ : ‖Q‖ ≤ (scBf N / 32) * (t₂ - L.I.b))
    (hf : ‖(F.dz (L.I.from' back) Z i j t₂).1 + Q‖ ≤ κ * z) :
    ∃ t₁ ∈ Icc L.I.a L.I.b, t₂ - t₁ ≤ (16 * y + 4 * κ * z) / u ∧
      ‖(F.rel (L.I.from' back) Z i j t₁).1‖ ≤ 2 * y := by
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
  have htf : t₂ - L.I.b ≤ t₂ - t₁ := by linarith [ht₁.2]
  have hQB : ‖Q‖ ≤ scBf N / 32 * (t₂ - t₁) :=
    hQ.trans (mul_le_mul_of_nonneg_left htf (by positivity))
  have hf0 : ‖(F.dz (L.I.from' back) Z i j t₂).1‖ ≤ κ * z + ‖Q‖ := by
    have h := norm_sub_le ((F.dz (L.I.from' back) Z i j t₂).1 + Q) Q
    rw [add_sub_cancel_right] at h
    exact h.trans (add_le_add hf le_rfl)
  have hup1 : ‖(F.rel (L.I.from' back) Z i j t₂).1‖ ≤ κ * z + ‖Q‖ + 2 * (scRf N / scTau N) * (t₂ - L.I.from' back) := by
    have htri := norm_sub_le (F.dz (L.I.from' back) Z i j t₂).1
      ((F.dz (L.I.from' back) Z i j t₂).1 - (F.rel (L.I.from' back) Z i j t₂).1)
    rw [sub_sub_cancel] at htri
    linarith
  have hts : t₂ - L.I.from' back ≤ (t₂ - t₁) + L.I.h := by linarith [ht₁.2, ht₁.1]
  have hup : ‖(F.rel (L.I.from' back) Z i j t₂).1 - (F.rel (L.I.from' back) Z i j t₁).1‖ ≤
      κ * z + (scBf N / 32 + 2 * (scRf N / scTau N)) * (t₂ - t₁) + 4 * y := by
    have htri := norm_sub_le (F.rel (L.I.from' back) Z i j t₂).1 (F.rel (L.I.from' back) Z i j t₁).1
    have hm := mul_le_mul_of_nonneg_left hts hρ
    have hRh2 : 2 * (scRf N / scTau N) * L.I.h ≤ 2 * y := by
      have : 2 * (scRf N / scTau N) * L.I.h = 2 * (scRf N * L.I.h / scTau N) := by ring
      rw [this]; linarith
    nlinarith
  -- conclusion
  have hw : u ≤ ‖(F.rel (L.I.from' back) Z i j F.α).2‖ := hw1
  have hcomb : (t₂ - t₁) * (u - 3 * (2 * Cf * scTau N) - 2 * (scRf N / scTau N) - scBf N / 32) ≤ κ * z + 4 * y := by
    nlinarith
  have hfin : (t₂ - t₁) * (u / 4) ≤ κ * z + 4 * y := by
    have h3 : u - 3 * (2 * Cf * scTau N) - 2 * (scRf N / scTau N) - scBf N / 32 ≥ u / 4 := by
      linarith
    nlinarith
  refine ⟨t₁, ht₁, ?_, hrel1.le⟩
  rw [le_div_iff₀ hu0]
  nlinarith



/-- The translation is zero at the starting point of its suffix integral. -/
theorem arr_hat_partner_qzero {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ → ℝ)
    (Zh Z : Config N) (i j : Fin N) : Qhat F L χ Zh Z i j L.I.b = 0 := by
  simp [Qhat, dzQ, shiftQ]

/-- A uniform derivative bound gives the required growth from the suffix endpoint. -/
theorem arr_hat_partner_qgrowth {N : ℕ} {F : Pred} (L : Restart N) (χ : ℝ → ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    (hS : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (Zh Z : Config N) (i j : Fin N) (K : ℝ)
    (hK : ∀ u ∈ Icc L.I.b L.T', ‖deriv (Qhat F L χ Zh Z i j) u‖ ≤ K)
    (t : ℝ) (ht : t ∈ Icc L.I.b L.T') :
    ‖Qhat F L χ Zh Z i j t‖ ≤ K * (t - L.I.b) := by
  have hd : ∀ u ∈ Icc L.I.b L.T', HasDerivWithinAt (Qhat F L χ Zh Z i j)
      (deriv (Qhat F L χ Zh Z i j) u) (Icc L.I.b L.T') u := by
    intro u hu
    have h := q_derivative_time L P Bs T pad Cf cf Λ hS hL χ Zh Z i j u hu
    rw [h.deriv]
    exact h.hasDerivWithinAt
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hK (convex_Icc _ _)
    (left_mem_Icc.mpr hL.suffix) ht
  simpa only [arr_hat_partner_qzero, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    using hm

end ChaosF.Proofs
