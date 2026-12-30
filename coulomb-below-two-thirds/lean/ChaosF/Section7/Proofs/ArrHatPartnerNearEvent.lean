module

public import ChaosF.Section7.Proofs.ArrHatPartnerNearGeom

/-! # The two short-window events for translated fine partners -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7

noncomputable def arr_hat_partner_end {N : ℕ} (L : Restart N) (κ r u : ℝ) : ℝ :=
  min L.T' (L.I.b + (16+4*κ)*r/u)

theorem arr_hat_partner_short_mem {N : ℕ} {F : Pred} (L : Restart N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf Λ κ r z u : ℝ)
    (hS : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hκ : 0 ≤ κ) (hR : 0 < scRf N) (hu0 : 0 < u)
    (hrR : r ≤ scRf N) (hzr : z ≤ r)
    (hcf : 2 * Cf * scTau N ≤ scBf N/32)
    (hsmall : 16 * scRf N ≤ scBf N) (hu : scBf N/4 ≤ u)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (χ : ℝ → ℝ) (Zh : Config N) (ξ : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖ ≤ 1)
    (τ : Fin 2 → Fin N) (hguard : arr_hat_Guard F L Bs χ Zh (τ 1) (τ 0))
    (hspd : spd F L false (shift Zh ξ) (τ 0) (τ 1) ≤ 2*u)
    (hf : Fine F L false (shift Zh ξ) (arr_hat_y F L χ Zh (shift Zh ξ)) κ z
      (Icc L.I.b L.T') (τ 0) (τ 1))
    (t₁ : ℝ) (ht₁ : t₁ ∈ Icc L.I.a L.I.b) (t₂ : ℝ) (ht₂ : t₂ ∈ Icc L.I.b L.T')
    (h12 : t₂ - t₁ ≤ (16*r + 4*κ*z)/u)
    (hx : ‖(F.rel L.I.a (shift Zh ξ) (τ 0) (τ 1) t₁).1‖ ≤ 2*r)
    (hy : ‖arr_hat_y F L χ Zh (shift Zh ξ) (τ 0) (τ 1) t₂‖ ≤ κ*z) :
    let L' : Restart N := {L with T' := arr_hat_partner_end L κ r u}
    arr_hat_event F L' Bs χ (κ*z) (arr_hat_partner_precursor F L ((50+12*κ)*scRf N) u) τ (Zh,ξ) ∧
      spd F L' false Zh (τ 1) (τ 0) ≤ 3*u := by
  let Z := shift Zh ξ
  let i := τ 0
  let j := τ 1
  let b' := arr_hat_partner_end L κ r u
  intro L'
  have hlag : t₂ - t₁ ≤ (16+4*κ)*r/u :=
    h12.trans (div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hzr hκ]) hu0.le)
  have hT' : b' ≤ L.T' := min_le_left _ _
  have ht : t₂ ∈ Icc L.I.b b' := ⟨ht₂.1, le_min ht₂.2 (by linarith [ht₁.2])⟩
  have hf' : Fine F L' false Z (arr_hat_y F L' χ Zh Z) κ z (Icc L'.I.b L'.T') i j :=
    ⟨hf.1, hf.2.1, t₂, ht, hy⟩
  have hrev := (hat_tests_fine_symm (F := F) L' χ Zh Z κ z i j _).1 hf'
  have hng := arr_hat_partner_narrow L P Bs T pad Cf cf Λ hS hL χ Zh j i b' hT' hguard
  have hV (t : ℝ) (ht : t ∈ Icc L.I.a F.θ) : ‖(F.rel L.I.a Z i j t).2‖ ≤ 3*u := by
    have h := cap_rel_vel_bound L.I.a Z P Bs T pad Cf cf hS i j t ⟨hL.start.trans ht.1, ht.2⟩
    have hh := norm_sub_norm_le (F.rel L.I.a Z i j t).2 (F.rel L.I.a Z i j F.α).2
    change ‖(F.rel L.I.a Z i j F.α).2‖ ≤ 2*u at hspd
    linarith
  have hdist : ‖(F.rel L.I.a Z i j L.I.b).1‖ ≤ (50+12*κ)*scRf N := by
    have hbθ := hL.suffix.trans hL.stop
    have hh := stg_fix_pos_lip L.I.a Z P Bs T pad Cf cf hS i j (3*u) hV L.I.b
      ⟨hL.order, hbθ⟩ t₁ ⟨ht₁.1, ht₁.2.trans hbθ⟩
    rw [abs_of_nonneg (sub_nonneg.mpr ht₁.2)] at hh
    have hΔ : (L.I.b - t₁)*u ≤ (16+4*κ)*r :=
      (le_div_iff₀ hu0).1 (by linarith [ht₂.1])
    have := norm_le_norm_add_norm_sub' (F.rel L.I.a Z i j L.I.b).1 (F.rel L.I.a Z i j t₁).1
    linarith [mul_le_mul_of_nonneg_left hrR (show 0 ≤ 50+12*κ by linarith)]
  refine ⟨⟨hξ, hng, ?_, ⟨hf.2.1, hspd, hdist⟩⟩, ?_⟩
  · simpa only [arr_hat_visit, arr_hat_y, Fine, one_mul] using hrev
  have hsh := (norm_snd_le _).trans (nc_shift_bound L.I.a P Bs T pad Cf cf hS hexp Zh ξ hξ i j F.α
    ⟨le_rfl, hS.ok.order⟩)
  rw [Prod.snd_sub] at hsh
  have hs := norm_sub_norm_le (F.rel L.I.a Zh i j F.α).2 (F.rel L.I.a Z i j F.α).2
  rw [norm_sub_rev] at hs
  change ‖(F.rel L.I.a Zh j i F.α).2‖ ≤ 3*u
  have hswap : ‖(F.rel L.I.a Zh j i F.α).2‖ = ‖(F.rel L.I.a Zh i j F.α).2‖ := by
    simp only [Pred.rel, Prod.snd_sub, norm_sub_rev]
  rw [hswap]
  change ‖(F.rel L.I.a Z i j F.α).2‖ ≤ 2*u at hspd
  linarith

/-- When the shell exceeds the past radius, the past event alone has sufficient mass. -/
theorem arr_hat_partner_reference_mem {N : ℕ} {F : Pred} (L : Restart N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf Λ κ r z u : ℝ) (hS : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hκ : 0 ≤ κ) (hru : r < z) (hu0 : 0 < u) (hu : scBf N/4 ≤ u)
    (hcf : 2 * Cf * scTau N ≤ scBf N/32) (Z : Config N) (τ : Fin 2 → Fin N)
    (hspd : spd F L false Z (τ 0) (τ 1) ≤ 2*u)
    (t₁ : ℝ) (ht₁ : t₁ ∈ Icc L.I.a L.I.b) (t₂ : ℝ) (ht₂ : L.I.b ≤ t₂)
    (h12 : t₂ - t₁ ≤ (16*r + 4*κ*z)/u)
    (hx : ‖(F.rel L.I.a Z (τ 0) (τ 1) t₁).1‖ ≤ 2*r) :
    (fun i => Z (τ i)) ∈ k2Set (F := F) κ L false r u z := by
  have hz : 0 ≤ z := by
    have h := (norm_nonneg _).trans hx
    linarith
  have hw : (16*r + 4*κ*z)/u ≤ (22+6*κ)*z/u :=
    div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hκ hz]) hu0.le
  have hlag := h12.trans hw
  have hVel := cap_rel_vel_bound L.I.a Z P Bs T pad Cf cf hS (τ 0) (τ 1) t₁
    ⟨hL.start.trans ht₁.1, ht₁.2.trans (hL.suffix.trans hL.stop)⟩
  have hnorm := norm_sub_norm_le
    (F.rel L.I.a Z (τ 0) (τ 1) t₁).2 (F.rel L.I.a Z (τ 0) (τ 1) F.α).2
  change ‖(F.rel L.I.a Z (τ 0) (τ 1) F.α).2‖ ≤ 2*u at hspd
  refine ⟨t₁, ⟨max_le (hL.start.trans ht₁.1) (by linarith), ?_⟩, hx, ?_⟩
  · have := le_max_right F.α (L.I.b - (22+6*κ)*z/u)
    linarith [ht₁.2]
  · change ‖(F.rel L.I.a Z (τ 0) (τ 1) t₁).2‖ ≤ 4*u
    linarith

end ChaosF.Proofs
