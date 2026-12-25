module

public import ChaosF.Section7.Proofs.HatErrE

/-! # hat_error pieces (see hatbrief) -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6

/-- **The step error against `\hat J`** (L8760-8800), deterministic: for a regular label with the annulus condition. -/
theorem hat_error_proof (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (hP : P.Ok) (hχ : RadialCutoff χ) : AlongList P Bs T pad Cf cf χ fun {N} F L Z U Λ₂ S₀ S => L.Outer →
    ∀ (Zh : Config N) (ξ : Fin N → Pos), (∀ l, ‖ξ l‖ ≤ 1) → Z L.I.a = shift Zh ξ → U = Uhat F L χ Zh (Z L.I.a) → ∀ i ∈ S, ∀ back, let Zs := Z (L.I.from' back)
      err F L Z U i ≤ Λ₂ * (max 0 (‖jimp F L χ (L.I.from' back) Zs i‖ - T0 L) + Drow F L back Zs i + L.I.h * scRf N + ∑ l ∈ (S₀.erase i).filter (fun l => L.I.pr F.E back (Zs i) (Zs l) ≤ Λ₂ * rr L), bn F L back Zs S₀ i l +
        matT F L back Zs (rr L) S₀ (dvv F L Z) i + ∑ back' : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back' S₀ i) := by
  intro c₀ Cl ml m₁ hc₀
  obtain ⟨K1, hK1, hF⟩ := hte_flow P Bs T pad Cf cf χ
  obtain ⟨K2, hK2, mE, NE, hE⟩ := hte_eJ P Bs T pad Cf cf χ hχ c₀ Cl hc₀ ml m₁
  obtain ⟨K4, hK4, mH, NH, hH⟩ := hte_hat P Bs T pad Cf cf χ hχ c₀ Cl hc₀ ml m₁
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = K1 * (K2 + 2 * K4) + K1 + K2 + K4 := ⟨_, rfl⟩
  have hK124 : 0 ≤ K2 + 2 * K4 := by linarith
  have hC1 : K1 * (K2 + 2 * K4) + K1 ≤ Cc := by
    have := mul_nonneg hK1.le hK124
    linarith
  have hK2C : K2 ≤ Cc := by
    have := mul_nonneg hK1.le hK124
    linarith
  have hK4C : K4 ≤ Cc := by
    have := mul_nonneg hK1.le hK124
    linarith
  have hCpos : 0 < Cc := by linarith
  refine ⟨Cc, hCpos, max mE mH, max (max NE NH) 2, ?_⟩
  intro F N L Z U S₀ S κ c Λ Λ₁ hc hN hS hD
  have hNE : NE ≤ N := le_trans (le_trans (le_max_left NE NH) (le_max_left _ 2)) hN
  have hNH : NH ≤ N := le_trans (le_trans (le_max_right NE NH) (le_max_left _ 2)) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ 2) hN
  have hlog : 1 ≤ logScale N := by
    show 1 ≤ RepulsiveChaos.logScale N
    unfold RepulsiveChaos.logScale
    have h2 : (2:ℝ) ≤ N := by exact_mod_cast hN2
    have he : Real.exp 1 ≤ 2 * (N:ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr he
  have hpE : logScale N ^ mE ≤ logScale N ^ (max mE mH) := pow_le_pow_right₀ hlog (le_max_left _ _)
  have hpH : logScale N ^ mH ≤ logScale N ^ (max mE mH) := pow_le_pow_right₀ hlog (le_max_right _ _)
  have hp1 : 1 ≤ logScale N ^ (max mE mH) := one_le_pow₀ hlog
  have hthE : K2 * logScale N ^ mE ≤ Cc * logScale N ^ (max mE mH) :=
    le_trans (mul_le_mul_of_nonneg_right hK2C (pow_nonneg (by linarith) _))
      (mul_le_mul_of_nonneg_left hpE hCpos.le)
  have hthH : K4 * logScale N ^ mH ≤ Cc * logScale N ^ (max mE mH) :=
    le_trans (mul_le_mul_of_nonneg_right hK4C (pow_nonneg (by linarith) _))
      (mul_le_mul_of_nonneg_left hpH hCpos.le)
  intro hOut Zh ξ hξ hZa hU i hi back
  have hF' := hF F L Z U S₀ S κ c c₀ (Cl * logScale N ^ ml) Λ Λ₁ m₁ Zh ξ hS hOut hD hξ hZa hU i hi back
  have hE' := hE F L Z U S₀ S κ c Λ Λ₁ Zh ξ hc hNE hS hOut hD hξ hZa hU (Cc * logScale N ^ (max mE mH)) hthE i hi back
  have hH' := hH F L Z U S₀ S κ c Λ Λ₁ Zh ξ hc hNH hS hOut hD hξ hZa hU (Cc * logScale N ^ (max mE mH)) hthH i hi back
  have hpr := hte_rproj_sub (T0 L) (hte_T0_nonneg L) (jimp F L χ (L.I.from' back) (Z (L.I.from' back)) i) (jimp F L χ L.I.a Zh i)
  obtain ⟨hD0, hR0, hN0, hM0, hS0⟩ := hte_terms_nonneg P Bs T pad Cf cf χ (Cc * logScale N ^ (max mE mH)) F L Z U S₀ S κ c c₀ (Cl * logScale N ^ ml) Λ Λ₁ m₁ hS hD i back
  have hJ : Jhat F L χ Zh i = rproj (T0 L) (jimp F L χ L.I.a Zh i) := rfl
  rw [hJ] at hF'
  show err F L Z U i ≤ (Cc * logScale N ^ (max mE mH)) * (max 0 (‖jimp F L χ (L.I.from' back) (Z (L.I.from' back)) i‖ - T0 L) +
    Drow F L back (Z (L.I.from' back)) i + L.I.h * scRf N + hteNear F L back Z S₀ (Cc * logScale N ^ (max mE mH)) i +
    matT F L back (Z (L.I.from' back)) (rr L) S₀ (dvv F L Z) i + ∑ back' : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back' S₀ i)
  have hΩC : Cc ≤ Cc * logScale N ^ (max mE mH) := by
    have := mul_le_mul_of_nonneg_left hp1 hCpos.le
    linarith [mul_one Cc]
  have hF2 := hF'
  have hpr2 := hpr
  set Ω := Cc * logScale N ^ (max mE mH) with hΩdef
  set M0 := max 0 (‖jimp F L χ (L.I.from' back) (Z (L.I.from' back)) i‖ - T0 L) with hM0def
  set Dr := Drow F L back (Z (L.I.from' back)) i with hDrdef
  set Nr := hteNear F L back Z S₀ Ω i with hNrdef
  set Mt := matT F L back (Z (L.I.from' back)) (rr L) S₀ (dvv F L Z) i with hMtdef
  set Mi := ∑ back' : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back' S₀ i with hMidef
  set hR := L.I.h * scRf N with hRdef
  set X := ‖hteE F L Z i - jimp F L χ (L.I.from' back) (Z (L.I.from' back)) i‖ with hXdef
  set Y := ‖jimp F L χ (L.I.from' back) (Z (L.I.from' back)) i - rproj (T0 L) (jimp F L χ L.I.a Zh i)‖ with hYdef
  set Z2 := ‖jimp F L χ (L.I.from' back) (Z (L.I.from' back)) i - jimp F L χ L.I.a Zh i‖ with hZ2def
  have hT0 : 0 ≤ Dr + hR + Nr + Mt + Mi := by linarith
  have hM00 : 0 ≤ M0 := le_max_left _ _
  have hTM : 0 ≤ Dr + hR + Nr + Mt + Mi + M0 := by linarith
  have hXT2 : X ≤ K2 * (Dr + hR + Nr + Mt + Mi) := le_trans hE' (mul_le_mul_of_nonneg_left (by linarith) hK2.le)
  have hYT : Y ≤ 2 * Z2 + M0 := hpr2
  have hA : K1 * (X + Y) ≤ K1 * ((K2 + 2 * K4) * (Dr + hR + Nr + Mt + Mi) + M0) :=
    mul_le_mul_of_nonneg_left (by linarith [hXT2, hYT, hH']) hK1.le
  have hB : K1 * ((K2 + 2 * K4) * (Dr + hR + Nr + Mt + Mi) + M0) ≤ Cc * (Dr + hR + Nr + Mt + Mi + M0) := by
    nlinarith [mul_le_mul_of_nonneg_right hC1 hTM, mul_nonneg (mul_nonneg hK1.le hK124) hM00,
      mul_nonneg hK1.le hT0, mul_nonneg hK1.le hM00]
  have hC : Cc * (Dr + hR + Nr + Mt + Mi + M0) ≤ Ω * (Dr + hR + Nr + Mt + Mi + M0) :=
    mul_le_mul_of_nonneg_right hΩC hTM
  have hF3 : err F L Z U i ≤ K1 * (X + Y) := hF2
  nlinarith [hF3, hA, hB, hC]
