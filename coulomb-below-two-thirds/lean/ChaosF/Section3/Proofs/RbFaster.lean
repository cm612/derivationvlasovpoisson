module

public import ChaosF.Section3.Proofs.RbFasterB
public import ChaosF.Section3.Proofs.RbSlower

/-! # Part F, Section 3: the fast primary groups of `reach_bound` (prefix `rch_`)

`rch_faster`: the groups of primary labels in reach at a level `g ≥ c` which receive an impulse at a
dyadic speed `U_{c,1}` before the crossing time of `D_c` and an impulse at a dyadic speed `U_{c,2}(g)`
between `uc + D'` and `ug` are counted by the list estimate `ListOK` (hypothesis). The two lists come
from `rch_list`; their sizes and the sum of `meanSharp` are estimated in `RbFasterB`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

variable {N : ℕ}

set_option maxHeartbeats 790000 in
/-- **The fast primary groups** (`rch_faster`), with the list estimate `ListOK` as a hypothesis. -/
theorem rch_faster (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ)
    (hW : rch_WeightedStmt ζ hζ T pad Cf cf m₀ m₁) :
    ∃ m₂ : ℕ, 5 ≤ m₂ ∧ ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∀ C₁ : ℝ, 1 ≤ C₁ →
      ∃ Ks₀ : ℝ, 0 < Ks₀ ∧ ∀ m : ℕ, m₂ ≤ m → ∀ Ks : ℝ, Ks₀ ≤ Ks → ∀ Cs : ℝ,
      ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ →
      D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ListOK D.φ D.t₀ (D.γ 0) D.O m m₀ Ks (1 / 10000) rch_delta Cs →
      ∀ g : ℝ, IsLevel N g → cStar ≤ g → ∀ l₁ l : ℕ,
      (2 : ℝ) ^ l₁ * (Uc N true g / 2) ≤ (N : ℝ) ^ 5 → (2 : ℝ) ^ l * (Uc N false g / 2) ≤ (N : ℝ) ^ 5 →
      ∀ 𝒯 : Finset (Finset (Fin N)),
      (∀ S ∈ 𝒯, ∃ j, S = D.grp j ∧ D.kind j = .primary ∧ sc (eD g) N ≤ H.Amax D t j ∧
          rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - g) * eP) N ≤ rch_cr D H t (sc (eD g) N) j ∧
          rch_cr D H t (sc (eD g) N) j ≤ t ∧
          (∃ j₁ ∈ S, rch_cr D H t (sc (eD cStar) N) j ≤ H.entry D j₁ ∧
            sc (eD cStar) N / (C₁ * logScale N) ≤
              H.shellImpulse D ((2 : ℝ) ^ l₁ * (Uc N true g / 2)) 0 (rch_cr D H t (sc (eD cStar) N) j) j₁) ∧
          ∃ j₂ ∈ S, rch_cr D H t (sc (eD g) N) j ≤ H.entry D j₂ ∧
            sc (eD g) N / (C₁ * logScale N) ≤
              H.shellImpulse D ((2 : ℝ) ^ l * (Uc N false g / 2))
                (rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - g) * eP) N)
                (rch_cr D H t (sc (eD g) N) j) j₂) →
      (𝒯.card : ℝ) ≤ Cs * likelihoodScale N * sc (-(1 / 10000) * eP) N := by
  classical
  obtain ⟨mL, hL⟩ := rch_list ζ hζ T pad Cf cf m₀ m₁ hW
  have hδ : (0 : ℝ) < rch_delta := by unfold rch_delta; norm_num
  have hγ : (0 : ℝ) < rch_delta - 2 * (1 / 10000) * eP := by unfold rch_delta eP eta; norm_num
  have hγ1 : (rch_delta - 2 * (1 / 10000) * eP) / 2 ≤ 1 := by unfold rch_delta eP eta; norm_num
  refine ⟨max (mL + 1) 10, le_trans (by norm_num) (le_max_right _ _), fun K CR hK hCR C₁ hC₁ => ?_⟩
  obtain ⟨Cl, Kp, hCl, hKp, N₀l, hLN⟩ := hL K CR hK hCR
  obtain ⟨N₁, hN₁⟩ := fo_rpow_ge (16 * Kp) rch_delta hδ
  obtain ⟨N₂, hN₂⟩ := fo_rpow_ge (1 / Kp) 1 one_pos
  obtain ⟨Cη, hCη0, hCη⟩ := rf_log_pow (2 * mL + 2) _ (half_pos hγ) hγ1
  obtain ⟨Cη', hCη'0, hCη'⟩ := rf_log_pow (mL + 1) _ (half_pos hγ) hγ1
  obtain ⟨N₃, hN₃⟩ := fo_rpow_ge (8 * Kp ^ 4 * (Cl * C₁) ^ 2 * CR ^ 2 * Cη) _ (half_pos hγ)
  obtain ⟨N₄, hN₄⟩ := fo_rpow_ge (2 * (Cl * C₁) * CR * Cη') _ (half_pos hγ)
  refine ⟨Kp, hKp, fun m hm Ks hKs Cs => ?_⟩
  have hmL : mL + 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm10 : 10 ≤ m := le_trans (le_max_right _ _) hm
  refine ⟨max (max N₀l N₁) (max (max N₂ N₃) N₄), fun f N hN hN2 D hζD hR H hH n t hP hLO g hg hcg
    l₁ l hl₁ hl 𝒯 hT => ?_⟩
  have hNs := hN
  simp only [max_le_iff] at hNs
  obtain ⟨⟨hNl, hN1⟩, ⟨hN2', hN3⟩, hN4⟩ := hNs
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hLpos : 0 < logScale N := by linarith [ro_logScale_ge hN2]
  have hL1 : 1 ≤ logScale N := ro_logScale_ge hN2
  have hPh := hR.physical
  have hβ : BetaRange D.β := hPh.beta
  have ht0 : 0 ≤ t := hP.1.2.1
  have hgE : g ≤ EStar := hg.1.2
  have hgg : cStar ≤ g ∧ g ≤ EStar := ⟨hcg, hgE⟩
  have hUt : Uc N true g = sc (-(v1 g) * eP) N := by simp [Uc]
  have hUf : Uc N false g = sc (-(v2 g) * eP) N := by simp [Uc]
  have hUcT : 0 < Uc N true g := by rw [hUt]; exact rch_sc_pos N hN2 _
  have hUcle : Uc N true g ≤ 1 := (rch_Uc_bounds N (by omega) true g hcg hgE).2
  have hUcF : 0 < Uc N false g := by rw [hUf]; exact rch_sc_pos N hN2 _
  have hUcle2 : Uc N false g ≤ 1 := (rch_Uc_bounds N (by omega) false g hcg hgE).2
  have hC1pos : 0 < C₁ := by linarith
  have hD'pos : 0 < sc (eH + (cStar - g) * eP) N := rch_sc_pos N hN2 _
  have hA1 : 0 < sc (eD cStar) N / (C₁ * logScale N) :=
    div_pos (rch_sc_pos N hN2 _) (mul_pos hC1pos hLpos)
  have hA2 : 0 < sc (eD g) N / (C₁ * logScale N) :=
    div_pos (rch_sc_pos N hN2 _) (mul_pos hC1pos hLpos)
  have hQ : charge N / D.ε = sc (2 * es D.β) N := by
    unfold Block.ε
    exact rf_charge D.β N hN2
  have hTr1 : Tr true g = S3.T1 g := by simp [Tr]
  have hTr2 : Tr false g = S3.T2 g := by simp [Tr]
  have hθ1 : thetaR N true g = sc (eH - S3.T1 g * eP) N := by simp [thetaR, Tr]
  have hθ2 : thetaR N false g = sc (eH - S3.T2 g * eP) N := by simp [thetaR, Tr]
  have hDe1 : -1 ≤ eH + (cStar - g) * eP := by
    obtain ⟨h1, h2⟩ := hgg
    simp only [eH, eP, eta, cStar, EStar] at h1 h2 ⊢
    norm_num at h1 h2 ⊢
    linarith
  have hNa : 1 / Kp ≤ (N : ℝ) := by
    have h := hN₂ N hN2'
    rwa [Real.rpow_one] at h
  have hNb : 16 * Kp ≤ sc rch_delta N := hN₁ N hN1
  have hmono : ∀ τ : VisitTest, 0 ≤ τ.U → ∀ (u : ℝ) (z : Phase),
      τ.Hit D.φ D.t₀ Kp u z → τ.Hit D.φ D.t₀ Ks u z := by
    intro τ hU u z h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right hKs hU)⟩
  -- the constants of the absorption
  have hK0 : 0 ≤ 8 * Kp ^ 4 * (Cl * C₁) ^ 2 * CR ^ 2 := by positivity
  have hbigK : 8 * Kp ^ 4 * (Cl * C₁) ^ 2 * CR ^ 2 * logScale N ^ (2 * mL + 2) ≤
      sc (rch_delta - 2 * (1 / 10000) * eP) N :=
    rfb_big N hN2 _ _ Cη _ hK0 (hCη N hN2) (hN₃ N hN3)
  have hK0' : 0 ≤ 2 * (Cl * C₁) * CR := mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hCl.le hC1pos.le)) (by linarith)
  have hbigS : 2 * (Cl * C₁) * CR * logScale N ^ (mL + 1) ≤
      sc (rch_delta - 2 * (1 / 10000) * eP) N :=
    rfb_big N hN2 _ _ Cη' _ hK0' (hCη' N hN2) (hN₄ N hN4)
  -- the representatives of the groups and the labels of the two lists
  have hc : ∀ S : Finset (Fin N), ∃ rj x₁ x₂ : Fin N, S ∈ 𝒯 → (S = D.grp rj ∧ D.kind rj = .primary ∧
      sc (eD g) N ≤ H.Amax D t rj ∧
      rch_cr D H t (sc (eD cStar) N) rj + sc (eH + (cStar - g) * eP) N ≤ rch_cr D H t (sc (eD g) N) rj ∧
      rch_cr D H t (sc (eD g) N) rj ≤ t ∧
      (x₁ ∈ S ∧ rch_cr D H t (sc (eD cStar) N) rj ≤ H.entry D x₁ ∧
        sc (eD cStar) N / (C₁ * logScale N) ≤
          H.shellImpulse D ((2 : ℝ) ^ l₁ * (Uc N true g / 2)) 0 (rch_cr D H t (sc (eD cStar) N) rj) x₁) ∧
      (x₂ ∈ S ∧ rch_cr D H t (sc (eD g) N) rj ≤ H.entry D x₂ ∧
        sc (eD g) N / (C₁ * logScale N) ≤
          H.shellImpulse D ((2 : ℝ) ^ l * (Uc N false g / 2))
            (rch_cr D H t (sc (eD cStar) N) rj + sc (eH + (cStar - g) * eP) N)
            (rch_cr D H t (sc (eD g) N) rj) x₂)) := by
    intro S
    by_cases hS : S ∈ 𝒯
    · obtain ⟨j, hj1, hj2, hj3, hj4, hj5, ⟨j₁, hj₁, h₁a, h₁b⟩, ⟨j₂, hj₂, h₂a, h₂b⟩⟩ := hT S hS
      exact ⟨j, j₁, j₂, fun _ => ⟨hj1, hj2, hj3, hj4, hj5, ⟨hj₁, h₁a, h₁b⟩, ⟨hj₂, h₂a, h₂b⟩⟩⟩
    · exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, fun h => absurd h hS⟩
  choose rj x₁ x₂ hx using hc
  have hgrp_rj : ∀ S ∈ 𝒯, ∀ y ∈ S, D.grp y = D.grp (rj S) := by
    intro S hS y hy
    have hy' : y ∈ D.grp (rj S) := by
      rw [← (hx S hS).1]
      exact hy
    exact rh_grp_eq D hy'
  have hkind_rj : ∀ S ∈ 𝒯, ∀ y ∈ S, D.kind y = .primary := by
    intro S hS y hy
    rw [rh_kind_eq D (hgrp_rj S hS y hy), (hx S hS).2.1]
  have hEq1 : ∀ S ∈ 𝒯, ∀ y ∈ S, rch_cr D H t (sc (eD cStar) N) y = rch_cr D H t (sc (eD cStar) N) (rj S) :=
    fun S hS y hy => rch_cr_grp D H t _ (fun v => rfb_Amax_grp D H v (hgrp_rj S hS y hy))
  have hEq2 : ∀ S ∈ 𝒯, ∀ y ∈ S, rch_cr D H t (sc (eD g) N) y = rch_cr D H t (sc (eD g) N) (rj S) :=
    fun S hS y hy => rch_cr_grp D H t _ (fun v => rfb_Amax_grp D H v (hgrp_rj S hS y hy))
  -- the data of the first list
  have hJ1 : ∀ j ∈ 𝒯.image x₁, D.kind j = .primary ∧ (0 : ℝ) ≤ 0 ∧
      0 ≤ rch_cr D H t (sc (eD cStar) N) j ∧ rch_cr D H t (sc (eD cStar) N) j ≤ t ∧
      rch_cr D H t (sc (eD cStar) N) j ≤ H.entry D j ∧
      sc (eD cStar) N / (C₁ * logScale N) ≤
        H.shellImpulse D ((2 : ℝ) ^ l₁ * (Uc N true g / 2)) 0 (rch_cr D H t (sc (eD cStar) N) j) j := by
    intro j hj
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨-, -, -, hDg, hgt, ⟨hx1S, hx1e, hx1s⟩, -⟩ := hx S hS
    have e1 := hEq1 S hS (x₁ S) hx1S
    rw [e1]
    refine ⟨hkind_rj S hS _ hx1S, le_refl _, rch_cr_nonneg D H t _ ht0 _, ?_, hx1e, hx1s⟩
    linarith
  -- the data of the second list
  have hJ2 : ∀ j ∈ 𝒯.image x₂, D.kind j = .primary ∧
      0 ≤ rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - g) * eP) N ∧
      rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - g) * eP) N ≤ rch_cr D H t (sc (eD g) N) j ∧
      rch_cr D H t (sc (eD g) N) j ≤ t ∧ rch_cr D H t (sc (eD g) N) j ≤ H.entry D j ∧
      sc (eD g) N / (C₁ * logScale N) ≤
        H.shellImpulse D ((2 : ℝ) ^ l * (Uc N false g / 2))
          (rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - g) * eP) N)
          (rch_cr D H t (sc (eD g) N) j) j := by
    intro j hj
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨-, -, -, hDg, hgt, -, ⟨hx2S, hx2e, hx2s⟩⟩ := hx S hS
    have e1 := hEq1 S hS (x₂ S) hx2S
    have e2 := hEq2 S hS (x₂ S) hx2S
    rw [e1, e2]
    refine ⟨hkind_rj S hS _ hx2S, ?_, hDg, hgt, hx2e, hx2s⟩
    have := rch_cr_nonneg D H t (sc (eD cStar) N) ht0 (rj S)
    linarith
  obtain ⟨L₁, hL₁c, hL₁p, hL₁h⟩ := hLN f N hNl hN2 D hζD hR H hH n t hP true g hg hcg l₁ hl₁
    (sc (eD cStar) N / (C₁ * logScale N)) hA1 (𝒯.image x₁) (fun _ => (0 : ℝ))
    (fun y => rch_cr D H t (sc (eD cStar) N) y) hJ1
  obtain ⟨L₂, hL₂c, hL₂p, hL₂h⟩ := hLN f N hNl hN2 D hζD hR H hH n t hP false g hg hcg l hl
    (sc (eD g) N / (C₁ * logScale N)) hA2 (𝒯.image x₂)
    (fun y => rch_cr D H t (sc (eD cStar) N) y + sc (eH + (cStar - g) * eP) N)
    (fun y => rch_cr D H t (sc (eD g) N) y) hJ2
  have hUnn1 : 0 < (2 : ℝ) ^ l₁ * (Uc N true g / 2) := mul_pos (pow_pos two_pos _) (half_pos hUcT)
  have hUnn2 : 0 < (2 : ℝ) ^ l * (Uc N false g / 2) := mul_pos (pow_pos two_pos _) (half_pos hUcF)
  have hMpos1 : 0 < min 1 ((2 : ℝ) ^ l₁ * (Uc N true g / 2)) := lt_min one_pos hUnn1
  have hMpos2 : 0 < min 1 ((2 : ℝ) ^ l * (Uc N false g / 2)) := lt_min one_pos hUnn2
  have hMU1 : Uc N true g / 2 ≤ min 1 ((2 : ℝ) ^ l₁ * (Uc N true g / 2)) :=
    le_min (by linarith) (le_mul_of_one_le_left (half_pos hUcT).le (one_le_pow₀ (by norm_num)))
  have hMU2 : Uc N false g / 2 ≤ min 1 ((2 : ℝ) ^ l * (Uc N false g / 2)) :=
    le_min (by linarith) (le_mul_of_one_le_left (half_pos hUcF).le (one_le_pow₀ (by norm_num)))
  have hp0 : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hCR0 : 0 ≤ CR := by linarith
  have hYnn : ∀ a : ℝ, 0 ≤ a → 0 ≤ Cl * C₁ * logScale N ^ (mL + 1) * (CR * likelihoodScale N) * a :=
    fun a ha => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCl.le hC1pos.le) (pow_nonneg hLpos.le _))
      (mul_nonneg hCR0 hp0)) ha
  have hQX1 : charge N / D.ε * sc (Tr true g * eP) N / sc (eD cStar) N =
      sc (2 * es D.β + S3.T1 g * eP - eD cStar) N := by
    rw [hQ, hTr1]
    exact rfb_QXE N hN2 D.β _ _
  have hQX2 : charge N / D.ε * sc (Tr false g * eP) N / sc (eD g) N =
      sc (2 * es D.β + S3.T2 g * eP - eD g) N := by
    rw [hQ, hTr2]
    exact rfb_QXE N hN2 D.β _ _
  have hY1 := rfb_one_list (L₁.card : ℝ) (min 1 ((2 : ℝ) ^ l₁ * (Uc N true g / 2))) Cl C₁ (logScale N)
    D.k CR (likelihoodScale N) (sc (eD cStar) N) (charge N / D.ε) (sc (Tr true g * eP) N)
    (sc (eD cStar) N / (C₁ * logScale N)) (sc (2 * es D.β + S3.T1 g * eP - eD cStar) N) mL hMpos1 rfl
    (rch_sc_pos N hN2 _) hC1pos hLpos hCl.le hR.k_up hQX1 (rch_sc_pos N hN2 _).le hL₁c
  have hY2 := rfb_one_list (L₂.card : ℝ) (min 1 ((2 : ℝ) ^ l * (Uc N false g / 2))) Cl C₁ (logScale N)
    D.k CR (likelihoodScale N) (sc (eD g) N) (charge N / D.ε) (sc (Tr false g * eP) N)
    (sc (eD g) N / (C₁ * logScale N)) (sc (2 * es D.β + S3.T2 g * eP - eD g) N) mL hMpos2 rfl
    (rch_sc_pos N hN2 _) hC1pos hLpos hCl.le hR.k_up hQX2 (rch_sc_pos N hN2 _).le hL₂c
  have hsz1 : (L₁.card : ℝ) ≤ likelihoodScale N * sc (-(2 * (1 / 10000)) * eP) N :=
    rfb_size_final N hN2 (Cl * C₁) CR mL (mul_nonneg hCl.le hC1pos.le) hCR0
      (2 * es D.β + S3.T1 g * eP - eD cStar) (v1 g) (rch_n3 D.β g hβ hgg) (Uc N true g) hUt hbigS
      (L₁.card : ℝ) _ hY1 hMU1 hMpos1 (Nat.cast_nonneg _)
  have hsz2 : (L₂.card : ℝ) ≤ likelihoodScale N * sc (-(2 * (1 / 10000)) * eP) N :=
    rfb_size_final N hN2 (Cl * C₁) CR mL (mul_nonneg hCl.le hC1pos.le) hCR0
      (2 * es D.β + S3.T2 g * eP - eD g) (v2 g) (rch_n4 D.β g hβ hgg) (Uc N false g) hUf hbigS
      (L₂.card : ℝ) _ hY2 hMU2 hMpos2 (Nat.cast_nonneg _)
  -- the sum of `meanSharp` over the pairs of the two lists
  have hterm : ∀ τ ∈ L₁, ∀ τ' ∈ L₂, τ.meanSharp (sc (eH + (cStar - g) * eP) N) τ' ≤
      (sc (eH - S3.T1 g * eP) N * min 1 ((2 : ℝ) ^ l₁ * (Uc N true g / 2))) *
      (sc (eH - S3.T2 g * eP) N * min 1 ((2 : ℝ) ^ l * (Uc N false g / 2))) *
      (8 * (1 / sc (eH + (cStar - g) * eP) N ^ 3)) *
      ((Kp * sc (rf_Bexp true g) N) ^ 2 * (Kp * sc (rf_Bexp false g) N) ^ 2) := by
    intro τ hτ τ' hτ'
    obtain ⟨⟨z, hz, hpath⟩, hs, he, hlen, hB, hU⟩ := hL₁p τ hτ
    obtain ⟨⟨z', hz', hpath'⟩, hs', he', hlen', hB', hU'⟩ := hL₂p τ' hτ'
    have hlen0 : 0 ≤ τ.len := by
      rw [hlen, hθ1]
      exact div_nonneg (rch_sc_pos N hN2 _).le (le_trans zero_le_one (le_max_left _ _))
    have hlen0' : 0 ≤ τ'.len := by
      rw [hlen', hθ2]
      exact div_nonneg (rch_sc_pos N hN2 _).le (le_trans zero_le_one (le_max_left _ _))
    have hm := rf_meanSharp_le (sc (eH + (cStar - g) * eP) N) hD'pos τ τ' hlen0 hlen0'
      (by rw [hU]; exact hUnn1.le) (by rw [hU']; exact hUnn2.le)
    have e1 : τ.U * τ.len = sc (eH - S3.T1 g * eP) N * min 1 ((2 : ℝ) ^ l₁ * (Uc N true g / 2)) := by
      rw [hU, hlen, hθ1, ← rf_U_len _ _ hUnn1.le]
      ring
    have e2 : τ'.U * τ'.len = sc (eH - S3.T2 g * eP) N * min 1 ((2 : ℝ) ^ l * (Uc N false g / 2)) := by
      rw [hU', hlen', hθ2, ← rf_U_len _ _ hUnn2.le]
      ring
    have e3 : τ.B = Kp * sc (rf_Bexp true g) N := by rw [hB, rf_BW N hN2 true g]
    have e4 : τ'.B = Kp * sc (rf_Bexp false g) N := by rw [hB', rf_BW N hN2 false g]
    rw [e1, e2, e3, e4] at hm
    refine le_trans hm (le_of_eq ?_)
    ring
  have hsumS : ∑ τ ∈ L₁, ∑ τ' ∈ L₂, τ.meanSharp (sc (eH + (cStar - g) * eP) N) τ' ≤
      (L₁.card : ℝ) * ((L₂.card : ℝ) *
      ((sc (eH - S3.T1 g * eP) N * min 1 ((2 : ℝ) ^ l₁ * (Uc N true g / 2))) *
      (sc (eH - S3.T2 g * eP) N * min 1 ((2 : ℝ) ^ l * (Uc N false g / 2))) *
      (8 * (1 / sc (eH + (cStar - g) * eP) N ^ 3)) *
      ((Kp * sc (rf_Bexp true g) N) ^ 2 * (Kp * sc (rf_Bexp false g) N) ^ 2))) := by
    calc ∑ τ ∈ L₁, ∑ τ' ∈ L₂, τ.meanSharp (sc (eH + (cStar - g) * eP) N) τ'
        ≤ ∑ τ ∈ L₁, ∑ τ' ∈ L₂, ((sc (eH - S3.T1 g * eP) N * min 1 ((2 : ℝ) ^ l₁ * (Uc N true g / 2))) *
          (sc (eH - S3.T2 g * eP) N * min 1 ((2 : ℝ) ^ l * (Uc N false g / 2))) *
          (8 * (1 / sc (eH + (cStar - g) * eP) N ^ 3)) *
          ((Kp * sc (rf_Bexp true g) N) ^ 2 * (Kp * sc (rf_Bexp false g) N) ^ 2)) :=
          Finset.sum_le_sum fun τ hτ => Finset.sum_le_sum fun τ' hτ' => hterm τ hτ τ' hτ'
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hsumN : (N : ℝ) * ∑ τ ∈ L₁, ∑ τ' ∈ L₂, τ.meanSharp (sc (eH + (cStar - g) * eP) N) τ' ≤
      likelihoodScale N * sc (-(2 * (1 / 10000)) * eP) N := by
    have hF := rfb_final N hN2 D.β g Kp (Cl * C₁) CR mL hβ hgg hKp (mul_nonneg hCl.le hC1pos.le) hCR0 hbigK
    have h8 : 0 ≤ 8 * (1 / sc (eH + (cStar - g) * eP) N ^ 3) :=
      mul_nonneg (by norm_num) (div_nonneg zero_le_one (pow_nonneg hD'pos.le 3))
    have hθθ : 0 ≤ sc (eH - S3.T1 g * eP) N * sc (eH - S3.T2 g * eP) N :=
      mul_nonneg (rch_sc_pos N hN2 _).le (rch_sc_pos N hN2 _).le
    have hBB : 0 ≤ (Kp * sc (rf_Bexp true g) N) ^ 2 * (Kp * sc (rf_Bexp false g) N) ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hX : 0 ≤ (N : ℝ) * (8 * (1 / sc (eH + (cStar - g) * eP) N ^ 3) *
        (sc (eH - S3.T1 g * eP) N * sc (eH - S3.T2 g * eP) N) *
        ((Kp * sc (rf_Bexp true g) N) ^ 2 * (Kp * sc (rf_Bexp false g) N) ^ 2)) :=
      mul_nonneg hN0.le (mul_nonneg (mul_nonneg h8 hθθ) hBB)
    have hcm : ((L₁.card : ℝ) * min 1 ((2 : ℝ) ^ l₁ * (Uc N true g / 2))) *
        ((L₂.card : ℝ) * min 1 ((2 : ℝ) ^ l * (Uc N false g / 2))) ≤
        (Cl * C₁ * logScale N ^ (mL + 1) * (CR * likelihoodScale N) * sc (2 * es D.β + S3.T1 g * eP - eD cStar) N) *
        (Cl * C₁ * logScale N ^ (mL + 1) * (CR * likelihoodScale N) * sc (2 * es D.β + S3.T2 g * eP - eD g) N) :=
      mul_le_mul hY1 hY2 (mul_nonneg (Nat.cast_nonneg _) hMpos2.le)
        (hYnn _ (rch_sc_pos N hN2 _).le)
    have h1 := mul_le_mul_of_nonneg_left hsumS hN0.le
    have h2 := mul_le_mul_of_nonneg_left hcm hX
    have h3 : (N : ℝ) * ((L₁.card : ℝ) * ((L₂.card : ℝ) *
        ((sc (eH - S3.T1 g * eP) N * min 1 ((2 : ℝ) ^ l₁ * (Uc N true g / 2))) *
        (sc (eH - S3.T2 g * eP) N * min 1 ((2 : ℝ) ^ l * (Uc N false g / 2))) *
        (8 * (1 / sc (eH + (cStar - g) * eP) N ^ 3)) *
        ((Kp * sc (rf_Bexp true g) N) ^ 2 * (Kp * sc (rf_Bexp false g) N) ^ 2)))) =
        ((N : ℝ) * (8 * (1 / sc (eH + (cStar - g) * eP) N ^ 3) *
        (sc (eH - S3.T1 g * eP) N * sc (eH - S3.T2 g * eP) N) *
        ((Kp * sc (rf_Bexp true g) N) ^ 2 * (Kp * sc (rf_Bexp false g) N) ^ 2))) *
        (((L₁.card : ℝ) * min 1 ((2 : ℝ) ^ l₁ * (Uc N true g / 2))) *
        ((L₂.card : ℝ) * min 1 ((2 : ℝ) ^ l * (Uc N false g / 2)))) := by
      ring
    refine le_trans h1 ?_
    rw [h3]
    exact le_trans h2 hF
  -- the hypotheses of `ListOK` on the tests
  have hNa' : 1 / Kp ≤ (N : ℝ) := hNa
  have hOk : ∀ τ ∈ L₁ ∪ L₂, τ.Ok D.φ D.t₀ N m ∧ τ.B / τ.U ≤ sc (eH + (cStar - g) * eP) N / 8 := by
    intro τ hτ
    rcases Finset.mem_union.1 hτ with h | h
    · obtain ⟨⟨z, hz, hpath⟩, hs, he, hlen, hB, hU⟩ := hL₁p τ h
      exact rf_tau D.φ D.t₀ N m mL hN2 Kp hKp hNa' hNb (by omega) hm10 true g hgg l₁ hl₁ τ
        ⟨z, hz, hpath⟩ hs he hlen hB hU
    · obtain ⟨⟨z, hz, hpath⟩, hs, he, hlen, hB, hU⟩ := hL₂p τ h
      exact rf_tau D.φ D.t₀ N m mL hN2 Kp hKp hNa' hNb (by omega) hm10 false g hgg l hl τ
        ⟨z, hz, hpath⟩ hs he hlen hB hU
  have hD'm : (N : ℝ) ^ (-(m : ℝ)) ≤ sc (eH + (cStar - g) * eP) N := by
    show sc (-(m : ℝ)) N ≤ sc (eH + (cStar - g) * eP) N
    have hm10R : (10 : ℝ) ≤ m := by exact_mod_cast hm10
    exact rch_sc_mono N (by omega) (by linarith)
  have hsc2 : sc (2 * eH) N * (N : ℝ) ^ rch_delta ≤ sc (eH + (cStar - g) * eP) N := by
    show sc (2 * eH) N * sc rch_delta N ≤ _
    rw [rch_sc_mul N hN2]
    exact rch_sc_mono N (by omega) (by linarith [rch_n8 g hgg])
  have hAmaxO : ∀ j ∈ D.O, H.Amax D t j ≤ 0 := by
    intro j hj
    unfold Entries.Amax
    apply csSup_le
    · exact ⟨H.A D t j, ⟨j, grp_self D j, rfl⟩⟩
    · rintro _ ⟨k, hk, rfl⟩
      show H.A D t k ≤ 0
      rw [rg_A_omit D H ht0 (hPh.omitted j hj hk)]
  have hdisjAll : ∀ S ∈ 𝒯, ∀ S' ∈ 𝒯, S ≠ S' → Disjoint S S' := by
    intro S hS S' hS' hne
    rw [Finset.disjoint_left]
    intro y hy hy'
    apply hne
    have e1 := hgrp_rj S hS y hy
    have e2 := hgrp_rj S' hS' y hy'
    exact (hx S hS).1.trans ((e1.symm.trans e2).trans (hx S' hS').1.symm)
  have hgood : ∀ S ∈ 𝒯, Disjoint S D.O ∧ IsTreeSet D.φ D.t₀ (D.γ 0) m₀ S ∧
      ∃ j ∈ S, ∃ j' ∈ S, ∃ τ ∈ L₁, ∃ τ' ∈ L₂,
        τ.Hit₂ D.φ D.t₀ Ks (sc (eH + (cStar - g) * eP) N) τ' (D.γ 0 j) (D.γ 0 j') := by
    intro S hS
    obtain ⟨hSg, -, hAm, hDg, hgt, ⟨hx1S, hx1e, hx1s⟩, ⟨hx2S, hx2e, hx2s⟩⟩ := hx S hS
    have hjO : rj S ∉ D.O := by
      intro hO
      have := hAmaxO (rj S) hO
      linarith [rch_sc_pos N hN2 (eD g)]
    have hdisj : Disjoint S D.O := by
      rw [Finset.disjoint_left]
      intro y hy hyO
      have h1 : H.Amax D t y ≤ 0 := hAmaxO y hyO
      have h2 : H.Amax D t y = H.Amax D t (rj S) := rfb_Amax_grp D H t (hgrp_rj S hS y hy)
      linarith [rch_sc_pos N hN2 (eD g)]
    have htree : IsTreeSet D.φ D.t₀ (D.γ 0) m₀ S := by
      rw [hSg]
      exact ⟨⟨rj S, grp_self D (rj S)⟩, hR.ref.size (rj S) hjO, cc_group_connected D.φ D.t₀ (D.γ 0) (rj S)⟩
    obtain ⟨τ, hτL, u, hu, hh⟩ := hL₁h (x₁ S) (Finset.mem_image_of_mem x₁ hS)
    obtain ⟨τ', hτ'L, u', hu2, hh2⟩ := hL₂h (x₂ S) (Finset.mem_image_of_mem x₂ hS)
    have hu' : 0 ≤ u ∧ u ≤ rch_cr D H t (sc (eD cStar) N) (rj S) := by
      have h := hu
      simp only [Set.mem_Icc] at h
      rw [hEq1 S hS (x₁ S) hx1S] at h
      exact h
    have hu2' : rch_cr D H t (sc (eD cStar) N) (rj S) + sc (eH + (cStar - g) * eP) N ≤ u' ∧
        u' ≤ rch_cr D H t (sc (eD g) N) (rj S) := by
      have h := hu2
      simp only [Set.mem_Icc] at h
      rw [hEq1 S hS (x₂ S) hx2S, hEq2 S hS (x₂ S) hx2S] at h
      exact h
    have hτU : 0 ≤ τ.U := by
      rw [(hL₁p τ hτL).2.2.2.2.2]
      exact hUnn1.le
    have hτ'U : 0 ≤ τ'.U := by
      rw [(hL₂p τ' hτ'L).2.2.2.2.2]
      exact hUnn2.le
    refine ⟨hdisj, htree, x₁ S, hx1S, x₂ S, hx2S, τ, hτL, τ', hτ'L, ?_⟩
    unfold VisitTest.Hit₂
    refine ⟨u, u', ?_, hmono τ hτU u _ hh, hmono τ' hτ'U u' _ hh2⟩
    rw [abs_sub_comm]
    exact le_trans (by linarith [hu'.2, hu2'.1]) (le_abs_self _)
  have hLO' := hLO L₁ L₂ (sc (eH + (cStar - g) * eP) N) hOk hD'm hsz1 hsz2 hsumN
  exact hLO'.2 hsc2 𝒯 hdisjAll hgood

end ChaosF.Proofs
