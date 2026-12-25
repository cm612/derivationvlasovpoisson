module

public import ChaosF.Section7.Proofs.PthInnerGain
public import ChaosF.Section7.Proofs.PthPropApply

/-! # Outer comparison from `sg:error` and the suffix estimate -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem sfo_suffix_outer (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (herr : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U κ K c' Λ₂ c _ S => L.Outer →
    ∀ (Zh : Config N) (ξ : Fin N → Pos), (∀ l, ‖ξ l‖ ≤ 1) → Z L.I.a = shift Zh ξ → U = Uhat F L χ Zh (Z L.I.a) →
      SmallUpTo F L Z U κ K c' Λ₂ c S fun back _ i j => L.ℓ ^ 2 / scTau N * ∑ k ∈ (S.erase i).erase j,
        (Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') i k * (err F L Z U i + err F L Z U k) + Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') j k * (err F L Z U j + err F L Z U k)))
    (hcomp : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U κ K c' Λ₂ c _ S => ∀ Λ₃ c₃ : ℝ, c₃ ≤ c → Λ₂ ≤ Λ₃ →
    SmallUpTo F L Z U κ K c' Λ₃ c₃ S (fun back _ i j => L.ℓ ^ 2 / scTau N * ∑ k ∈ (S.erase i).erase j,
      (Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') i k * (err F L Z U i + err F L Z U k) + Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') j k * (err F L Z U j + err F L Z U k))) →
    ∑ i ∈ S, ∑ j ∈ S.erase i, |mu F L Z false i j * mk F L Z false i j * pairWork F L Z U false i j - mu F L Z true i j * mk F L Z true i j * pairWork F L Z U true i j| ≤
      Λ₂ * Λ₃ * (L.I.P * sStar2 F.E N + tiny L c₃)) :
    AlongPath P Bs T pad Cf cf χ fun {N} F L Z U _ _ _ Λ₂ c _ S => L.Outer →
    ∀ (Zh : Config N) (ξ : Fin N → Pos), (∀ l, ‖ξ l‖ ≤ 1) → Z L.I.a = shift Zh ξ → U = Uhat F L χ Zh (Z L.I.a) →
      ∑ i ∈ S, ∑ j ∈ S.erase i, |mu F L Z false i j * mk F L Z false i j * pairWork F L Z U false i j - mu F L Z true i j * mk F L Z true i j * pairWork F L Z U true i j| ≤
        Λ₂ * (L.I.P * sStar2 F.E N) + tiny L c := by
  intro c₀ Cl ml m₁ hc₀
  obtain ⟨Ka, ca, hca, ha⟩ := hcomp c₀ Cl ml m₁ hc₀
  obtain ⟨Kb, cb, hcb, hb⟩ := herr c₀ Cl ml m₁ hc₀
  refine ⟨max Ka Kb, min ca cb, lt_min hca hcb, ?_⟩
  intro K hK c' hc'
  obtain ⟨κa, Ca, ma, ha'⟩ := ha K ((le_max_left _ _).trans hK) c'
    ⟨hc'.1, hc'.2.trans (min_le_left _ _)⟩
  obtain ⟨κb, Cb, mb, hb'⟩ := hb K ((le_max_right _ _).trans hK) c'
    ⟨hc'.1, hc'.2.trans (min_le_right _ _)⟩
  refine ⟨max κa κb, max Ca Cb, max ma mb, ?_⟩
  intro κ hκ Ct hCt mt hmt c₁ C₁ m₂ hc₁
  obtain ⟨A, u, hA, hu, a, Na, hA'⟩ := ha' κ ((le_max_left _ _).trans hκ)
    Ct ((le_max_left _ _).trans hCt) mt ((le_max_left _ _).trans hmt) c₁ C₁ m₂ hc₁
  obtain ⟨B, v, hB, hv, b, Nb, hB'⟩ := hb' κ ((le_max_right _ _).trans hκ)
    Ct ((le_max_right _ _).trans hCt) mt ((le_max_right _ _).trans hmt) c₁ C₁ m₂ hc₁
  let d := min u v
  have hd : 0 < d := lt_min hu hv
  obtain ⟨Nf, hf⟩ := pth_inner_absorb (A * (A + B)) (a + (a + b)) hd
  refine ⟨A * (A + B), d / 2, by positivity, half_pos hd, a + (a + b),
    max (max 2 Nf) (max Na Nb), ?_⟩
  intro F N L Z U S₀ S hN hsetup hdata houter Zh ξ hξ hZ hU
  have hn : 2 ≤ N := by omega
  obtain ⟨hh, _, _, _⟩ := pth_regular_flow_scales hn L hdata.ok.level
  have hP₀ : 0 ≤ L.I.P := (show 0 ≤ likelihoodScale N from
    Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hdata.ok.allow.1
  have hl : 0 ≤ logScale N := zero_le_one.trans (st_logScale_one hn)
  have hs : 0 ≤ sStar2 F.E N := by unfold sStar2 charge Env.ε coreRadius; positivity
  have hsmall := hB' F N L Z U S₀ S (by omega) hsetup hdata houter Zh ξ hξ hZ hU
  let M := A * logScale N ^ a + B * logScale N ^ b
  have hsmall' : SmallUpTo F L Z U κ K c' M d S (fun back _ i j => L.ℓ ^ 2 / scTau N *
      ∑ k ∈ (S.erase i).erase j,
        (Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') i k * (err F L Z U i + err F L Z U k) +
          Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') j k * (err F L Z U j + err F L Z U k))) := by
    obtain ⟨Q, hQ, hcheap, hsum⟩ := hsmall
    have ht : tiny L v ≤ tiny L d := pth_tiny_mono hn hh.le (min_le_right _ _)
    refine ⟨Q, hQ, fun back => ?_, fun back z hz => (hsum back z hz).trans ht⟩
    refine (hcheap back).trans (add_le_add (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg hA.le (pow_nonneg hl _))) (mul_nonneg hP₀ hs)) ht)
  have hc := hA' F N L Z U S₀ S (by omega) hsetup hdata M d (min_le_left _ _)
    (le_add_of_nonneg_right (mul_nonneg hB.le (pow_nonneg hl _))) hsmall'
  have hp := pth_inner_product hA hB a b hn
  have ht : 0 ≤ tiny L d := by
    unfold tiny likelihoodScale
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hh.le)
  rw [mul_add (A * logScale N ^ a * M)] at hc
  exact hc.trans (add_le_add (mul_le_mul_of_nonneg_right hp (mul_nonneg hP₀ hs))
    ((mul_le_mul_of_nonneg_right hp ht).trans (hf N (by omega) hn L hh.le _ le_rfl)))

end ChaosF.Proofs
