module

public import ChaosF.Section7.Proofs.PthCompareJoin

/-! # Path estimates in the suffix comparison, with their original parameters -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

def pth_need_path_diff : pth_claim := fun F L Z U _ _ _ _ _ _ S =>
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Active F L Z i j → ∀ t ∈ Icc L.I.b L.T', ∀ back, ‖yv F L Z U false i j t - yv F L Z U true i j t‖ ≤
      L.ℓ * (stepRem F L Z back Finset.univ i j + stepRem F L Z back Finset.univ j i + sufDiff F L Z U Finset.univ i j + sufDiff F L Z U Finset.univ j i +
        if back then pastDiff F L Z Finset.univ i j + pastDiff F L Z Finset.univ j i else 0) + 2 * dirImp F L Z i j t

def pth_need_work_diff : pth_claim := fun {N} F L Z U κ K c' Λ₂ _ _ S =>
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Kept F L Z K c' S (fun _ _ => False) i j → |pairWork F L Z U false i j - pairWork F L Z U true i j| ≤
      Λ₂ * ∑ z ∈ shells F.E N, ∑ back : Bool, let Zs := Z (L.I.from' back); let y := yv F L Z U back; let J := Icc L.I.b L.T'
        (Ww F L back Zs y κ z J i j * sSup (insert 0 ((fun t => ‖yv F L Z U false i j t - yv F L Z U true i j t‖) '' {t ∈ J | ‖y i j t‖ ≤ κ * z})) +
          Uw F L back Zs y κ z J i j / min 1 (spd F L back Zs i j) * (dvv F L Z i + dvv F L Z j))

def pth_need_coef_change : pth_claim := fun {N} F L Z U κ _ _ _ c _ S => ∀ back, ∀ z ∈ Icc (F.E.ε N) (scRho N),
    ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L back (Z (L.I.from' back)) (yv F L Z U back) κ z (Icc L.I.b L.T') i j / min 1 (spd F L back (Z (L.I.from' back)) i j) * (dvv F L Z i + dvv F L Z j) ≤ tiny L c

def pth_need_large_displacement : pth_claim := fun F L Z U _ K c' Λ₂ c _ S =>
    Cheap F L Z U Λ₂ c S fun i j => ¬ RegPair F L Z K c' S i j

def pth_need_omitted_suffix : pth_claim := fun F L Z U κ K c' Λ₂ c _ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun _ _ i j => L.ℓ * (sufDiff F L Z U Sᶜ i j + sufDiff F L Z U Sᶜ j i)

def pth_need_omitted_step : pth_claim := fun F L Z U κ K c' Λ₂ c _ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun back _ i j => L.ℓ * (stepRem F L Z back Sᶜ i j + stepRem F L Z back Sᶜ j i + pastDiff F L Z Sᶜ i j + pastDiff F L Z Sᶜ j i)

def pth_need_propagation : pth_claim := fun F L Z U κ K c' Λ₂ c _ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun back _ i j => L.Ltime * ∑ k ∈ (S.erase i).erase j,
      (Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) i k * (dvv F L Z i + dvv F L Z k) + Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) j k * (dvv F L Z j + dvv F L Z k))

def pth_need_step_regular : pth_claim := fun F L Z _ _ K c' Λ₂ _ _ S =>
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Kept F L Z K c' S (fun _ _ => False) i j → ∀ back, L.ℓ * (stepRem F L Z back S i j + pastDiff F L Z S i j) ≤
      Λ₂ * (L.Ltime * ∑ k ∈ (S.erase i).erase j, Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) i k * (dvv F L Z i + dvv F L Z k))

def pth_need_suffix_regular : pth_claim := fun {N} F L Z U _ K c' Λ₂ _ _ S =>
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Kept F L Z K c' S (fun _ _ => False) i j → ∀ back, L.ℓ * sufDiff F L Z U S i j ≤
      Λ₂ * (L.ℓ ^ 2 / scTau N * ∑ k ∈ (S.erase i).erase j, Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') i k * (err F L Z U i + err F L Z U k))

def pth_need_direct_pair : pth_claim := fun F L Z U κ K c' Λ₂ c _ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun back z i j => sSup (insert 0 ((fun t => dirImp F L Z i j t) '' {t ∈ Icc L.I.b L.T' | ‖yv F L Z U back i j t‖ ≤ κ * z}))

def pth_need_marker_excess : pth_claim := fun {N} F L Z U _ K c' Λ₂ c _ S =>
    ∃ Q : Fin N → Fin N → Prop, (∀ i j, Q i j → Q j i) ∧ Cheap F L Z U Λ₂ c S Q ∧ ∀ back, ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => ¬ Q i j ∧ RegPair F L Z K c' S i j),
      mu F L Z back i j * (mk F L Z back i j - min (mk F L Z false i j) (mk F L Z true i j)) * |pairWork F L Z U back i j| ≤ Λ₂ * (L.I.P * sStar2 F.E N) + tiny L c

def pth_need_mult_excess : pth_claim := fun {N} F L Z U _ K c' Λ₂ c _ S =>
    ∃ Q : Fin N → Fin N → Prop, (∀ i j, Q i j → Q j i) ∧ Cheap F L Z U Λ₂ c S Q ∧ ∀ back, ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => ¬ Q i j ∧ RegPair F L Z K c' S i j),
      (mu F L Z back i j - min (mu F L Z false i j) (mu F L Z true i j)) * min (mk F L Z false i j) (mk F L Z true i j) * |pairWork F L Z U back i j| ≤ Λ₂ * (L.I.P * sStar2 F.E N) + tiny L c

def pth_need_suffix_compare : pth_claim := fun {N} F L Z U κ K c' Λ₂ c _ S => ∀ Λ₃ c₃ : ℝ, c₃ ≤ c → Λ₂ ≤ Λ₃ →
    SmallUpTo F L Z U κ K c' Λ₃ c₃ S (fun back _ i j => L.ℓ ^ 2 / scTau N * ∑ k ∈ (S.erase i).erase j,
      (Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') i k * (err F L Z U i + err F L Z U k) + Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') j k * (err F L Z U j + err F L Z U k))) →
    ∑ i ∈ S, ∑ j ∈ S.erase i, |mu F L Z false i j * mk F L Z false i j * pairWork F L Z U false i j - mu F L Z true i j * mk F L Z true i j * pairWork F L Z U true i j| ≤
      Λ₂ * Λ₃ * (L.I.P * sStar2 F.E N + tiny L c₃)

def pth_compare_claims : pth_claim :=
  (pth_together (pth_together (pth_together pth_need_path_diff
    (pth_together pth_need_work_diff
    pth_need_coef_change))
    (pth_together pth_need_large_displacement
    (pth_together pth_need_omitted_suffix
    pth_need_omitted_step)))
    (pth_together (pth_together pth_need_propagation
    (pth_together pth_need_step_regular
    pth_need_suffix_regular))
    (pth_together pth_need_direct_pair
    (pth_together pth_need_marker_excess
    pth_need_mult_excess))))

end ChaosF.Proofs
