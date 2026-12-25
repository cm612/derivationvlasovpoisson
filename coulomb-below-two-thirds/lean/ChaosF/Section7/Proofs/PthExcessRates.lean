module

public import ChaosF.Section7.RestartDefs

/-! # Power gains for the excess terms on outer and inner steps -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7

theorem pth_excess_rates {N : ℕ} (hN : 2 ≤ N) (L : Restart N) (hl : L.Outer ∨ L.InnerL) :
    let B := N * scTau N * scRho N * L.f'
    let g := powScale (-2000) N * (likelihoodScale N * L.I.h)
    let J := L.h' / scRf N
    B * (charge N / scRf N) ≤ g ∧ J * (B * L.sq) ≤ g ∧
      J * (B * (charge N / scRf N * (L.h' / scTau N))) ≤ g ∧
      J * (N * scRho N * charge N) ≤ g ∧ B * (L.h' ^ 3 / scTau N) ≤ g ∧
      (L.InnerL → J * (B * (charge N / scRf N)) ≤ g) := by
  intro B g J
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  have hff (p : ℝ) (hh : L.h' = (N : ℝ) ^ p) :
      L.f' = (N : ℝ) ^ (1 + p - 2 * 501919 * eta) := by
    unfold Restart.f' scRf powScale
    rw [hh]
    nth_rw 1 [← Real.rpow_one (N : ℝ)]
    simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  have hB (p : ℝ) (hh : L.h' = (N : ℝ) ^ p) :
      B = (N : ℝ) ^ (2 + p - (100194 + 565751 + 2 * 501919) * eta) := by
    unfold B scTau scRho
    rw [hff p hh]
    unfold powScale
    nth_rw 1 [← Real.rpow_one (N : ℝ)]
    simp only [← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  have hq : N * scRho N * charge N = scRho N := by
    unfold charge
    field_simp
  have habs {p : ℝ} (hh : L.h' = (N : ℝ) ^ p) : J = (N : ℝ) ^ (p + 501919 * eta) := by
    unfold J scRf powScale
    rw [hh, ← Real.rpow_sub hp]
    congr 1
    push_cast
    ring
  have hout : L.Outer → L.h' = (N : ℝ) ^ (-204288 * eta) := by
    intro ho
    rw [ho.2.2.2]
    unfold hMark sch1 powScale
    rw [← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  have hin : L.InnerL → L.h' = (N : ℝ) ^ (-260880 * eta) := by
    intro hi
    rw [hi.2.2.2]
    norm_num [scH, powScale]
  have hmain (p t : ℝ) (hh' : L.h' = (N : ℝ) ^ p) (hh : L.I.h = (N : ℝ) ^ t)
      (hr : (p = -204288 * eta ∧ t = -219583 * eta) ∨
        (p = -260880 * eta ∧ t = -260880 * eta)) :
      B * (charge N / scRf N) ≤ g ∧ J * (B * L.sq) ≤ g ∧
        J * (B * (charge N / scRf N * (L.h' / scTau N))) ≤ g ∧
        J * (N * scRho N * charge N) ≤ g ∧ B * (L.h' ^ 3 / scTau N) ≤ g := by
    rw [hB p hh', habs hh', hq, hh']
    unfold g Restart.sq
    rw [hh]
    unfold charge scRf scRho scTau likelihoodScale powScale
    simp only [← Real.rpow_neg_one, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_sub hp, ← Real.rpow_add hp, ← Real.rpow_mul hp.le]
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta]),
        Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta]),
        Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta]),
        Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta]),
        Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])⟩
  have hbase := hl.elim
    (fun ho => hmain _ (-219583 * eta) (hout ho) (by rw [ho.1]; norm_num [sch1, powScale])
        (Or.inl ⟨rfl, rfl⟩))
    (fun hi => hmain _ (-260880 * eta) (hin hi) (by rw [hi.1]; norm_num [scH, powScale])
        (Or.inr ⟨rfl, rfl⟩))
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2, ?_⟩
  intro hi
  rw [hB _ (hin hi), habs (hin hi)]
  unfold g
  rw [hi.1]
  unfold charge scRf scH likelihoodScale powScale
  rw [← Real.rpow_neg_one]
  simp only [← Real.rpow_sub hp, ← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])

end ChaosF.Proofs
