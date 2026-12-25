module

public import ChaosF.Section9.Proofs.LngBExtRegular
public import ChaosF.Section9.Proofs.LngBExtCost

/-! # Part F, Section 9: regular fast impulse on a full old block (L10182–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc eb eUm ehs)
open S9 (xr)
open Set MeasureTheory Classical

theorem lngB_ext_block (T pad Cf cf : ℝ) (hp : 0 < pad) (hc : 0 < Cf) (r : RunConst) (hr : r.Pos) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ (E : Env) (R : Run N) (Z : ℝ → Config N) (te : ℝ),
      E.T = T → BetaRange E.β → R.Valid E Z te pad Cf cf r →
      ∀ l < nSteps (blockLen E.T N) te, ∀ B : Finset (Fin N),
        (∫ u in startOf (blockLen E.T N) l..endOf (blockLen E.T N) te l,
          ∑ i ∈ B \ R.U E Z te l, ∑ j ∈ Finset.univ.filter
            (fun j => j ∉ R.U E Z te l ∧ ‖(Z u i).1 - (Z u j).1‖ ≤ sc eb N ∧
              sc xr N ≤ ‖(Z u i).2 - (Z u j).2‖),
            charge N * ‖E.K N ((Z u i).1 - (Z u j).1)‖) ≤
          (r.C * (r.CR * likelihoodScale N) + B.card) * scBigH N := by
  obtain ⟨N₁, h₁⟩ := lngB_ext_regular T pad Cf cf hp hc r hr
  obtain ⟨N₂, h₂⟩ := lngB_ext_cost r hr
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN' hN E R Z te hT hβ hR l hl B
  let D := R.block E Z te l
  let H := R.H l
  let U := R.U E Z te l
  let S := B \ U
  obtain ⟨hReady, hh, _, hY, hreg⟩ := hR l hl
  have hD : D.Ready E.T pad Cf cf r.m₀ r.m₁ r.K r.CR E.f := hReady
  have htf : D.tf ≤ scBigH N := omi_block_tf hD.data.T_pos hN te l
  have hReady' : D.Ready T pad Cf cf r.m₀ r.m₁ r.K r.CR E.f := hT ▸ hD
  have hS : Disjoint S (H.before D H.len) := by
    refine Finset.disjoint_left.mpr fun i hi hiU => ?_
    exact (Finset.mem_sdiff.mp hi).2 hiU
  have hregular := h₁ N ((le_max_left _ _).trans hN') hN E.f D hReady' htf H hh hreg S hS
  have hcost := h₂ N ((le_max_right _ _).trans hN') hN E.β hβ
  let a := startOf (blockLen E.T N) l
  let b := endOf (blockLen E.T N) te l
  let F := fun u => ∑ i ∈ S, ∑ j ∈ Finset.univ.filter (fun j =>
    j ∉ U ∧ ‖(Z u i).1 - (Z u j).1‖ ≤ sc eb N ∧ sc xr N ≤ ‖(Z u i).2 - (Z u j).2‖),
    charge N * ‖E.K N ((Z u i).1 - (Z u j).1)‖
  let A := r.C * logScale N ^ r.m * (charge N / D.ε) * (1 / sc eUm N + scBigH N / sc ehs N)
  let J := (r.m₀ : ℝ) * (32 * Real.pi * (charge N / D.ε) / sc xr N)
  change A + J ≤ scBigH N at hcost
  change (∫ u in (0 : ℝ)..(b - a), F (a + u)) ≤
    r.C * H.Y D D.tf + (S.card : ℝ) * A + (S.card : ℝ) * J at hregular
  rw [intervalIntegral.integral_comp_add_left, add_zero, show a + (b - a) = b by ring] at hregular
  change (∫ u in a..b, F u) ≤ _
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hk : 0 ≤ R.k := (Real.rpow_nonneg (Nat.cast_nonneg N) _).trans hD.k_low
  have hH : 0 ≤ scBigH N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hpow : (N : ℝ) ^ (-r.c) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hr.2.2.2.le)
  have hY' : H.Y D D.tf ≤ r.CR * likelihoodScale N * scBigH N := by
    refine hY.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hk hpow).trans hD.k_up) hH
  have hcard : (S.card : ℝ) ≤ B.card := by
    exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : S ⊆ B)
  calc
    _ ≤ r.C * H.Y D D.tf + (S.card : ℝ) * A + (S.card : ℝ) * J := hregular
    _ = r.C * H.Y D D.tf + (S.card : ℝ) * (A + J) := by ring
    _ ≤ r.C * (r.CR * likelihoodScale N * scBigH N) + (B.card : ℝ) * scBigH N :=
      add_le_add (mul_le_mul_of_nonneg_left hY' hr.2.2.1.le)
        ((mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hcard hH))
    _ = _ := by ring

#print axioms lngB_ext_block

end ChaosF.Proofs
