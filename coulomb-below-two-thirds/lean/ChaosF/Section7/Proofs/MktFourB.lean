module

public import ChaosF.Section7.Proofs.MktNearTube

/-! # Job MKt, step (1') of `mkt_fourth`: near pairs with ordered dyadic scales

Copy of `mkt_near_class` (MktNearTube.lean) with the additional ordering `r_a ≤ 2 h u_b`, i.e.
`ε 2^a ≤ 2 ε 2^b`, which makes the radius `2 r_a` of the tube admissible in `mkt_four_class`
(`r ≤ (t₂ - t₁) U`).  Proof of the ordering: `ε 2^a ≤ 2 pr ≤ 2 h pu ≤ 2 h u_b`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical

theorem mkt_near_cover {N : ℕ} (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (F : Pred) (L : Restart N) (back : Bool)
    (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (L2 dp : ℝ) (K : ℕ) (w w' : Phase)
    (hε : 0 < F.E.ε N)
    (hab : L.I.a ≤ L.I.b) (hlen : L.I.b - L.I.a ≤ L.I.h) (hh : 0 < L.I.h) (hh1 : L.I.h ≤ 1)
    (hα : F.α ≤ L.I.a) (hbτ : L.I.b ≤ F.α + scTau N) (hhτ : L.I.h ≤ scTau N)
    (hτ0 : 0 ≤ scTau N) (hτpad : scTau N ≤ pad / 2) (hCτ : Cf * scTau N ≤ 1 / 4)
    (hCτ2 : Cf * scTau N ^ 2 ≤ 1 / 2)
    (hv1 : ‖w.2‖ ≤ L2) (hv2 : ‖w'.2‖ ≤ L2) (hL2 : 0 ≤ L2)
    (hnear : L.I.pr F.E back w w' ≤ dp)
    (hK : 4 * L2 + 2 * dp ≤ F.E.ε N * 2 ^ K)
    (s : ℝ) (hs1 : F.α ≤ s) (hs2 : s ≤ L.I.a) (hs3 : L.I.b ≤ s + L.I.h) (hs4 : s + L.I.h ≤ F.α + scTau N) :
    ∃ a b : ℕ, a ≤ K ∧ b ≤ K ∧ ∃ t₀ ∈ Icc s (s + L.I.h),
      ‖(F.E.φ t₀ (L.I.from' back) w).1 - (F.E.φ t₀ (L.I.from' back) w').1‖ ≤ 2 * (F.E.ε N * 2 ^ a) ∧
      ‖(F.E.φ t₀ (L.I.from' back) w).2 - (F.E.φ t₀ (L.I.from' back) w').2‖ ≤ 4 * (F.E.ε N / L.I.h * 2 ^ b) ∧
      charge N / (L.I.pr F.E back w w' * L.I.pu F.E back w w') ≤
        4 * charge N / (F.E.ε N * 2 ^ a * (F.E.ε N / L.I.h * 2 ^ b)) ∧
        F.E.ε N * 2 ^ a ≤ 2 * (F.E.ε N * 2 ^ b) ∧ F.E.ε N * 2 ^ a ≤ 2 * dp := by
  obtain ⟨hp1, hp2, t₀, ht₀, hx⟩ := mkt_pr_facts L.I F.E back w w' hab hε hh
  have hpr0 : 0 ≤ L.I.pr F.E back w w' := (hε.le).trans hp1
  have hq : 0 ≤ charge N := by
    rw [show charge N = (N : ℝ)⁻¹ from rfl]; positivity
  have hdp0 : 0 ≤ dp := hε.le.trans (hp1.trans hnear)
  have hpu_le : L.I.pu F.E back w w' ≤ 2 * L2 + dp / L.I.h := by
    unfold Step.pu
    have h2 : 0 ≤ dp / L.I.h := div_nonneg hdp0 hh.le
    apply max_le
    · have := norm_sub_le w.2 w'.2
      linarith
    · have : L.I.pr F.E back w w' / L.I.h ≤ dp / L.I.h := div_le_div_of_nonneg_right hnear hh.le
      linarith
  have hpu_ge : ‖w.2 - w'.2‖ ≤ L.I.pu F.E back w w' := by
    unfold Step.pu; exact le_max_left _ _
  have hK1 : 2 * dp ≤ F.E.ε N * 2 ^ K := by linarith
  have hK2 : 2 * (2 * L2 + dp / L.I.h) * L.I.h ≤ F.E.ε N * 2 ^ K := by
    have e : 2 * (2 * L2 + dp / L.I.h) * L.I.h = 4 * L2 * L.I.h + 2 * dp := by
      have := div_mul_cancel₀ dp hh.ne'
      linear_combination 2 * this
    have h4 : 4 * L2 * L.I.h ≤ 4 * L2 := by nlinarith
    rw [e]; linarith
  obtain ⟨a, b, haK, hbK, g1, g2, g3, g4, g5, g6, g7⟩ :=
    mkt_dyadic_arith (F.E.ε N) L.I.h (L.I.pr F.E back w w') (L.I.pu F.E back w w') dp (2 * L2 + dp / L.I.h)
      (charge N) K hε hh hq hp1 hp2 hnear hpu_le hK1 hK2
  have hpu0 : 0 ≤ L.I.pu F.E back w w' := by nlinarith
  have hub0 : 0 ≤ F.E.ε N / L.I.h * 2 ^ b := by positivity
  have ht₀' : t₀ ∈ Icc F.α (F.α + scTau N) := ⟨hα.trans ht₀.1, ht₀.2.trans hbτ⟩
  have hrel := tasm_rel_vel (L.I.from' back) P Bs T pad Cf cf hS w w' t₀ (2 * L.I.pr F.E back w w') ht₀'
    hτpad hτ0 hCτ2 hx
  have hA : Cf * scTau N * (2 * L.I.pr F.E back w w') ≤ (1 / 4) * (2 * L.I.pr F.E back w w') :=
    mul_le_mul_of_nonneg_right hCτ (by linarith)
  have hB : L.I.h * L.I.pu F.E back w w' ≤ L.I.pu F.E back w w' := mul_le_of_le_one_left hpu0 hh1
  have hC : Cf * scTau N * (2 * L.I.pr F.E back w w') ≤ L.I.pu F.E back w w' / 2 := by
    linarith
  have hx' : ‖(F.E.φ t₀ (L.I.from' back) w).1 - (F.E.φ t₀ (L.I.from' back) w').1‖ ≤
      2 * L.I.pr F.E back w w' := hx
  have hvel : ‖(F.E.φ t₀ (L.I.from' back) w).2 - (F.E.φ t₀ (L.I.from' back) w').2‖ ≤
      4 * (F.E.ε N / L.I.h * 2 ^ b) := by
    linarith
  have hord : F.E.ε N * 2 ^ a ≤ 2 * (F.E.ε N * 2 ^ b) := by
    have e1 : L.I.h * (F.E.ε N / L.I.h * 2 ^ b) = F.E.ε N * 2 ^ b := by field_simp
    have e2 := mul_le_mul_of_nonneg_left g3 hh.le
    linarith [g2, hp2, e1, e2]
  refine ⟨a, b, haK, hbK, t₀, ⟨hs2.trans ht₀.1, ht₀.2.trans hs3⟩, ?_, hvel, ?_, hord, g5⟩
  · linarith
  · exact g7


end ChaosF.Proofs
