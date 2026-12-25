module

public import ChaosF.Section7.Proofs.TasmBase
public import ChaosF.Section7.Proofs.MktNearCls

/-! # Job MKt, step (1) of `mkt_fourth`: a near pair lies in a dyadic tube

For a pair of marks `w, w'` near on the step (`pr ≤ d₊`) with speeds `≤ L2`, the dyadic lemma `mkt_dyadic_arith`
gives scales `r_a = ε 2^a`, `u_b = (ε/h) 2^b` (both `≤ 2^K` in the index) with `pr ≤ r_a ≤ 2 pr`, `pu ≤ u_b ≤ 2 pu`,
`r_a ≤ 2 h u_b` and `pb ≤ 4 q/(r_a u_b)`.  At a time `t₀` of the step where the marks are within `2 pr`
(`mkt_pr_facts`), the speed difference is at most `3 pu ≤ 4 u_b` by `tasm_rel_vel`, since the coarse drift
`C τ · 2 pr` is at most `pu / 2`.  So the pair lies in the tube `{∃ t ∈ [s, s+h], |Δx| ≤ 2 r_a, |Δv| ≤ 4 u_b}`
for every window `[s, s+h] ⊇ [a, b]` inside `[α, α+τ]` (`mkt_window_exists`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical

/-- The facts on `pr`, `pu` of one pair: `ε ≤ pr`, `pr ≤ h pu`, and a time `t₀` of the step with
`|Δx(t₀)| ≤ 2 pr` (`pr` is an infimum, so a point below `2 pr` exists). -/
theorem mkt_pr_facts {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase)
    (hab : I.a ≤ I.b) (hε : 0 < E.ε N) (hh : 0 < I.h) :
    E.ε N ≤ I.pr E back z z' ∧ I.pr E back z z' ≤ I.h * I.pu E back z z' ∧
      ∃ t₀ ∈ Icc I.a I.b, ‖(I.path E back t₀ z).1 - (I.path E back t₀ z').1‖ ≤ 2 * I.pr E back z z' := by
  have hpr : I.pr E back z z' = sInf ((fun u => max (E.ε N) ‖(I.path E back u z).1 - (I.path E back u z').1‖) ''
      Icc I.a I.b) := rfl
  have hpu : I.pr E back z z' / I.h ≤ I.pu E back z z' := by
    unfold Step.pu; exact le_max_right _ _
  have hne : ((fun u => max (E.ε N) ‖(I.path E back u z).1 - (I.path E back u z').1‖) ''
      Icc I.a I.b).Nonempty := ⟨_, I.a, ⟨le_rfl, hab⟩, rfl⟩
  have hlow : E.ε N ≤ I.pr E back z z' := by
    rw [hpr]
    exact le_csInf hne (by rintro _ ⟨u, -, rfl⟩; exact le_max_left _ _)
  have hpos : 0 < I.pr E back z z' := hε.trans_le hlow
  have hlt : sInf ((fun u => max (E.ε N) ‖(I.path E back u z).1 - (I.path E back u z').1‖) ''
      Icc I.a I.b) < 2 * I.pr E back z z' := by
    rw [← hpr]; linarith
  obtain ⟨x, ⟨t₀, ht₀, hx⟩, hxlt⟩ := exists_lt_of_csInf_lt hne hlt
  refine ⟨hlow, ?_, t₀, ht₀, ?_⟩
  · have := (div_le_iff₀ hh).1 hpu
    linarith [mul_comm I.h (I.pu E back z z')]
  · rw [← hx] at hxlt
    have h1 := (le_max_right (E.ε N) ‖(I.path E back t₀ z).1 - (I.path E back t₀ z').1‖).trans hxlt.le
    exact h1

/-- A window `[s, s + h]` of length `h = I.h` inside `[α, α+τ]` containing the step `[a, b]`. -/
theorem mkt_window_exists (α τ a b h : ℝ) (hh : 0 < h) (hhτ : h ≤ τ) (hα : α ≤ a) (hab : a ≤ b)
    (hlen : b - a ≤ h) (hb : b ≤ α + τ) :
    ∃ s : ℝ, α ≤ s ∧ s ≤ a ∧ b ≤ s + h ∧ s + h ≤ α + τ := by
  refine ⟨min a (α + τ - h), ?_, min_le_left _ _, ?_, ?_⟩
  · exact le_min hα (by linarith)
  · rcases le_total a (α + τ - h) with h1 | h1
    · rw [min_eq_left h1]; linarith
    · rw [min_eq_right h1]; linarith
  · have := min_le_right a (α + τ - h); linarith

/-- **Near pair in a dyadic tube** (step (1) of `mkt_fourth`). -/
theorem mkt_near_class {N : ℕ} (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (F : Pred) (L : Restart N) (back : Bool)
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
        4 * charge N / (F.E.ε N * 2 ^ a * (F.E.ε N / L.I.h * 2 ^ b)) := by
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
  refine ⟨a, b, haK, hbK, t₀, ⟨hs2.trans ht₀.1, ht₀.2.trans hs3⟩, ?_, hvel, ?_⟩
  · linarith
  · exact g7

end ChaosF.Proofs
