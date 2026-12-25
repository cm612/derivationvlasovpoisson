module

public import ChaosF.Section7.Proofs.MktFourA
public import ChaosF.Section7.Proofs.MktFourB
public import ChaosF.Section7.Proofs.MktFourC
public import ChaosF.Section7.Proofs.MktFourCls
public import ChaosF.Section7.Proofs.MktFourDeg
public import ChaosF.Section7.Proofs.MktFourArith
public import ChaosF.Section7.Proofs.MktArith
public import ChaosF.Section7.Proofs.ArrProbeWindow
public import ChaosF.Section7.Proofs.PthWorkScales

/-! # Job MKt, step (4') of `mkt_fourth`: the arithmetic of one class (pure real lemmas) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical

/-- **One class, total**: the weighted count of the class `(r, u)` at the shell `z'`, with the factor `2 q/z'`
of `tasm_sum_shell` and the weight `2q/(r u)`, is at most `131072 C L⁴ D · (N τ z' f') √(q h)`. -/
theorem mkt_class_total (N h r u τ z' R h' L4 D C₀ : ℝ) (hN : 0 < N) (hh : 0 < h) (hr : 0 < r) (hu : 0 < u)
    (hτ : 0 ≤ τ) (hz : 0 < z') (hR : 0 < R) (hh' : 0 ≤ h') (hD : 0 ≤ D) (hL : 0 ≤ L4) (hC : 0 ≤ C₀)
    (hrd : r ≤ (N * h) ^ (-(1 / 2 : ℝ))) :
    2 * ((N⁻¹) / z') * ((2 * (N⁻¹) / (r * u)) * (C₀ * L4 * ((z' / R) ^ 2 *
      (N ^ 4 * (τ * R ^ 2) * (8 * h' * R ^ 2) * (h * (4 * r) ^ 2 * (4 * u) * min 1 ((4 * u) ^ 3)))) * D)) ≤
      131072 * (C₀ * L4 * D) * ((N * τ * z' * (N * h' * R ^ 2)) * Real.sqrt ((N⁻¹) * h)) := by
  have hA := mkt_class_arith N ((N⁻¹)) h r u τ z' R h' L4 D C₀ hN rfl hh hr hu hτ hz hR hh' hD hL hC
  have hB := mkt_class_sum N ((N⁻¹)) h r u τ z' (N * h' * R ^ 2) hN rfl hh hr hrd hu hτ hz.le
    (by positivity)
  have hK : 0 ≤ 131072 * (C₀ * L4 * D) := by positivity
  have hB' := mul_le_mul_of_nonneg_left hB hK
  exact hA.trans hB'

/-- The weight of a near pair is nonnegative. -/
theorem mkt_pb_nonneg {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) (hab : I.a ≤ I.b)
    (hε : 0 < E.ε N) (hh : 0 < I.h) : 0 ≤ I.pb E back z z' := by
  obtain ⟨hp1, -, -⟩ := mkt_pr_facts I E back z z' hab hε hh
  have hpu : 0 ≤ I.pu E back z z' := by
    unfold Step.pu
    exact le_max_of_le_right (div_nonneg (by linarith) hh.le)
  unfold Step.pb
  apply div_nonneg
  · rw [show charge N = (N : ℝ)⁻¹ from rfl]; positivity
  · exact mul_nonneg (by linarith) hpu

/-- Smallness of the scales for large `N` (the conditions of `tasm_triple_class`). -/
theorem mkt_small (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      scTau N ≤ pad / 2 ∧ scRho N ≤ scRf N ∧ 0 < F.E.ε N ∧ Cf * scTau N ≤ 1 / 4 ∧
        Cf * scTau N ^ 2 ≤ 1 / 2 ∧ 0 < scTau N ∧ scTau N ≤ 1 ∧ 0 < Cf := by
  obtain ⟨N₃, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₄, hscales⟩ := pth_work_scales Cf
  refine ⟨max N₃ (max N₄ 2), fun F N s hN hS => ?_⟩
  have hN3 : N₃ ≤ N := (le_max_left _ _).trans hN
  have hN4 : N₄ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have h2 : 2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨hτpad, hRρ, hε⟩ := hpad F N s hN3 hS
  have hτ : 0 < scTau N := by unfold scTau powScale; positivity
  have hτ1 : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hRf : 0 < scRf N := by unfold scRf powScale; positivity
  have hsmall := (hscales N hN4 hS.two).1
  have hBf1 : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hCf := hS.env.data.C_pos
  have hCτ : Cf * scTau N ≤ 1 / 4 := by
    have : 0 ≤ scRf N / scTau N := div_nonneg hRf.le hτ.le
    nlinarith
  have hCτ2 : Cf * scTau N ^ 2 ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hτ1 (mul_nonneg hCf.le hτ.le)
    nlinarith
  exact ⟨hτpad, hRρ, hε, hCτ, hCτ2, hτ, hτ1, hCf⟩

/-- The degree-type bound: `⌈x⌉₊` and `⌈y⌉₊` with `x, y ≥ 0`: `4 max(⌈x⌉,⌈y⌉)³ ≤ 4 (x + y + 2)³`. -/
theorem mkt_D_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((4 * (max ⌈x⌉₊ ⌈y⌉₊) ^ 3 : ℕ) : ℝ) ≤ 4 * (x + y + 2) ^ 3 := by
  have h1 : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx).le
  have h2 : (⌈y⌉₊ : ℝ) ≤ y + 1 := (Nat.ceil_lt_add_one hy).le
  have h3 : max (⌈x⌉₊ : ℝ) (⌈y⌉₊ : ℝ) ≤ x + y + 2 := max_le (by linarith) (by linarith)
  have h0 : (0 : ℝ) ≤ max (⌈x⌉₊ : ℝ) (⌈y⌉₊ : ℝ) := le_max_of_le_left (Nat.cast_nonneg _)
  have h4 : max (⌈x⌉₊ : ℝ) (⌈y⌉₊ : ℝ) ^ 3 ≤ (x + y + 2) ^ 3 := pow_le_pow_left₀ h0 h3 3
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_max]
  push_cast
  linarith

/-- Arithmetic of the omitted set: `(2 + Cl Y)(Cq X) ≤ C (Y X)` for `Y ≥ 1`, `C ≥ (2 + Cl) Cq`. -/
theorem mkt_card_arith (Cl Cq Y X C : ℝ) (hCl : 0 ≤ Cl) (hCq : 0 ≤ Cq) (hY : 1 ≤ Y) (hX : 0 ≤ X)
    (hC : (2 + Cl) * Cq ≤ C) : (2 + Cl * Y) * (Cq * X) ≤ C * (Y * X) := by
  have h1 : 2 + Cl * Y ≤ (2 + Cl) * Y := by nlinarith
  have h2 : 0 ≤ Cq * X := mul_nonneg hCq hX
  calc (2 + Cl * Y) * (Cq * X) ≤ (2 + Cl) * Y * (Cq * X) := mul_le_mul_of_nonneg_right h1 h2
    _ = ((2 + Cl) * Cq) * (Y * X) := by ring
    _ ≤ C * (Y * X) := mul_le_mul_of_nonneg_right hC (mul_nonneg (by linarith) hX)

end ChaosF.Proofs
