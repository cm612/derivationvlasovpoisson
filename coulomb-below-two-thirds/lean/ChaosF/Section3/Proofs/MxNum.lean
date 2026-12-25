module

public import ChaosF.Section3.Proofs.MxCnt
public import ChaosF.Section3.Proofs.MkGiven

/-! # Part F, Section 3: the numerical facts of `mixed_impulse` (FILE MxNum, prefix `mx_`)

All are exponent inequalities; use them with `mx_absorb C a b h` (`C·sc a ≤ sc b` for large `N`) or `mx_logabs` (`C·L^p·sc a ≤ sc b`).
Here `hh = sc(eh0 - α eP)`, `α = aStar` (medium, secondary) or `2 cStar` (primary), `bb = mx_bcl`, `l0 = hh/bb`, `W = sc eW`, `Wr = sc eWr`,
`H = sc eH`, `k ≍ N^ep`, `s² = N^(β-1)`, `s²ε`... as in `MxCnt`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical

/-- A constant and a power of the logarithm are absorbed by a power gap. -/
lemma mx_logabs (C : ℝ) (p : ℕ) (a b : ℝ) (hab : a < b) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C * logScale N ^ p * sc a N ≤ sc b N := by
  obtain ⟨K, hK, hlog⟩ := mg_log_pow p ((b - a) / 2) (by linarith)
  obtain ⟨N₁, hN₁⟩ := mx_absorb (|C| * K) (a + (b - a) / 2) b (by linarith)
  refine ⟨max N₁ 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 ≤ logScale N ^ p := by
    refine pow_nonneg ?_ p
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    exact Real.log_nonneg (by linarith)
  have h1 : C * logScale N ^ p ≤ |C| * K * sc ((b - a) / 2) N := by
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self C) (hlog N hN2) hL (abs_nonneg C)
  refine le_trans (mul_le_mul_of_nonneg_right h1 (mx_sc_nonneg a N)) ?_
  rw [mul_assoc, mx_sc_add _ _ N hN0, add_comm ((b - a) / 2) a]
  exact hN₁ N (le_trans (le_max_left _ _) hN)

/-- The exponent of `hh` and of `bb` of a class. -/
noncomputable def mx_ehh : Cls → ℝ
  | .primary => eh0 - 2 * cStar * eP
  | _ => eh0 - aStar * eP
noncomputable def mx_ebb : Cls → ℝ
  | .primary => eb + cStar * eP
  | .medium => eb + aStar / 2 * eP
  | .secondary => ebs

lemma mx_hh_eq (N : ℕ) (κ : Cls) : mx_hh N κ = sc (mx_ehh κ) N := by cases κ <;> rfl
lemma mx_bcl_eq (N : ℕ) (κ : Cls) : mx_bcl N κ = sc (mx_ebb κ) N := by cases κ <;> rfl

/-- The exponent facts per class (checked for `β ∈ [7/10, 739/1000]` through the worst value); `el0 = ehh - ebb`, `es = (β-1)/2 ≤ -261/2000`,
`ek = 100315 eta`, `δ' = eta`. -/
lemma mx_exps (κ : Cls) :
    -- `1/Wr ≪ H/hh` (endpoints, `D(R_♭)`)
    -eWr < eH - mx_ehh κ ∧
    -- `hh ≪ Wr²`
    mx_ehh κ < 2 * eWr ∧
    -- `hh ≤ he`, `hh ≪ H Wr`
    mx_ehh κ ≤ ehe ∧ mx_ehh κ - eH < eWr ∧
    -- `N^δ' √k s/W² ≪ H/hh` (main term, permanent test)
    eta + 100315 * eta / 2 + (739 / 1000 - 1) / 2 - 2 * eW < eH - mx_ehh κ ∧
    -- `k s²/W³ ≪ H/hh` (end jump, permanent test)
    100315 * eta + (739 / 1000 - 1) - 3 * eW < eH - mx_ehh κ ∧
    -- `bb ≫ hh W^{3/2}`
    mx_ehh κ + 3 / 2 * eW < mx_ebb κ ∧
    -- annular: `hh l0^{4/3} ≪ 1`
    mx_ehh κ + 4 / 3 * (mx_ehh κ - mx_ebb κ) < 0 ∧
    -- annular: `hh l0 ≪ Wr^{1/2}`
    mx_ehh κ + (mx_ehh κ - mx_ebb κ) < eWr / 2 ∧
    -- annular: `k l0² √(qW/H) ≪ 1` (`ay:par`, third)
    100315 * eta + 2 * (mx_ehh κ - mx_ebb κ) + (-1 + eW - eH) / 2 < 0 ∧
    -- annular: `l0 hh ≪ 1`
    (mx_ehh κ - mx_ebb κ) + mx_ehh κ < 0 ∧
    -- annular end jump: `k s² l0² ≪ H/hh`
    100315 * eta + (739 / 1000 - 1) + 2 * (mx_ehh κ - mx_ebb κ) < eH - mx_ehh κ ∧
    -- annular main term: `N^δ' √k s W l0² ≪ H/hh`
    eta + 100315 * eta / 2 + (739 / 1000 - 1) / 2 + eW + 2 * (mx_ehh κ - mx_ebb κ) < eH - mx_ehh κ ∧
    -- annular main term, unrestricted: `N^δ' √k s W² l0³ ≪ H/hh`
    eta + 100315 * eta / 2 + (739 / 1000 - 1) / 2 + 2 * eW + 3 * (mx_ehh κ - mx_ebb κ) < eH - mx_ehh κ := by
  cases κ <;> norm_num [mx_ehh, mx_ebb, eWr, eH, eh0, cStar, aStar, eP, ehe, eW, eb, ebs, eta]

/-- Velocity guards, and the crowding number against `U²` (`q ≪`): `guard ≪ Wr`, `N^{18 eta} s² p^{1/2} / W² ≪ 1`. -/
lemma mx_exps2 :
    eD EStar < eWr ∧ eD aStar < eWr ∧ eds < eWr ∧
    3 * (6 * eta) + 100315 * eta / 2 + (739 / 1000 - 1) - 2 * eW < 0 := by
  norm_num [eD, ed0, EStar, aStar, eP, eWr, eds, eta, eW]

/-- The restricted version (primary, `ay:par`, fourth), at both ends of `[cStar, EStar]` and hence on the whole interval: with `Uc = sc(-v2 g eP)` and
`N^{1/100000}` of room. -/
lemma mx_exps_res (g : ℝ) (h1 : cStar ≤ g) (h2 : g ≤ EStar) :
    -- `N^δ' √k s W² l0³ (N^δ Uc)^{1/2} ≪ H/hh`
    eta + 100315 * eta / 2 + (739 / 1000 - 1) / 2 + 2 * eW + 3 * (mx_ehh .primary - mx_ebb .primary) + (-(v2 g) * eP + 1 / 100000) / 2 <
      eH - mx_ehh .primary ∧
    -- `B_g ≪ bb / (N^δ Uc)^{3/2}`, `B_g ≤ hh`, `W ≪ Uc`
    eB g + 3 / 2 * (1 / 100000 + -(v2 g) * eP) < mx_ebb .primary ∧ eB g < mx_ehh .primary ∧ eW < -(v2 g) * eP := by
  have e : v2 g = 30 / 10000 + (g - cStar) / (EStar - cStar) * (7188 / 10000 - 30 / 10000) := rfl
  have hE : EStar - cStar = 10751 / 10000 := by norm_num [EStar, cStar]
  rw [e, hE]
  simp only [EStar, cStar] at h1 h2 ⊢
  simp only [mx_ehh, mx_ebb, eB]
  simp only [eW, eH, eh0, eP, eb, eta, cStar]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring_nf <;> linarith

end ChaosF.Proofs
