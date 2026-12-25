module

public import ChaosF.Section7.Proofs.HatErrA

/-! # hat_error pieces (see hatbrief) -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6

theorem hte_powScale_nonneg (j : ℤ) (N : ℕ) : 0 ≤ powScale j N := by
  unfold powScale
  exact Real.rpow_nonneg (Nat.cast_nonneg N) _

theorem hte_charge_nonneg (N : ℕ) : 0 ≤ charge N := by
  unfold charge
  exact inv_nonneg.2 (Nat.cast_nonneg N)

theorem hte_pr_nonneg (F : Pred) {N : ℕ} (L : Restart N) (back : Bool) (z z' : Phase) : 0 ≤ L.I.pr F.E back z z' := by
  unfold Step.pr
  refine Real.sInf_nonneg fun x hx => ?_
  obtain ⟨u, _, rfl⟩ := hx
  exact le_trans (norm_nonneg _) (le_max_right _ _)

theorem hte_pb_nonneg (F : Pred) {N : ℕ} (L : Restart N) (back : Bool) (z z' : Phase) : 0 ≤ L.I.pb F.E back z z' := by
  have h1 := hte_pr_nonneg F L back z z'
  have h2 : 0 ≤ L.I.pu F.E back z z' := by
    unfold Step.pu
    exact le_trans (norm_nonneg _) (le_max_left _ _)
  unfold Step.pb
  exact div_nonneg (hte_charge_nonneg N) (mul_nonneg h1 h2)

theorem hte_bn_nonneg (F : Pred) {N : ℕ} (L : Restart N) (back : Bool) (Z : Config N) (S₀ : Finset (Fin N)) (i l : Fin N) :
    0 ≤ bn F L back Z S₀ i l := by
  unfold bn
  split_ifs
  · exact hte_pb_nonneg F L back (Z i) (Z l)
  · exact le_refl 0

theorem hte_Bker_nonneg (F : Pred) {N : ℕ} (L : Restart N) (back : Bool) (r : ℝ) (z z' : Phase)
    (hh : 0 ≤ L.I.h) (hab : L.I.a ≤ L.I.b) : 0 ≤ L.I.Bker F.E back r z z' := by
  unfold Step.Bker
  refine mul_nonneg (div_nonneg (hte_charge_nonneg N) hh) (intervalIntegral.integral_nonneg hab fun u _ => ?_)
  exact inv_nonneg.2 (pow_nonneg (le_trans (norm_nonneg _) (le_max_right _ _)) _)

theorem hte_miss_nonneg (F : Pred) {N : ℕ} (L : Restart N) (Z : ℝ → Config N) (K : Pos → Pos) (back : Bool)
    (S : Finset (Fin N)) (i : Fin N) (hab : L.I.a ≤ L.I.b) : 0 ≤ L.I.miss F.E Z K back S i := by
  unfold Step.miss
  refine Finset.sum_nonneg fun k _ => intervalIntegral.integral_nonneg hab fun u _ => ?_
  exact mul_nonneg (hte_charge_nonneg N) (norm_nonneg _)

theorem hte_dvv_nonneg (F : Pred) {N : ℕ} (L : Restart N) (Z : ℝ → Config N) (r : Fin N) : 0 ≤ dvv F L Z r := by
  unfold dvv
  refine Real.sSup_nonneg fun x hx => ?_
  obtain ⟨p, _, rfl⟩ := hx
  exact norm_nonneg _

/-- Nonnegativity of the summands (norms, sums of nonnegative weights). -/
theorem hte_terms_nonneg (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (Lm : ℝ) {N : ℕ}
    (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos) (S₀ S : Finset (Fin N))
    (κ c c₀ Λ₀ Λ Λ₁ : ℝ) (m₁ : ℕ) (hS : ∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hD : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S) (i : Fin N) (back : Bool) :
    0 ≤ Drow F L back (Z (L.I.from' back)) i ∧ 0 ≤ L.I.h * scRf N ∧
      0 ≤ hteNear F L back Z S₀ Lm i ∧
      0 ≤ matT F L back (Z (L.I.from' back)) (rr L) S₀ (dvv F L Z) i ∧
      0 ≤ ∑ back' : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back' S₀ i := by
  have hok := hD.ok
  have hab : L.I.a ≤ L.I.b := hok.order
  have hh : 0 ≤ L.I.h := by
    rcases hok.level with h1 | h1
    · unfold Restart.Outer at h1
      rw [h1.1]
      exact hte_powScale_nonneg _ N
    · unfold Restart.InnerL at h1
      rw [h1.1]
      exact hte_powScale_nonneg _ N
  have hsc : 0 ≤ scRf N := hte_powScale_nonneg _ N
  have hrr : 0 ≤ rr L := by
    unfold rr dPlus
    exact div_nonneg (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg N) hh) _) (hte_powScale_nonneg _ N)
  refine ⟨?_, mul_nonneg hh hsc, ?_, ?_, ?_⟩
  · unfold Drow
    refine mul_nonneg (mul_nonneg hsc (hte_charge_nonneg N)) (Finset.sum_nonneg fun l _ => ?_)
    exact intervalIntegral.integral_nonneg hab fun u _ => inv_nonneg.2 (pow_nonneg (add_nonneg hrr (norm_nonneg _)) _)
  · unfold hteNear
    exact Finset.sum_nonneg fun l _ => hte_bn_nonneg F L back _ S₀ i l
  · unfold matT
    refine mul_nonneg (sq_nonneg _) (add_nonneg (hte_dvv_nonneg F L Z i) (Finset.sum_nonneg fun l _ => ?_))
    exact mul_nonneg (hte_Bker_nonneg F L back _ _ _ hh hab) (add_nonneg (hte_dvv_nonneg F L Z i) (hte_dvv_nonneg F L Z l))
  · exact Finset.sum_nonneg fun back' _ => hte_miss_nonneg F L Z _ back' S₀ i hab
