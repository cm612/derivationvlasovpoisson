module

public import RieszChaos.ProofsB.Cut.TwoVisitDerivative
public import RieszChaos.ProofsB.SwiCut

@[expose] public section
namespace RieszChaos.ProofsB

open scoped BigOperators

def cut_twoVisitFactors {N : ℕ} (i j : Fin N) : Finset (Fin N × Bool) :=
  predictionIndexSet i j ×ˢ Finset.univ

def cut_twoVisitMark {N : ℕ} (i j : Fin N) (right : Bool) : Fin N :=
  if right then j else i

noncomputable def cut_twoVisitC (χ : ℝ → ℝ) (row : ScalesRow) {N : ℕ}
    (i j : Fin N) (Z : Config N) (e : Fin N × Bool) : ℝ :=
  switchC χ row N (Z (cut_twoVisitMark i j e.2)) (Z e.1)

noncomputable def cut_twoVisitS (row : ScalesRow) {N : ℕ}
    (i j : Fin N) (Z : Config N) (e : Fin N × Bool) : ℝ :=
  switchS row N (Z (cut_twoVisitMark i j e.2)) (Z e.1)

theorem cut_twoVisit_switch_eq (χ : ℝ → ℝ) (row : ScalesRow) {N : ℕ}
    (i j : Fin N) (Z : Config N) :
    cutSwitch χ row i j Z =
      1 - ∏ e ∈ cut_twoVisitFactors i j, (1 - cut_twoVisitC χ row i j Z e) := by
  rw [cutSwitch, cut_twoVisitFactors, Finset.prod_product]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  simp [Fintype.prod_bool, cut_twoVisitC, cut_twoVisitMark, mul_comm]

theorem cut_twoVisit_switch {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ}
    (i j : Fin N) (Z : Config N) :
    |cutSwitch χ row i j Z - ∑ e ∈ cut_twoVisitFactors i j, cut_twoVisitC χ row i j Z e| ≤
      cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS row i j Z) / 2 := by
  rw [cut_twoVisit_switch_eq]
  refine (cut_twoVisit_product _ (fun _ _ => swi_C_nonneg hχ ..)
    (fun _ _ => swi_C_le_one hχ ..)).trans ?_
  exact div_le_div_of_nonneg_right
    (cut_twoVisit_pairs_mono _ (fun _ _ => swi_C_nonneg hχ ..)
      (fun _ _ => swi_C_le_S hχ ..)) (by norm_num)

/-- Conditional directional-derivative remainder from an edgewise bound. -/
theorem cut_twoVisit_switch_fderiv {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    {N : ℕ} (i j : Fin N) (Z V : Config N) {m B : ℝ} (hB : 0 ≤ B)
    {D : (Fin N × Bool) → Config N →L[ℝ] ℝ}
    (hm : ∀ e ∈ cut_twoVisitFactors i j,
      HasFDerivAt (fun z => cut_twoVisitC χ row i j z e) (D e) Z)
    (hD : ∀ e ∈ cut_twoVisitFactors i j, |m * D e V| ≤ B * cut_twoVisitS row i j Z e) :
    |m * fderiv ℝ (cutSwitch χ row i j) Z V -
        ∑ e ∈ cut_twoVisitFactors i j, m * D e V| ≤
      B * cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS row i j Z) := by
  rw [show cutSwitch χ row i j = (fun z =>
    1 - ∏ e ∈ cut_twoVisitFactors i j, (1 - cut_twoVisitC χ row i j z e)) from
      funext (cut_twoVisit_switch_eq χ row i j)]
  rw [cut_twoVisit_fderiv _ hm V, Finset.mul_sum]
  simp_rw [← mul_assoc]
  exact cut_twoVisit_derivative_sum _ hB (fun _ _ => swi_C_nonneg hχ ..)
    (fun _ _ => swi_C_le_one hχ ..) (fun _ _ => swi_C_le_S hχ ..) hD

end RieszChaos.ProofsB
