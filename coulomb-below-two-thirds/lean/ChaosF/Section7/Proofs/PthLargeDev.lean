module

public import ChaosF.Section7.Proofs.PthLargeRow
public import ChaosF.Section4.Proofs.RatioPrefix
public import ChaosF.Section4.Proofs.PointwiseOmissions

@[expose] public section

namespace ChaosF.Proofs
open Set ChaosF.S6 ChaosF.S7

/-- The relative step deviation of a near pair is controlled by its price speed. -/
theorem pth_large_dev {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
    {c₀ Λ : ℝ} {m₁ : ℕ} {S₀ : Finset (Fin N)} (hlist : StepList L.I F.E χ Z c₀ Λ m₁ S₀)
    (hΛ : 0 ≤ Λ) (hh : 0 < L.I.h) (hd : L.I.d ≤ dPlus L.I.h N) (back : Bool)
    (i j : Fin N) (hij : Ne F L back (Z (L.I.from' back)) S₀ i j)
    (hr : 0 < L.I.pr F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) j)) :
    ∀ u ∈ Icc L.I.a L.I.b, ‖L.I.dev F.E Z back u i - L.I.dev F.E Z back u j‖ ≤
      2*Λ*(L.I.h*(L.I.h+a0 L.I.d N) + Λ*(powScale (-9000) N *
        L.I.pu F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) j))) := by
  intro u hu
  let X := Z (L.I.from' back)
  let A := L.I.h*(L.I.h+a0 L.I.d N)
  let B := Λ*(powScale (-9000) N * L.I.pu F.E back (X i) (X j))
  have hji : Ne F L back X S₀ j i :=
    ⟨hij.2.1, hij.1, hij.2.2.1.symm,
      (pointwise_near_symm L.I F.E back (X i) (X j)).mp hij.2.2.2⟩
  have hr' : 0 < L.I.pr F.E back (X j) (X i) := (ratio_pr_symm L.I F.E back (X i) (X j)) ▸ hr
  have hri := pth_large_row F L X back Λ S₀ (hlist.prices back) i j hij hr hh hd
  have hrj := pth_large_row F L X back Λ S₀ (hlist.prices back) j i hji hr' hh hd
  rw [ratio_pu_symm L.I F.E back (X j) (X i)] at hrj
  have hi : ‖L.I.dev F.E Z back u i‖ ≤ Λ * (A+B) :=
    (hlist.pointwise back i hij.1 u hu).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hri) hΛ)
  have hj : ‖L.I.dev F.E Z back u j‖ ≤ Λ * (A+B) :=
    (hlist.pointwise back j hij.2.1 u hu).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hrj) hΛ)
  change ‖L.I.dev F.E Z back u i - L.I.dev F.E Z back u j‖ ≤ 2 * Λ * (A+B)
  exact (norm_sub_le _ _).trans ((add_le_add hi hj).trans_eq (by ring))

end ChaosF.Proofs
