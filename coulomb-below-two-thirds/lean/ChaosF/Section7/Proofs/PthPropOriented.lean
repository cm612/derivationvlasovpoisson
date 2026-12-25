module

public import ChaosF.Section7.Proofs.PthPropSymm

@[expose] public section

namespace ChaosF.Proofs
open Set S6 S7

/-- On symmetric pairs the endpoint contributions give twice the oriented propagation sum. -/
theorem pth_prop_oriented {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (κ z : ℝ) (b : Bool) (S : Finset (Fin N))
    (R : Fin N → Fin N → Prop) (h : ∀ i j, R i j → R j i) :
    pth_total S R (fun i j => pth_W F L Z U κ b z i j * pth_x_prop F L Z S b z i j) =
      2 * L.Ltime * pth_total S R (fun i j =>
        pth_W F L Z U κ b z i j * ∑ k ∈ (S.erase i).erase j,
          Tw F L b (Z (L.I.from' b)) (Icc F.α F.θ) i k * (dvv F L Z i + dvv F L Z k)) := by
  let g (i j : Fin N) : ℝ :=
    pth_W F L Z U κ b z i j * ∑ k ∈ (S.erase i).erase j,
      Tw F L b (Z (L.I.from' b)) (Icc F.α F.θ) i k * (dvv F L Z i + dvv F L Z k)
  have he (i j : Fin N) :
      pth_W F L Z U κ b z i j * pth_x_prop F L Z S b z i j =
        L.Ltime * (g i j + g j i) := by
    unfold pth_x_prop g
    rw [Finset.sum_add_distrib, Finset.erase_right_comm (s := S) (a := j) (b := i),
      pth_prop_weight_symm F L Z U κ z b j i]
    ring
  simp_rw [he]
  rw [pth_total_mul, pth_total_add, pth_prop_swap S R h g]
  change L.Ltime * (pth_total S R g + pth_total S R g) = 2 * L.Ltime * pth_total S R g
  ring

end ChaosF.Proofs
