module
public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.W1HatFiniteIndex
public import ChaosF.Section7.Proofs.W1HatVisitScale

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical

/-- The visit theorem controls U/min(1,speed). Converting to W does
not lose the z factor or impose a speed assumption on absent pairs. -/
theorem w1_hat_visit_sum {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (Y : Fin N→Fin N→ℝ→Pos)
    (κ Λ : ℝ) (S : Finset (Fin N))
    (hV : Visits F L b Z Y κ Λ S)
    (z : ℝ) (hz : z∈Icc (F.E.ε N) (scRho N)) (hz0 : 0<z) (hspd : 0<scBf N) :
    ∑ i∈S,∑ j∈S.erase i,Ww F L b Z Y κ z (Icc L.I.b L.T') i j≤
      Λ*((N:ℝ)*scTau N) := by
  have hq : 0≤charge N := by unfold charge; positivity
  have hPt (i j : Fin N) : z*Ww F L b Z Y κ z (Icc L.I.b L.T') i j≤
      Uw F L b Z Y κ z (Icc L.I.b L.T') i j / min 1 (spd F L b Z i j) := by
    unfold Ww Uw
    exact w1_hat_visit_weight_generic _ (charge N) z (spd F L b Z i j) hq hz0
      (fun h=>by linarith [h.2.1])
  apply le_of_mul_le_mul_left _ hz0
  simp only [Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>hPt i j).trans
    ((hV.sum z hz).trans_eq (by ring))

/-- Equivalent fine-edge cardinal bound; each ordered edge has the
exact constant weight q/z². -/
theorem w1_hat_visit_card {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (Y : Fin N→Fin N→ℝ→Pos)
    (κ Λ : ℝ) (S : Finset (Fin N))
    (hV : Visits F L b Z Y κ Λ S)
    (z : ℝ) (hz : z∈Icc (F.E.ε N) (scRho N)) (hz0 : 0<z) (hspd : 0<scBf N)
    (hN : 0<N) :
    (((S.product S).filter fun e=>Fine F L b Z Y κ z (Icc L.I.b L.T') e.1 e.2).card:ℝ)≤
      Λ*((N:ℝ)*(N*scTau N*z^2)) := by
  let p := fun i j=>Fine F L b Z Y κ z (Icc L.I.b L.T') i j
  have hdiag i : ¬p i i := fun h=>h.1 rfl
  let w := charge N/z^2
  have hq : 0<charge N := inv_pos.mpr (by exact_mod_cast hN)
  have hw : 0<w := div_pos hq (pow_pos hz0 _)
  have hEq : ∑ i∈S,∑ j∈S.erase i,Ww F L b Z Y κ z (Icc L.I.b L.T') i j =
      (((S.product S).filter fun e=>p e.1 e.2).card:ℝ)*w := by
    simpa [Ww,p,w] using w1_hat_tube_weights_generic S (fun _=>True) p w hdiag
  have H := w1_hat_visit_sum F L b Z Y κ Λ S hV z hz hz0 hspd
  rw [hEq] at H
  apply le_of_mul_le_mul_right _ hw
  exact H.trans_eq (by unfold w charge; field_simp <;> ring)

end ChaosF.Proofs
