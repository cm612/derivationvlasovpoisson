module
public import ChaosF.Section7.RestartDefs

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical

/-- The visit theorem controls U/min(1,speed). Converting to W does
not lose the z factor or impose a speed assumption on absent pairs. -/
theorem w1_near_visit_sum {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (κ Λ : ℝ) (S : Finset (Fin N))
    (hV : Visits F L b Z (ypos F L b Z) κ Λ S)
    (z : ℝ) (hz : z∈Icc (F.E.ε N) (scRho N)) (hz0 : 0<z) (hspd : 0<scBf N) :
    ∑ i∈S,∑ j∈S.erase i,Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j≤
      Λ*((N:ℝ)*scTau N) := by
  have hq : 0≤charge N := by unfold charge; positivity
  have hPt (i j : Fin N) : z*Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j≤
      Uw F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j / min 1 (spd F L b Z i j) := by
    unfold Ww Uw
    split_ifs with h
    · have hpos : 0<spd F L b Z i j := (by linarith [h.2.1] : 0<spd F L b Z i j)
      have hmin : 0<min 1 (spd F L b Z i j) := lt_min (by norm_num) hpos
      have he : z*(charge N/z^2)=charge N/z := by field_simp
      rw [he]
      exact (le_div_iff₀ hmin).mpr (mul_le_of_le_one_right (by positivity) (min_le_left _ _))
    · simp
  apply le_of_mul_le_mul_left _ hz0
  simp only [Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>hPt i j).trans
    ((hV.sum z hz).trans_eq (by ring))

/-- Equivalent fine-edge cardinal bound; each ordered edge has the
exact constant weight q/z². -/
theorem w1_near_visit_card {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (κ Λ : ℝ) (S : Finset (Fin N))
    (hV : Visits F L b Z (ypos F L b Z) κ Λ S)
    (z : ℝ) (hz : z∈Icc (F.E.ε N) (scRho N)) (hz0 : 0<z) (hspd : 0<scBf N)
    (hN : 0<N) :
    (((S.product S).filter fun e=>Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') e.1 e.2).card:ℝ)≤
      Λ*((N:ℝ)*(N*scTau N*z^2)) := by
  let p := fun i j=>Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j
  have hdiag i : ¬p i i := fun h=>h.1 rfl
  let w := charge N/z^2
  have hq : 0<charge N := inv_pos.mpr (by exact_mod_cast hN)
  have hw : 0<w := div_pos hq (pow_pos hz0 _)
  have he (i : Fin N) (hi : i∈S) : ∑ j∈S.erase i,(if p i j then w else 0) =
      ∑ j∈S,(if p i j then w else 0) := by
    have H := Finset.sum_erase_add S (fun j=>if p i j then w else 0) hi
    simpa only [ite_eq_right (hdiag i),add_zero] using H
  have hEq : ∑ i∈S,∑ j∈S.erase i,Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j =
      (((S.product S).filter fun e=>p e.1 e.2).card:ℝ)*w := by
    change ∑ i∈S,∑ j∈S.erase i,(if p i j then w else 0)=_
    calc
      _ = ∑ i∈S,∑ j∈S,(if p i j then w else 0) := Finset.sum_congr rfl he
      _ = ∑ e∈S.product S,(if p e.1 e.2 then w else 0) :=
        (Finset.sum_product S S (fun e : Fin N×Fin N=>if p e.1 e.2 then w else 0)).symm
      _ = _ := by rw [←Finset.sum_filter]; simp
  have H := w1_near_visit_sum F L b Z κ Λ S hV z hz hz0 hspd
  rw [hEq] at H
  apply le_of_mul_le_mul_right _ hw
  exact H.trans_eq (by unfold w charge; field_simp <;> ring)

end ChaosF.Proofs
