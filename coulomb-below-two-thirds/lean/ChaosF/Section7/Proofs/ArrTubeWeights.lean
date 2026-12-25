module

public import ChaosF.Section7.RestartDefs

/-! # Weighted tube counts -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 Classical

theorem arr_tube_weights {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (S : Finset (Fin N)) (κ z : ℝ) (B : Fin N → Prop) :
    ∑ i ∈ S.filter B, ∑ j ∈ S.erase i, Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j =
      ((((S.filter B) ×ˢ S).filter fun e =>
        Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') e.1 e.2).card:ℝ)*(charge N/z^2) := by
  let P (i j : Fin N) := Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j
  let w := charge N/z^2
  have hdiag (i : Fin N) : ¬ P i i := fun h => h.1 rfl
  have he (i : Fin N) (hi : i ∈ S) : ∑ j ∈ S.erase i, (if P i j then w else 0) =
      ∑ j ∈ S, (if P i j then w else 0) := by
    have hh := Finset.sum_erase_add S (fun j => if P i j then w else 0) hi
    simpa only [ite_eq_right (hdiag i),add_zero] using hh
  let R := S.filter B
  let p (e : Fin N × Fin N) := P e.1 e.2
  change (∑ i ∈ R, ∑ j ∈ S.erase i, if P i j then w else 0) =
    (((R ×ˢ S).filter p).card : ℝ)*w
  calc
    _ = ∑ i ∈ R, ∑ j ∈ S, (if P i j then w else 0) :=
      Finset.sum_congr rfl (fun i hi => he i (Finset.mem_filter.mp hi).1)
    _ = ∑ e ∈ R ×ˢ S, (if p e then w else 0) :=
      (Finset.sum_product (s := R) (t := S) (fun e => if p e then w else 0)).symm
    _ = _ := by
      rw [← Finset.sum_filter p (fun _ => w)]
      simp only [Finset.sum_const,nsmul_eq_mul]

theorem arr_tube_weight_bound {N : ℕ} (hn : 2≤N) {A K z V : ℝ} (hz : 0<z)
    (_hA : 0≤A) (_hK : 0≤K) (_hV : 0≤V)
    (hb : A ≤ K*(1+(N:ℝ)^2*scTau N*z^2*V)) :
    A*(charge N/z^2) ≤ K*(charge N/z^2+N*scTau N*V) := by
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine (mul_le_mul_of_nonneg_right hb (by unfold charge; positivity)).trans_eq ?_
  unfold charge
  field_simp [hN.ne',hz.ne'] <;> ring

end ChaosF.Proofs
