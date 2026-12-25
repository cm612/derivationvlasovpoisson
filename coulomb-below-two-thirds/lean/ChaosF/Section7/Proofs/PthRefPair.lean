module

public import ChaosF.Section7.Proofs.PthRefForce
public import ChaosF.Section7.Proofs.PthRefNear
public import ChaosF.Section7.Proofs.PthRefAnnulus
public import ChaosF.Section7.Proofs.PthRefFar
public import ChaosF.Section7.Proofs.ErrLeDvv

/-! # Comparison at a single retained source -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {pad Cf cf : ℝ} {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
  {U : Fin N → ℝ → Pos}

theorem pth_ref_pair
    (hE : F.E.Good pad Cf cf) (hN : 2 ≤ N) (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h)
    (hχ : RadialCutoff χ) (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (hd : 0 < L.I.d) (hed : F.E.ε N ≤ L.I.d / 4) (hdD : L.I.d ≤ dPlus L.I.h N)
    (hc : (N : ℝ)^(-c₀) ≤ 1/8) (b : Bool) (i : Fin N) (hi : i ∈ S₀)
    (hdw : ∀ j ∈ S₀, (∫ v in Icc L.I.a L.I.b, charge N /
      (ratioRho L.I F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j) v)^2) ≤
      16*L.I.pb F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j))
    (j : Fin N) (hj : j ∈ S₀.erase i) :
    let X := Z (L.I.from' b)
    L.I.fdiff F.E Z (F.E.K N) b i j + pth_ref_ann F L Z χ b i j ≤
      192 * bn F L b X S₀ i j +
      32 * L.I.h^2 * (L.I.Bker F.E b L.I.d (X i) (X j) * (dvv F L Z i + dvv F L Z j)) := by
  intro X
  obtain ⟨hji,hj⟩ := Finset.mem_erase.mp hj
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hdev := step_dvv_ge F L Z pad Cf cf hE h.sol ht.start ht.order ht.stop
  have hpos (l) : 0 ≤ dvv F L Z l :=
    (norm_nonneg _).trans (hdev l b L.I.a ⟨le_rfl,ht.order⟩)
  by_cases hn : L.I.near F.E b (X i) (X j)
  · have hx : Ne F L b X S₀ i j := ⟨hi,hj,hji.symm,hn⟩
    rw [bn,ite_eq_left hx]
    have hnear := pth_ref_near F L Z pad Cf cf hE hN ht h.sol b i j (fun u hu =>
      (h.list.relative b i hi j hj hji.symm u hu).trans
        (mul_le_mul_of_nonneg_right (hc.trans (by norm_num)) (le_max_of_le_left hε.le))) (hdw j hj)
    have ha := pth_ref_annulus F L Z pad Cf cf hE hN ht χ hχ b i j (dPlus L.I.h N) (hdw j hj)
    have hk := pointwise_Bker_nonneg (E := F.E) L.I ht hh hd b (X i) (X j)
    refine (add_le_add hnear ha).trans (le_add_of_le_of_nonneg ?_ ?_)
    · unfold X; exact le_of_eq (by ring)
    · exact mul_nonneg (by positivity) (mul_nonneg hk (add_nonneg (hpos i) (hpos j)))
  · have hx : ¬Ne F L b X S₀ i j := fun h => hn h.2.2.2
    have hεD : F.E.ε N ≤ dPlus L.I.h N := hed.trans ((by linarith : L.I.d/4 ≤ L.I.d).trans hdD)
    have hz : pth_ref_ann F L Z χ b i j = 0 :=
      pth_ref_far F L Z χ hχ b i j (hd.trans_le hdD) ht.order
        (pth_ref_far_sep F L Z b i j hεD hn)
    rw [hz, add_zero, bn, ite_eq_right hx, mul_zero, zero_add]
    have hδ : (N : ℝ)^(-c₀) * L.I.d ≤ L.I.d / 8 :=
      (mul_le_mul_of_nonneg_right hc hd.le).trans_eq (by ring)
    refine (pointwise_far_cost hE L.I ht hh hd hε hed χ hχ Z h.sol S₀ _ _ _ h.list.contact
      hδ hdD b i j hi hj hn (dvv F L Z) (fun l _ => hdev l b)
      (F.E.K N) (Or.inl rfl) 1 zero_le_one (fun _ _ _ _ => by rw [one_mul])).trans_eq ?_
    unfold X
    ring

end ChaosF.Proofs
