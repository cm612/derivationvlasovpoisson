module

public import ChaosF.Section7.Proofs.PthRefPair

/-! # Costs on the source list and on its complement -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {pad Cf cf : ℝ} {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
  {U : Fin N → ℝ → Pos}

theorem pth_ref_row
    (hE : F.E.Good pad Cf cf) (hN : 2 ≤ N) (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h)
    (hχ : RadialCutoff χ) (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (hd : 0 < L.I.d) (hed : F.E.ε N ≤ L.I.d / 4) (hdD : L.I.d ≤ dPlus L.I.h N)
    (hc : (N : ℝ)^(-c₀) ≤ 1/8) (b : Bool) (i : Fin N) (hi : i ∈ S)
    (hdw : ∀ j ∈ S₀, (∫ v in Icc L.I.a L.I.b, charge N /
      (ratioRho L.I F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j) v)^2) ≤
      16*L.I.pb F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j)) :
    let X := Z (L.I.from' b)
    (∑ j ∈ Finset.univ.erase i, L.I.fdiff F.E Z (F.E.K N) b i j) +
      (∑ j ∈ Finset.univ.erase i, pth_ref_ann F L Z χ b i j) ≤
      192 * (∑ j ∈ S₀.erase i, bn F L b X S₀ i j) +
      32 * matT F L b X L.I.d S₀ (dvv F L Z) i +
      ∑ a : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) a S₀ i := by
  intro X
  have hi₀ := (h.tests b).sub hi
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hPart : Finset.univ.erase i = S₀.erase i ∪ S₀ᶜ.erase i := by
    ext j
    by_cases hj : j ∈ S₀ <;> simp [hj]
  have hDis : Disjoint (S₀.erase i) (S₀ᶜ.erase i) :=
    Finset.disjoint_left.mpr fun _ hj hj' =>
      (Finset.mem_compl.mp (Finset.mem_of_mem_erase hj')) (Finset.mem_of_mem_erase hj)
  rw [← Finset.sum_add_distrib,hPart,Finset.sum_union hDis]
  apply add_le_add
  · refine (Finset.sum_le_sum (pth_ref_pair F L Z χ hE hN ht hh hχ h hd hed hdD hc b i hi₀ hdw)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hv : 0 ≤ dvv F L Z i := (norm_nonneg _).trans
      (step_dvv_ge F L Z pad Cf cf hE h.sol ht.start ht.order ht.stop i b L.I.a ⟨le_rfl,ht.order⟩)
    unfold matT X
    rw [mul_assoc 32]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hv) (sq_nonneg _)) (by norm_num))
  · have hm := pointwise_miss_cost hE L.I ht hd hε hed χ hχ Z h.sol S₀ _ _ _ h.list.contact
      b i hi₀ (F.E.K N) (Or.inl rfl) 1 zero_le_one (fun _ _ _ _ => by rw [one_mul])
    rw [one_mul] at hm
    refine le_trans ?_ (hm.trans (Finset.single_le_sum (f := fun a => L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) a S₀ i) ?_ (Finset.mem_univ b)))
    · refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_compl.mp (Finset.mem_of_mem_erase hj)
      have hz : pth_ref_ann F L Z χ b i j = 0 :=
        pth_ref_far F L Z χ hχ b i j (hd.trans_le hdD) ht.order (h.annulus b i hi j hj')
      rw [hz,add_zero]
    · intro a _
      exact Finset.sum_nonneg fun j _ =>
        intervalIntegral.integral_nonneg ht.order (fun _ _ => mul_nonneg
          (by unfold charge; positivity) (norm_nonneg _))

end ChaosF.Proofs
