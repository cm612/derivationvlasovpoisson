module

public import ChaosF.Section7.Proofs.PthMarkPair
public import ChaosF.Section7.Proofs.PthMarkMiss
public import ChaosF.Section7.Proofs.PthMarkCount

/-! # The outer marker estimate without the direct edge -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {pad Cf cf : ℝ} {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
  {U : Fin N → ℝ → Pos}

theorem pth_excess_row
    (hE : F.E.Good pad Cf cf) (hN : 2 ≤ N) (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h)
    (hχ : RadialCutoff χ) (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (hd : 0 < L.I.d) (hed : F.E.ε N ≤ L.I.d / 4) (hdD : L.I.d ≤ dPlus L.I.h N)
    (hc : (N : ℝ)^(-c₀) ≤ 1/8) (b : Bool) (i : Fin N) (hi : i ∈ S)
    (hdw : ∀ j ∈ S₀, (∫ v in Icc L.I.a L.I.b, charge N /
      (ratioRho L.I F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j) v)^2) ≤
      16*L.I.pb F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j))
    (hdSc : L.I.d ≤ scD N) (hs : ¬ SlowAt F L b (Z (L.I.from' b)) S₀ i)
    (hΛ : 0 ≤ Λ₀) (hD : scD N ≤ L.I.h)
    (hsep : ∀ k, k ∉ S₀ → ∀ u ∈ Icc L.I.a L.I.b,
      L.I.h ≤ ‖(Z u i).1 - (Z u k).1‖ ∧ ∀ back,
      L.I.h ≤ ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u k).1‖) :
    ∀ k ∈ S₀,
    let X := Z (L.I.from' b)
    (∑ j ∈ (Finset.univ.erase i).erase k, L.I.fdiff F.E Z (F.E.K N) b i j) +
      (∑ j ∈ (Finset.univ.erase i).erase k, pth_mark_ann F L Z χ b i j) ≤
      192 * (∑ j ∈ (S₀.erase i).erase k, bn F L b X S₀ i j) +
      192 * (L.I.h * scD N + charge N / (L.I.d * scum N)) * Λ₀ +
      4 * Λ₀^2 * (L.I.h * (pPlus L.I.h N * charge N / L.I.h^2)) := by
  intro k hk X
  have hi₀ := (h.tests b).sub hi
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hum : 0 < scum N := mul_pos (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hn _)
  have hD₀ := hd.trans_le hdSc
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hPart : (Finset.univ.erase i).erase k = (S₀.erase i).erase k ∪ S₀ᶜ.erase i := by
    ext j
    by_cases he : j = k
    · subst j; simp [hk]
    · by_cases hj : j ∈ S₀ <;> simp [hj, he]
  have hDis : Disjoint ((S₀.erase i).erase k) (S₀ᶜ.erase i) :=
    Finset.disjoint_left.mpr fun _ hj hj' =>
      (Finset.mem_compl.mp (Finset.mem_of_mem_erase hj')) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
  rw [← Finset.sum_add_distrib,hPart,Finset.sum_union hDis]
  apply add_le_add
  · refine (Finset.sum_le_sum (s := (S₀.erase i).erase k) (fun j hj => pth_mark_pair F L Z χ hE hN ht hh hχ h hd hed hdD hc b i hi₀ hdw
      hdSc hs j (Finset.mem_of_mem_erase hj))).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_trans ?_ (h.list.capped b i)) (by positivity))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ =>
      le_min zero_le_one (pointwise_Bker_nonneg L.I ht hh hd b (X i) (X j))
  · refine (Finset.sum_le_sum (s := S₀ᶜ.erase i) (g := fun _ => L.I.h * (4 * charge N / L.I.h^2))
      fun j hj => pth_mark_miss F L Z χ hE hN ht hh hχ h.sol hD b i j
        (hsep j (Finset.mem_compl.mp (Finset.mem_of_mem_erase hj)))).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (pth_mark_count F L Z χ h ht hh hΛ i)
      (by positivity : 0 ≤ L.I.h * (4 * charge N / L.I.h^2))).trans_eq ?_
    ring

end ChaosF.Proofs
