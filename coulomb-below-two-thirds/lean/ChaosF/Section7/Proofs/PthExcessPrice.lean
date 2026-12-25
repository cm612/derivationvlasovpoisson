module

public import ChaosF.Section7.Proofs.PthStepMarker
public import ChaosF.Section6.Proofs.PairCap
public import ChaosF.Section3.Proofs.SparseCells

/-! # Prices of the marker edges on an inner step -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_excess_price {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N) (back : Bool)
    (h : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hP : P.Ok) (hok : L.Ok F Λ)
    {i j k : Fin N} (hm : 0 < S7.mk F L Z back i j) (hk : k ∈ (Finset.univ.erase i).erase j) :
    let X := Z (L.I.from' back)
    scRf N ≤ L.I.pr F.E back (X i) (X k) ∧ scRf N ≤ L.I.pr F.E back (X j) (X k) := by
  intro X
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hswap : 0 < S7.mk F L Z back j i := by
    unfold S7.mk at hm ⊢
    rwa [cap_mark_symm _ _ _ j i]
  have hk' : k ∈ (Finset.univ.erase j).erase i := by rwa [cap_erase_comm j i]
  have hprice (r : Fin N) (hr : ∀ u ∈ Icc L.I.a L.I.b,
      3 * scRf N < ‖(F.rel (L.I.from' back) X r k u).1‖) :
      scRf N ≤ L.I.pr F.E back (X r) (X k) := by
    unfold Step.pr
    refine le_csInf ((nonempty_Icc.mpr hok.order).image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ((show scRf N ≤ 3 * scRf N by linarith).trans (hr u hu).le).trans
      (le_max_right _ _)
  exact ⟨hprice i (pth_step_marker F L Z P Bs T pad Cf cf Λ hN back h hP hok hm hk),
    hprice j (pth_step_marker F L Z P Bs T pad Cf cf Λ hN back h hP hok hswap hk')⟩

theorem pth_excess_inner_edge {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (X : Config N)
    (S₀ : Finset (Fin N)) (i k : Fin N) (hN : 2 ≤ N) (hi : L.InnerL)
    (hpr : scRf N ≤ L.I.pr F.E b (X i) (X k))
    (hvi : ‖(X i).2‖ ≤ logScale N ^ 2) (hvk : ‖(X k).2‖ ≤ logScale N ^ 2) :
    let v := max (scRf N / L.h') ‖(X i).2 - (X k).2‖
    bn F L b X S₀ i k ≤ 2 * logScale N ^ 2 * (charge N / (scRf N * v ^ 2)) := by
  intro v
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn := zero_lt_one.trans_le hN₁
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hh : 0 < L.I.h := by rw [hi.1]; exact Real.rpow_pos_of_pos hn _
  have hh' : 0 < L.h' := by rw [hi.2.2.2, ← hi.1]; exact hh
  have hv : 0 < v := (div_pos hR hh').trans_le (le_max_left _ _)
  have hp : v ≤ L.I.pu F.E b (X i) (X k) := by
    unfold Step.pu
    apply max_le
    · rw [hi.2.2.2, ← hi.1]
      exact (div_le_div_of_nonneg_right hpr hh.le).trans (le_max_right _ _)
    · exact le_max_left _ _
  have hvmax : v ≤ 2 * logScale N ^ 2 := by
    apply max_le
    · have hsmall : scRf N ≤ L.h' := by
        rw [hi.2.2.2]
        apply Real.rpow_le_rpow_of_exponent_le hN₁
        norm_num [scRf, scH, powScale, eta]
      exact ((div_le_one hh').mpr hsmall).trans (by linarith [one_le_pow₀ (st_logScale_one hN) (n := 2)])
    · exact (norm_sub_le _ _).trans ((add_le_add hvi hvk).trans_eq (by ring))
  have hq : 0 ≤ charge N := by unfold charge; positivity
  unfold bn
  split
  · unfold Step.pb
    calc
      _ ≤ charge N / (scRf N * v) :=
        div_le_div_of_nonneg_left hq (mul_pos hR hv) (mul_le_mul hpr hp hv.le (hR.le.trans hpr))
      _ = v * (charge N / (scRf N * v ^ 2)) := by field_simp [hR.ne', hv.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hvmax (div_nonneg hq (mul_nonneg hR.le (sq_nonneg _)))
  · exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (div_nonneg hq (mul_nonneg hR.le (sq_nonneg _)))

end ChaosF.Proofs
