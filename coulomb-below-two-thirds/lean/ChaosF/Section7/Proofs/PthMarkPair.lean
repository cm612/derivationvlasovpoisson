module

public import ChaosF.Section7.Proofs.PthMarkCap
public import ChaosF.Section7.Proofs.PthMarkPrice
public import ChaosF.Section7.Proofs.PthMarkSecant
public import ChaosF.Section7.Proofs.PthMarkAnnulus
public import ChaosF.Section7.Proofs.PthRefNear

/-! # Retained sources outside the slow-marker exceptional set -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {pad Cf cf : ℝ} {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
  {U : Fin N → ℝ → Pos}

noncomputable def pth_mark_ann (b : Bool) (i j : Fin N) :=
  ∫ u in L.I.a..L.I.b, charge N * ‖radialForce χ (F.E.K N) (scD N / 4)
    ((L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u j).1)‖

theorem pth_mark_pair
    (hE : F.E.Good pad Cf cf) (hN : 2 ≤ N) (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h)
    (hχ : RadialCutoff χ) (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (hd : 0 < L.I.d) (hed : F.E.ε N ≤ L.I.d / 4) (hdD : L.I.d ≤ dPlus L.I.h N)
    (hc : (N : ℝ)^(-c₀) ≤ 1/8) (b : Bool) (i : Fin N) (hi : i ∈ S₀)
    (hdw : ∀ j ∈ S₀, (∫ v in Icc L.I.a L.I.b, charge N /
      (ratioRho L.I F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j) v)^2) ≤
      16*L.I.pb F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j))
    (hdSc : L.I.d ≤ scD N) (hs : ¬ SlowAt F L b (Z (L.I.from' b)) S₀ i)
    (j : Fin N) (hj' : j ∈ S₀.erase i) :
    let X := Z (L.I.from' b)
    L.I.fdiff F.E Z (F.E.K N) b i j + pth_mark_ann F L Z χ b i j ≤
      192 * bn F L b X S₀ i j + 192 * (L.I.h * scD N + charge N / (L.I.d * scum N)) *
        min 1 (L.I.Bker F.E b L.I.d (X i) (X j)) := by
  intro X
  obtain ⟨hji,hj⟩ := Finset.mem_erase.mp hj'
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hum : 0 < scum N := mul_pos (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hn _)
  have hD := hd.trans_le hdSc
  have hq : 0 ≤ charge N / (L.I.d * scum N) := by unfold charge; positivity
  have hk := pointwise_Bker_nonneg (E := F.E) L.I ht hh hd b (X i) (X j)
  have hp : L.I.fdiff F.E Z (F.E.K N) b i j + pth_mark_ann F L Z χ b i j ≤
      192 * L.I.pb F.E b (X i) (X j) := by
    have hnear := pth_ref_near F L Z pad Cf cf hE hN ht h.sol b i j (fun u hu =>
      (h.list.relative b i hi j hj hji.symm u hu).trans
        (mul_le_mul_of_nonneg_right (hc.trans (by norm_num)) (le_max_of_le_left hε.le))) (hdw j hj)
    have ha := pth_ref_annulus F L Z pad Cf cf hE hN ht χ hχ b i j (scD N) (hdw j hj)
    refine (add_le_add hnear ha).trans_eq ?_
    unfold X
    ring
  by_cases hnear : L.I.near F.E b (X i) (X j)
  · have hx : Ne F L b X S₀ i j := ⟨hi,hj,hji.symm,hnear⟩
    rw [bn,ite_eq_left hx]
    exact le_add_of_le_of_nonneg hp (mul_nonneg (by positivity) (le_min zero_le_one hk))
  have hx : ¬Ne F L b X S₀ i j := fun h => hnear h.2.2.2
  rw [bn,ite_eq_right hx, mul_zero, zero_add]
  have hεd : F.E.ε N ≤ L.I.d := hed.trans (by linarith)
  by_cases hlow : L.I.Bker F.E b L.I.d (X i) (X j) ≤ 1
  · rw [min_eq_right hlow]
    have hf := pth_mark_secant F L Z χ hE hN ht hh h hd hed hdD hc b i j hi hj hnear
    have ha := pth_mark_annulus F L Z pad Cf cf hE hN ht χ hχ b i j hh hd
      (fun u hu => hdD.trans (pth_ref_far_sep F L Z b i j (hεd.trans hdD) hnear u hu))
    refine (add_le_add hf ha).trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hk
    linarith only [mul_le_mul_of_nonneg_right hdSc hh.le, mul_nonneg hD.le hh.le,hq]
  · rw [min_eq_left (le_of_not_ge hlow),mul_one]
    have hr : L.I.pr F.E b (X i) (X j) ≤ 2 * scD N := le_of_not_gt fun h =>
      hlow (pth_mark_cap F L pad Cf cf hE hN ht hh (hεd.trans hdSc) b (X i) (X j) h)
    refine hp.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact le_add_of_nonneg_of_le (mul_nonneg hh.le hD.le)
      (pth_mark_price F L X b S₀ i j hj' hd hdSc hh hN hs hr hnear hdD)

end ChaosF.Proofs
