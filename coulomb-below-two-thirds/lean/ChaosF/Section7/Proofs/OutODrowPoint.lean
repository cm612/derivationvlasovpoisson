module

public import ChaosF.Section7.Proofs.OutOGPair
public import ChaosF.Section4.Proofs.MissPath

/-! # Removing the repeated labels from the two exterior derivative rows -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S6 S7

noncomputable def out_o_Grep {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (i j k : Fin N) :=
  out_o_G F L b (Z i) (Z j) + 2*(out_o_G F L b (Z i) (Z k) + out_o_G F L b (Z j) (Z k))

private theorem out_o_drow_G {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    {pad Cf cf : ℝ} (hE : F.E.Good pad Cf cf) (ht : L.I.InTime F.E.T)
    (hn : 0 < N) (hr : scRf N ≤ rr L) (x z : Phase) :
    scRf N*charge N*out_o_drow_pair F.E.φ (L.I.from' b) L.I.a L.I.b (rr L) x z ≤
      out_o_G F L b x z := by
  let s := L.I.from' b
  let r := rr L
  let R := scRf N
  let d (u : ℝ) := ‖(F.E.φ u s x - F.E.φ u s z).1‖
  have hp := miss_padded hE ht
  have hs := hp (miss_from_mem ht b)
  have hφ (v : Phase) : ContinuousOn (fun u => F.E.φ u s v) (Icc L.I.a L.I.b) := fun u hu =>
    (hE.flow.deriv s hs u (hp hu) v).continuousAt.continuousWithinAt
  have hc : ContinuousOn d (Icc L.I.a L.I.b) := ((hφ x).sub (hφ z)).fst.norm
  have hR : 0 < R := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hr₀ : 0 < r := hR.trans_le hr
  have hq : 0 ≤ charge N := inv_nonneg.mpr (Nat.cast_nonneg N)
  have hpos (u : ℝ) : 0 < r+d u := add_pos_of_pos_of_nonneg hr₀ (norm_nonneg _)
  have h₃ : ContinuousOn (fun u => ((r+d u)^3)⁻¹) (Icc L.I.a L.I.b) :=
    ((continuousOn_const.add hc).pow 3).inv₀ (fun u _ => (pow_pos (hpos u) _).ne')
  have h₂ : ContinuousOn (fun u => ((r+d u)^2)⁻¹) (Icc L.I.a L.I.b) :=
    ((continuousOn_const.add hc).pow 2).inv₀ (fun u _ => (pow_pos (hpos u) _).ne')
  change R*charge N*(∫ u in L.I.a..L.I.b, ((r+d u)^3)⁻¹) ≤
    charge N*(∫ u in L.I.a..L.I.b, ((r+d u)^2)⁻¹)
  rw [mul_comm R (charge N), mul_assoc, ← intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hq
  apply intervalIntegral.integral_mono_on ht.order
    ((continuousOn_const.mul h₃).intervalIntegrable_of_Icc ht.order)
    (h₂.intervalIntegrable_of_Icc ht.order)
  intro u _
  have hm : R ≤ r+d u := hr.trans (le_add_of_nonneg_right (norm_nonneg _))
  calc
    _ ≤ (r+d u)*((r+d u)^3)⁻¹ := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by field_simp [(hpos u).ne']

private theorem out_o_drow_split {N : ℕ} (f : Fin N → ℝ) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (J K : Finset (Fin N)) (hd : Disjoint J K) (hu : J ∪ K = ((Finset.univ.erase i).erase j).erase k) :
    ∑ l ∈ Finset.univ.erase i, f l = (∑ l ∈ J, f l) + (∑ l ∈ K, f l) + f j + f k := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have hk : k ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm,Finset.mem_erase.mpr ⟨hik.symm,Finset.mem_univ _⟩⟩
  have hsum := Finset.sum_union (f := f) hd
  rw [hu] at hsum
  rw [← hsum, add_right_comm, Finset.sum_erase_add (s := (Finset.univ.erase i).erase j) f hk,
    Finset.sum_erase_add (s := Finset.univ.erase i) f hj]

theorem out_o_drow_point {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    {pad Cf cf : ℝ} (hE : F.E.Good pad Cf cf) (ht : L.I.InTime F.E.T)
    (hr : scRf N ≤ rr L) (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (J K : Finset (Fin N)) (hd : Disjoint J K) (hu : J ∪ K = ((Finset.univ.erase i).erase j).erase k) :
    scLam N * (Drow F L b Z i + Drow F L b Z k - out_o_Grep F L b Z i j k) ≤
      out_o_drow F L b J Z (Z i) + out_o_drow F L b J Z (Z k) +
        (out_o_drow F L b K Z (Z i) + out_o_drow F L b K Z (Z k)) := by
  let P := out_o_drow_pair F.E.φ (L.I.from' b) L.I.a L.I.b (rr L)
  have hsym (x z : Phase) : P x z = P z x := by
    unfold P out_o_drow_pair
    simp only [Prod.fst_sub,norm_sub_rev (F.E.φ _ _ x).1 (F.E.φ _ _ z).1]
  have hswap : J ∪ K = ((Finset.univ.erase k).erase i).erase j := by
    rw [hu, Finset.erase_right_comm (s := Finset.univ.erase i) (a := j) (b := k),
      Finset.erase_right_comm (s := Finset.univ) (a := i) (b := k)]
  have h₁ := out_o_drow_split (fun l => P (Z i) (Z l)) hij hik hjk J K hd hu
  have h₂ := out_o_drow_split (fun l => P (Z k) (Z l)) hik.symm hjk.symm hij J K hd hswap
  let Q := scRf N * charge N
  have hg := out_o_drow_G F L b hE ht (Nat.zero_lt_of_lt i.isLt) hr
  have hG₁ := hg (Z i) (Z j)
  have hG₂ := hg (Z i) (Z k)
  have hG₃ := hg (Z j) (Z k)
  change scLam N * (Q * (∑ l ∈ Finset.univ.erase i, P (Z i) (Z l)) +
    Q * (∑ l ∈ Finset.univ.erase k, P (Z k) (Z l)) - out_o_Grep F L b Z i j k) ≤
    scLam N * (Q * (∑ l ∈ J, P (Z i) (Z l))) +
      scLam N * (Q * (∑ l ∈ J, P (Z k) (Z l))) +
      (scLam N * (Q * (∑ l ∈ K, P (Z i) (Z l))) + scLam N * (Q * (∑ l ∈ K, P (Z k) (Z l))))
  rw [h₁,h₂,hsym (Z k) (Z i),hsym (Z k) (Z j)]
  simp only [← mul_add]
  have hlam : 0 ≤ scLam N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply mul_le_mul_of_nonneg_left _ hlam
  change Q*P (Z i) (Z j) ≤ _ at hG₁
  change Q*P (Z i) (Z k) ≤ _ at hG₂
  change Q*P (Z j) (Z k) ≤ _ at hG₃
  have hkn : 0 ≤ out_o_G F L b (Z j) (Z k) :=
    (out_o_G_bounds F L b hE ht ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr
      (Nat.zero_lt_of_lt i.isLt)) _ : 0 < scRf N).trans_le hr)).2 _ _ |>.1
  unfold out_o_Grep
  linarith only [hG₁,hG₂,hG₃,hkn]

end ChaosF.Proofs
