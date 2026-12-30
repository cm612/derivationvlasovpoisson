module

public import ChaosF.Section7.Proofs.OutOHatEvent
public import ChaosF.Section7.Proofs.OutOHatPairs
public import ChaosF.Section7.Proofs.OutOLinear
public import ChaosF.Section7.Proofs.OutOApply

/-! # Bounds on translated receiver prices after summing over colours -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

section
variable {N : ℕ} (F : Pred) (L : Restart N) (Y : out_o_Row N) (Z : Config N)
  (y : Fin N → Fin N → ℝ → Pos)

noncomputable def out_o_hat_part_sum (S : Finset (Fin N)) (κ z : ℝ)
    (c : arr_ExtColour N) (D : Finset (Fin N)) :=
  arr_ext_part (S \ (D ∪ (arr_ext_J c ∪ arr_ext_K c))) (arr_ext_K c \ D)
    (Ww F L false Z y κ z (Icc L.I.b L.T')) (out_o_part_cost F L false Y Z (arr_ext_J c))

theorem out_o_hat_part_eq (S : Finset (Fin N)) (κ z : ℝ)
    (c : arr_ExtColour N) (D : Finset (Fin N)) (i j k : Fin N)
    (hik : i ≠ k) (hjk : j ≠ k) (hm : arr_ext_match i j k c)
    (hi : i ∈ S) (hj : j ∈ S) (h₁ : i ∉ D) (h₂ : j ∉ D) (h₃ : k ∉ D) :
    out_o_hat_part_sum F L Y Z y S κ z c D i j k =
      Ww F L false Z y κ z (Icc L.I.b L.T') i j *
        out_o_part_cost F L false Y Z (arr_ext_J c) i j k := by
  obtain ⟨h₄,h₅,h₆,_⟩ := arr_ext_match_mem hik hjk hm
  exact ite_eq_left ⟨Finset.mem_sdiff.mpr ⟨hi,fun h => (Finset.mem_union.mp h).elim h₁ h₄⟩,
    Finset.mem_sdiff.mpr ⟨hj,fun h => (Finset.mem_union.mp h).elim h₂ h₅⟩,
    Finset.mem_sdiff.mpr ⟨h₆,h₃⟩⟩

theorem out_o_hat_bound {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (S : Finset (Fin N)) (κ z A C X : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (hd : OutOHatData F L Z y κ A S) (h : F.Setup (L.I.from' false) P Bs T pad Cf cf N)
    (ho : ∃ B, L.Ok F B) (hκ : 0 ≤ κ) (hρ : κ*scRho N ≤ scRf N)
    (hA : 0 < A) (hC : 0 < C) (hX : 0 < X)
    (c : arr_ExtColour N) (D : Finset (Fin N))
    (hg : ∀ i j k, 0 ≤ out_o_part_cost F L false Y Z (arr_ext_J c) i j k)
    (hc : out_o_hat_Fixed F L false (Y (arr_ext_J c) Z) κ C X (arr_ext_J c) (arr_ext_K c) Z y D) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
      out_o_hat_part_sum F L Y Z y S κ z c D i j k) ≤
        (1+C*X*(2*(A+1))) * (N*scTau N^3*L.sq) := by
  obtain ⟨g,ht,hg',hle⟩ := hc
  let V := S \ (D ∪ (arr_ext_J c ∪ arr_ext_K c))
  have hv : V ⊆ S := Finset.sdiff_subset
  have havoid (i) (hi : i ∈ V) : i ∉ D ∧ i ∉ arr_ext_J c ∪ arr_ext_K c :=
    ⟨fun hx => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ hx),
      fun hx => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ hx)⟩
  refine le_trans ?_ (out_o_hat_pairs F L Z y S κ z A C X hz hd h ho hκ hρ hA hC hX
    _ _ g ht hg' V hv havoid)
  exact arr_ext_reduce S V (arr_ext_K c \ D) hv _ _ (out_o_W_nonneg F L false Z y κ z)
    hg _ (fun i j => hle (fun d => Z (![i,j] d)))

end

theorem out_o_hat_apply {N : ℕ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    {F : Pred} {L : Restart N} {Z : Config N} {y : Fin N → Fin N → ℝ → Pos} {S : Finset (Fin N)}
    {κ A B Y M : ℝ} {R : out_o_Row N} (hn : 3 ≤ N)
    (h : F.Setup (L.I.from' false) P Bs T pad Cf cf N) (ho : ∃ D, L.Ok F D)
    (hk : 0 ≤ κ) (hρ' : κ*scRho N ≤ scRf N) (hy : Y ∈ Ioc 0 A) (hm : M ≤ A)
    (hpoly : 768*(1+A)^3 ≤ B)
    (htube : OutOHatData F L Z y κ Y S) (he : out_o_hat_Event F L false R Z y κ M S)
    (hnn : ∀ J x, 0 ≤ R J Z x) :
    out_o_YControl F L false Z y κ S R B := by
  intro z hz p hp
  obtain ⟨C,hC,X,hX,Bad,D,hfix,hsmall⟩ := he
  have hg (c : arr_ExtColour N) (i j k : Fin N) :
      0 ≤ out_o_part_cost F L false R Z (arr_ext_J c) i j k :=
    mul_nonneg (arr_ext_tw_nn ..) (add_nonneg (hnn ..) (hnn ..))
  let W := Ww F L false Z y κ z (Icc L.I.b L.T')
  let f (c : arr_ExtColour N) (i j k : Fin N) :=
    out_o_hat_part_sum F L R Z y S κ z c (D c) i j k
  let x (i j k : Fin N) := W i j * (Tw F L false Z (Icc L.I.b L.T') i k * p i j k)
  let U := (N:ℝ)*scTau N^3*L.sq
  have hU : 0 ≤ U :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
      (show 0 ≤ scTau N from Real.rpow_nonneg (Nat.cast_nonneg _) _) _)) (Real.sqrt_nonneg _)
  have hy' := hy.1
  have hA := hy.1.trans_le hy.2
  have hc := hC.1
  have hx := hX.1
  let K := 1+C*X*(2*(Y+1))
  have hK : 0 ≤ K := by unfold K; positivity
  have hf (c : arr_ExtColour N) (i j k : Fin N) : 0 ≤ f c i j k := by
    unfold f out_o_hat_part_sum arr_ext_part
    split
    · exact mul_nonneg (out_o_W_nonneg ..) (hg c i j k)
    · exact le_rfl
  have hb (c) (hgood : ¬ Bad c) :
      (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, f c i j k) ≤ K*U := by
    unfold f
    exact out_o_hat_bound F L R Z y S κ z Y C X hz htube h ho hk
      hρ' hy' hc hx c (D c) (hg c) (hfix c hgood)
  simp_rw [Finset.mul_sum]
  refine (arr_ext_recover (by omega) S Bad D hsmall x f (K*U) (by positivity) hf hb ?_).trans ?_
  · intro i hi j hj k hkk c hmatch h₁ h₂ h₃ d h₄ h₅ h₆
    obtain ⟨hji,hj'⟩ := Finset.mem_erase.mp hj
    obtain ⟨hkj,hk'⟩ := Finset.mem_erase.mp hkk
    have hki := (Finset.mem_erase.mp hk').1
    have hmatch' := (arr_ext_match_mem hki.symm hkj.symm hmatch).2.2.2
    unfold f
    rw [out_o_hat_part_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hki.symm hkj.symm hmatch hi hj' h₁ h₂ h₃,
      out_o_hat_part_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hki.symm hkj.symm hmatch' hi hj' h₄ h₅ h₆]
    obtain ⟨hd,hu⟩ := arr_ext_partition hmatch
    unfold x W out_o_part_cost
    rw [← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (out_o_W_nonneg ..)
    exact (mul_le_mul_of_nonneg_left (hp i hi j hj k hkk _ _ hd hu)
      (out_o_tw_nonneg ..)).trans (mul_le_mul_of_nonneg_right
        (out_o_unit_tw_le (b:=false) Z h ho i k) (add_nonneg (add_nonneg (hnn ..) (hnn ..))
          (add_nonneg (hnn ..) (hnn ..))))
  · have hcoeff : K ≤ 3*(1+A)^3 := by
      have hC' : C ≤ 1+A := by linarith [hC.2,hm]
      have hX' : X ≤ 1+A := by linarith [hX.2,hm]
      have hY' : Y+1 ≤ 1+A := by linarith [hy.2]
      calc
        K ≤ (1+A)^3+(1+A)*(1+A)*(2*(1+A)) := by
          unfold K
          exact add_le_add (one_le_pow₀ (by linarith)) (by gcongr)
        _ = _ := by ring
    change 256*(K*U) ≤ B*U
    calc
      _ ≤ 256*(3*(1+A)^3*U) := by gcongr
      _ = 768*(1+A)^3*U := by ring
      _ ≤ B*U := mul_le_mul_of_nonneg_right hpoly hU

end ChaosF.Proofs
