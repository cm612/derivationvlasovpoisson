module

public import ChaosF.Section7.Proofs.OutOBound
public import ChaosF.Section7.Proofs.OutOUnitSum

/-! # Receiver estimates on the suffix of a restart -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical MeasureTheory

theorem out_o_tw_nonneg (F : Pred) {N : ℕ} (L : Restart N) (back : Bool) (Z : Config N)
    (J : Set ℝ) (i k : Fin N) : 0 ≤ Tw F L back Z J i k := by
  unfold Tw Pred.Bw
  refine le_min zero_le_one (mul_nonneg (mul_nonneg ?_ ?_) (integral_nonneg fun u => ?_))
  · unfold charge; positivity
  · unfold scTau powScale; positivity
  · have : 0 ≤ scRf N := by unfold scRf powScale; positivity
    exact inv_nonneg.mpr (pow_nonneg (add_nonneg this (norm_nonneg _)) _)

def out_o_Control {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (κ : ℝ) (S : Finset (Fin N)) (R : out_o_Row N) (A : ℝ) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ p : Fin N → Fin N → Fin N → ℝ,
    (∀ i ∈ S, ∀ j ∈ S.erase i, ∀ k ∈ (S.erase i).erase j, ∀ J K : Finset (Fin N),
      Disjoint J K → J ∪ K = ((Finset.univ.erase i).erase j).erase k →
      p i j k ≤ R J Z (Z i) + R J Z (Z k) + (R K Z (Z i) + R K Z (Z k))) →
    ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j *
      ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc L.I.b L.T') i k * p i j k ≤
        A * (N * scTau N ^ 3 * L.sq)

theorem out_o_apply {N : ℕ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    {F : Pred} {L : Restart N} {b : Bool} {Z : Config N} {S : Finset (Fin N)}
    {κ A B Y M : ℝ} {R : out_o_Row N} (hn : 3 ≤ N)
    (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N) (ho : ∃ D, L.Ok F D)
    (hk : 0 ≤ κ) (hρ' : κ*scRho N ≤ scRf N) (hy : Y ∈ Ioc 0 A) (hm : M ≤ A)
    (hpoly : 768*(1+A)^3 ≤ B)
    (htube : arr_TubeData F L b Z κ Y S) (he : out_o_Event F L b R Z κ M S)
    (hnn : ∀ J x, 0 ≤ R J Z x) :
    out_o_Control F L b Z κ S R B := by
  intro z hz p hp
  obtain ⟨C,hC,X,hX,Bad,D,hfix,hsmall⟩ := he
  have hg (c : arr_ExtColour N) (i j k : Fin N) :
      0 ≤ out_o_part_cost F L b R Z (arr_ext_J c) i j k :=
    mul_nonneg (arr_ext_tw_nn ..) (add_nonneg (hnn ..) (hnn ..))
  let W := Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T')
  let f (c : arr_ExtColour N) (i j k : Fin N) :=
    out_o_part_sum F L b R Z S κ z c (D c) i j k
  let x (i j k : Fin N) := W i j * (Tw F L b Z (Icc L.I.b L.T') i k * p i j k)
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
    unfold f out_o_part_sum arr_ext_part
    split
    · exact mul_nonneg (arr_ext_W_nn ..) (hg c i j k)
    · exact le_rfl
  have hb (c) (hgood : ¬ Bad c) :
      (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, f c i j k) ≤ K*U := by
    unfold f
    exact out_o_bound F L b R Z S κ z Y C X hz htube h ho hk
      hρ' hy' hc hx c (D c) (hg c) (hfix c hgood)
  simp_rw [Finset.mul_sum]
  refine (arr_ext_recover (by omega) S Bad D hsmall x f (K*U) (by positivity) hf hb ?_).trans ?_
  · intro i hi j hj k hkk c hmatch h₁ h₂ h₃ d h₄ h₅ h₆
    obtain ⟨hji,hj'⟩ := Finset.mem_erase.mp hj
    obtain ⟨hkj,hk'⟩ := Finset.mem_erase.mp hkk
    have hki := (Finset.mem_erase.mp hk').1
    have hmatch' := (arr_ext_match_mem hki.symm hkj.symm hmatch).2.2.2
    unfold f
    rw [out_o_part_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hki.symm hkj.symm hmatch hi hj' h₁ h₂ h₃,
      out_o_part_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hki.symm hkj.symm hmatch' hi hj' h₄ h₅ h₆]
    obtain ⟨hd,hu⟩ := arr_ext_partition hmatch
    unfold x W out_o_part_cost
    rw [← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (arr_ext_W_nn ..)
    exact (mul_le_mul_of_nonneg_left (hp i hi j hj k hkk _ _ hd hu)
      (out_o_tw_nonneg ..)).trans (mul_le_mul_of_nonneg_right
        (out_o_unit_tw_le Z h ho i k) (add_nonneg (add_nonneg (hnn ..) (hnn ..))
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
