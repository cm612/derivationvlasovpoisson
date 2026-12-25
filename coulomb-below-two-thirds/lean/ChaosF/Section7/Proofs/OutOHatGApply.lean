module

public import ChaosF.Section7.Proofs.OutOHatGEvent
public import ChaosF.Section7.Proofs.OutOHatPairs
public import ChaosF.Section7.Proofs.OutOLinear

/-! # Recovering a shifted three-label estimate from conditional tests -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical MeasureTheory

theorem out_o_hat_gapply {N : ℕ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    {F : Pred} {L : Restart N} {Z : Config N} {y : Fin N → Fin N → ℝ → Pos} {S : Finset (Fin N)}
    {κ A B Y M s : ℝ} {H : out_o_H} (hn : 3 ≤ N)
    (h : F.Setup (L.I.from' false) P Bs T pad Cf cf N) (ho : ∃ D, L.Ok F D)
    (hk : 0 ≤ κ) (hρ' : κ*scRho N ≤ scRf N) (hy : Y ∈ Ioc 0 A) (hm : M ≤ A)
    (hpoly : 768*(1+A)^3 ≤ B)
    (htube : OutOHatData F L Z y κ Y S) (he : out_o_hat_GEvent F L false H Z y κ M s S)
    (hs : charge N ≤ s) (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L false Z y κ z (Icc L.I.b L.T') i j *
      ∑ k ∈ (S.erase i).erase j, out_o_floor N H (Z k) (fun d => Z (![i,j] d)) ≤ B*(N*scTau N^3*s) := by
  obtain ⟨C,hC,X,hX,Bad,D,hfix,hsmall⟩ := he
  let W := Ww F L false Z y κ z (Icc L.I.b L.T')
  let G (i j k : Fin N) := out_o_floor N H (Z k) (fun d => Z (![i,j] d))
  let V (c : arr_ExtColour N) := S \ (D c ∪ arr_ext_K c)
  let f (c : arr_ExtColour N) := arr_ext_part (V c) (arr_ext_K c \ D c) W G
  let x (i j k : Fin N) := W i j * G i j k
  let U := (N:ℝ)*scTau N^3*s
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hs' : 0 ≤ s := le_trans (by unfold charge; positivity) hs
  have hU : 0 ≤ U := by unfold U; positivity
  have hy' := hy.1
  have hA := hy.1.trans_le hy.2
  have hc := hC.1
  have hx := hX.1
  let K := 1+C*X*(2*(Y+1))
  have hK : 0 ≤ K := by unfold K; positivity
  have hg (i j k : Fin N) : 0 ≤ G i j k := ENNReal.toReal_nonneg
  have hf (c : arr_ExtColour N) (i j k : Fin N) : 0 ≤ f c i j k := by
    unfold f arr_ext_part
    split
    · exact mul_nonneg (out_o_W_nonneg ..) (hg i j k)
    · exact le_rfl
  have hb (c) (hgood : ¬ Bad c) :
      (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, f c i j k) ≤ K*U := by
    obtain ⟨g,ht,hcap,hle⟩ := hfix c hgood
    have hv : V c ⊆ S := Finset.sdiff_subset
    have havoid (i) (hi : i ∈ V c) : i ∉ D c ∧ i ∉ arr_ext_K c :=
      ⟨fun hx => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ hx),
       fun hx => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ hx)⟩
    refine le_trans ?_ (out_o_hat_pairs_gen F L Z y S κ z Y C X hz htube h ho hk hρ' hy' hc hx
      s hs _ _ g ht hcap (V c) hv havoid)
    exact arr_ext_reduce S (V c) (arr_ext_K c \ D c) hv W G (out_o_W_nonneg F L false Z y κ z)
      hg _ (fun i j => hle (fun d => Z (![i,j] d)))
  simp_rw [Finset.mul_sum]
  refine (arr_ext_recover hn S Bad D hsmall x f (K*U) (by positivity) hf hb ?_).trans ?_
  · intro i hi j hj k hkk c hmatch h₁ h₂ h₃ d _ _ _
    obtain ⟨_,hj'⟩ := Finset.mem_erase.mp hj
    obtain ⟨hkj,hk'⟩ := Finset.mem_erase.mp hkk
    have hki := (Finset.mem_erase.mp hk').1
    obtain ⟨h₄,h₅,h₆,_⟩ := arr_ext_match_mem hki.symm hkj.symm hmatch
    have heq : f c i j k = x i j k :=
      ite_eq_left ⟨Finset.mem_sdiff.mpr ⟨hi,fun h => (Finset.mem_union.mp h).elim h₁
        (fun hi => h₄ (Finset.mem_union_right _ hi))⟩,
        Finset.mem_sdiff.mpr ⟨hj',fun h => (Finset.mem_union.mp h).elim h₂
          (fun hj => h₅ (Finset.mem_union_right _ hj))⟩,
        Finset.mem_sdiff.mpr ⟨h₆,h₃⟩⟩
    exact (le_of_eq heq.symm).trans (le_add_of_nonneg_right (hf d i j k))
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
