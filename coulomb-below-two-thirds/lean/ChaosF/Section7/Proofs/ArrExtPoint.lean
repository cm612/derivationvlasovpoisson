module

public import ChaosF.Section7.Proofs.ArrExtReduce
public import ChaosF.Section7.Proofs.ArrExtCap

/-! # The two receiver prices dominate the actual impulse for each ordered triple -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7

theorem arr_ext_point (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0<C ∧ ∃ n : ℕ,
      ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool), n ≤ N →
      F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ R, L.Ok F R) →
      ∀ (Z : Config N) (i j k : Fin N), i ≠ j → i ≠ k → j ≠ k →
      ∀ c, arr_ext_match i j k c → ∀ W : ℝ, 0 ≤ W →
      let g (d) := W * arr_ext_cost F L b (arr_ext_A F.E L.I b χ (arr_ext_J d) Z)
        (Z k) (fun r => Z (![i,j] r))
      W * (Tw F L b Z (Icc F.α F.θ) i k * (extA F L χ b Z i + extA F L χ b Z k)) ≤
        C*g c + C*g (arr_ext_flip i j k c) := by
  obtain ⟨C,hC,n,hsp⟩ := arr_ext_split χ hχ P Bs T pad Cf cf
  obtain ⟨n',hcut⟩ := arr_ext_cut
  refine ⟨C,hC,n+n',?_⟩
  intro F N L b hn h ho Z i j k hij hik hjk c hc W hw g
  let J := arr_ext_J c
  let K := arr_ext_J (arr_ext_flip i j k c)
  have hB := hsp F N L b (by omega) h ho (hcut L (by omega) h.env.beta.1 ho) J K Z
  obtain ⟨hd,hpart⟩ := arr_ext_partition hc
  have hp' : J ∪ K = ((Finset.univ.erase k).erase j).erase i := by
    change J ∪ K = _ at hpart
    rw [hpart]
    ext l
    simp only [Finset.mem_erase]
    tauto
  have hi := hB i j k hij hik hjk hd hpart
  have hk := hB k j i hjk.symm hik.symm hij.symm hd hp'
  have ht : Tw F L b Z (Icc F.α F.θ) i k = arr_rep_tw F L b (Z k) (Z i) :=
    arr_ext_tw_symm F L b (Z i) (Z k)
  rw [ht]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hi hk)
    (arr_ext_tw_nn ..)) hw).trans ?_
  have hv : 0 ≤ arr_ext_V N (Z i).2 (Z j) + arr_ext_V N (Z k).2 (Z j) :=
    add_nonneg (arr_ext_V_nn ..) (arr_ext_V_nn ..)
  have hs : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hh := mul_nonneg hC.le (mul_nonneg hw (mul_nonneg (arr_ext_tw_nn F L b (Z k) (Z i))
    (mul_nonneg hs hv)))
  unfold arr_ext_V at hh
  unfold g arr_ext_cost arr_ext_V
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,J,K,norm_sub_rev (Z i).2 (Z k).2]
  linarith only [hh]

end ChaosF.Proofs
