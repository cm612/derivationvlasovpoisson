module

public import ChaosF.Section7.Proofs.ArrExtOmit

/-! # Recovering the sum over triples from the estimates for separate colours -/

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

theorem arr_ext_match_mem {N : ℕ} {i j k : Fin N} {c : arr_ExtColour N}
    (hik : i ≠ k) (hjk : j ≠ k) (hm : arr_ext_match i j k c) :
    i ∉ arr_ext_J c ∪ arr_ext_K c ∧ j ∉ arr_ext_J c ∪ arr_ext_K c ∧ k ∈ arr_ext_K c ∧
      arr_ext_match i j k (arr_ext_flip i j k c) := by
  obtain ⟨ha,hb⟩ := hm
  refine ⟨?_,?_,?_,?_,hb⟩
  · simp [arr_ext_J,arr_ext_K,ha i (by simp),hb i (by simp),hik]
  · simp [arr_ext_J,arr_ext_K,ha j (by simp),hb j (by simp),hjk]
  · simp [arr_ext_K,ha k (by simp),hb k (by simp)]
  intro l hl
  simp only [arr_ext_flip,ite_eq_left hl,ha l hl]

theorem arr_ext_recover {N : ℕ} (hn : 3 ≤ N) (S : Finset (Fin N))
    (B : arr_ExtColour N → Prop) (D : arr_ExtColour N → Finset (Fin N))
    (hsmall : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, (∑ c, if B c ∨ i ∈ D c ∨ j ∈ D c ∨ k ∈ D c
      then (1:ℝ) else 0) ≤ (Fintype.card (arr_ExtColour N):ℝ)/256)
    (x : Fin N → Fin N → Fin N → ℝ) (f : arr_ExtColour N → Fin N → Fin N → Fin N → ℝ)
    (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ c i j k, 0 ≤ f c i j k)
    (hbound : ∀ c, ¬B c →
      ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, f c i j k ≤ M)
    (hp : ∀ i ∈ S, ∀ j ∈ S.erase i, ∀ k ∈ (S.erase i).erase j,
      ∀ c, arr_ext_match i j k c → i ∉ D c → j ∉ D c → k ∉ D c →
        let d := arr_ext_flip i j k c
        i ∉ D d → j ∉ D d → k ∉ D d → x i j k ≤ f c i j k + f d i j k) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, x i j k ≤ 256*M := by
  let g (i j k : Fin N) (c : arr_ExtColour N) := if B c then 0 else f c i j k
  let n : ℝ := Fintype.card (arr_ExtColour N)
  have hn' : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have h (i) (hi : i ∈ S) (j) (hj : j ∈ S.erase i) (k) (hk : k ∈ (S.erase i).erase j) :
      n*x i j k ≤ 256*∑ c, g i j k c := by
    obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
    obtain ⟨hki,hkS⟩ := mem_erase.mp hk'
    obtain ⟨hji,hjS⟩ := mem_erase.mp hj
    by_cases hx : 0 ≤ x i j k
    swap
    · exact (mul_nonpos_of_nonneg_of_nonpos hn'.le (le_of_not_ge hx)).trans
        (mul_nonneg (by norm_num) (sum_nonneg fun c _ => by
          unfold g; split; exact le_rfl; exact hf ..))
    let A (c) := B c ∨ i ∈ D c ∨ j ∈ D c ∨ k ∈ D c
    refine arr_ext_cover hn i j k hji.symm hki.symm hkj.symm A _ _ hx
      (fun c => by unfold g; split; exact le_rfl; exact hf c i j k) ?_ ?_
    · refine le_trans (sum_le_sum ?_) (hsmall i hi j hjS k hkS)
      intro c _
      by_cases ha : A c
      · exact (ite_eq_left ha).le.trans_eq (ite_eq_left ha).symm
      exact (ite_eq_right ha).le.trans_eq (ite_eq_right ha).symm
    intro c hm hc hd
    unfold A at hc hd
    simp only [not_or] at hc hd
    simp only [g,ite_eq_right hc.1,ite_eq_right hd.1]
    exact hp i hi j hj k hk c hm hc.2.1 hc.2.2.1 hc.2.2.2 hd.2.1 hd.2.2.1 hd.2.2.2
  have hh : ∀ c, (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, g i j k c) ≤ M := by
    intro c
    by_cases hb : B c
    · simpa [g,hb] using hM
    simpa only [g,ite_eq_right hb] using hbound c hb
  apply le_of_mul_le_mul_left _ hn'
  simp only [mul_sum]
  refine (sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun k hk =>
    h i hi j hj k hk).trans ?_
  simp only [← mul_sum]
  have hmove (i j : Fin N) : (∑ k ∈ (S.erase i).erase j, ∑ c, g i j k c) =
      ∑ c, ∑ k ∈ (S.erase i).erase j, g i j k c := sum_comm
  have hmove' (i : Fin N) :
      (∑ j ∈ S.erase i, ∑ c, ∑ k ∈ (S.erase i).erase j, g i j k c) =
        ∑ c, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, g i j k c := sum_comm
  simp_rw [hmove,hmove']
  rw [sum_comm,mul_left_comm n]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [sum_const,card_univ,nsmul_eq_mul,n] using (sum_le_sum (s:=univ) fun c _ => hh c)

end ChaosF.Proofs
