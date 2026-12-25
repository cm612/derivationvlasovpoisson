module
public import ChaosF.Section7.Proofs.CurShiftHeavyTrim

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
set_option backward.isDefEq.respectTransparency false

/-- Heavy triples can be removed by deleting receivers, while every
third source remains in the original force sum. Expand the heavy
cover to the receiver of every incident tuple; the local incidence
degree pays only another polylogarithmic factor. -/
theorem cur_shift_receiver_trim {N n : ℕ} (T : (Fin 3→Fin N)→ℝ)
    (hT : ∀ t,0≤T t) (m ell : ℝ) (hm : 0≤m) (hell : 0<ell)
    (hG : ∀ w : (Fin 3→Fin N)→ℝ,(∀ t,0≤w t ∧ w t≤1)→∀ J : ℝ,0≤J→
      (∀ i,∑ t∈Finset.univ.filter (fun t : Fin 3→Fin N=>i∈Finset.univ.image t),w t*T t≤J)→
      (∑ t,w t*T t)≤2*Real.exp 1*m+2*(n:ℝ)*3*J)
    (S : Finset (Fin 3→Fin N)) (D : ℕ)
    (hD : ∀ i,(S.filter fun t=>∃ k,t k=i).card≤D) :
    ∃ O : Finset (Fin N),
      O.card≤3*⌈2*Real.exp 1*m/ell+2*(n:ℝ)*3⌉₊*D ∧
      (∀ t∈S,t 0∉O→T t≤ell) ∧
      (∑ t∈S.filter (fun t=>t 0∉O),T t)≤2*Real.exp 1*m+2*(n:ℝ)*3*(ell*D) := by
  obtain ⟨O,hO,hlight,_⟩ := cur_shift_heavy_trim (d:=3) (n:=n) (by norm_num) T hT m ell hm hell hG S D hD
  let P := fun i : Fin N=>S.filter fun t=>∃ k,t k=i
  let U := O.biUnion P
  let O' := U.image (fun t=>t 0)
  have hc : O'.card≤3*⌈2*Real.exp 1*m/ell+2*(n:ℝ)*3⌉₊*D := calc
    _ ≤ U.card := Finset.card_image_le
    _ ≤ ∑ i∈O,(P i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i∈O,D := Finset.sum_le_sum fun i _=>hD i
    _ = O.card*D := by simp
    _ ≤ _ := Nat.mul_le_mul_right D hO
  have hlight' (t : Fin 3→Fin N) (ht : t∈S) (hi : t 0∉O') : T t≤ell := by
    apply hlight t ht
    intro k hk
    have htU : t∈U := Finset.mem_biUnion.mpr ⟨t k,hk,Finset.mem_filter.mpr ⟨ht,k,rfl⟩⟩
    exact hi (Finset.mem_image_of_mem _ htU)
  let V := S.filter fun t=>t 0∉O'
  let w : (Fin 3→Fin N)→ℝ := fun t=>if t∈V then 1 else 0
  have hw (t : Fin 3→Fin N) : 0≤w t ∧ w t≤1 := by unfold w; split_ifs <;> norm_num
  have he (t : Fin 3→Fin N) : w t*T t=if t∈V then T t else 0 := by unfold w; split_ifs <;> simp
  have hrow (i : Fin N) : (∑ t∈Finset.univ.filter (fun t : Fin 3→Fin N=>i∈Finset.univ.image t),w t*T t)≤ell*D := by
    let Q := V.filter fun t=>∃ k,t k=i
    simp_rw [he]
    have hh : ((Finset.univ.filter (fun t : Fin 3→Fin N=>i∈Finset.univ.image t)).filter (·∈V))=Q := by
      ext t; simp [Q,and_comm]
    rw [←Finset.sum_filter,hh]
    calc
      _ ≤ ∑ _t∈Q,ell := by
        apply Finset.sum_le_sum
        intro t ht
        obtain ⟨htV,_⟩ := Finset.mem_filter.mp ht
        obtain ⟨htS,havoid⟩ := Finset.mem_filter.mp htV
        exact hlight' t htS havoid
      _ = (Q.card:ℝ)*ell := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (D:ℝ)*ell := by
        apply mul_le_mul_of_nonneg_right _ hell.le
        exact_mod_cast (Finset.card_le_card (show Q⊆S.filter (fun t=>∃ k,t k=i) from
          fun t ht=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1,(Finset.mem_filter.mp ht).2⟩)).trans (hD i)
      _ = _ := mul_comm _ _
  have H := hG w hw (ell*D) (by positivity) hrow
  simp_rw [he] at H
  rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] at H
  exact ⟨O',hc,hlight',H⟩

end ChaosF.Proofs
