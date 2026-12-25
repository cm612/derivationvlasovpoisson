module
public import ChaosF.Section7.Proofs.TupleTrim

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
set_option backward.isDefEq.respectTransparency false

/-- A single weighted disjoint-tuple test handles both deletion of
heavy tuples and the sum of retained tuples. Test a disjoint family
with weight ell/T, then cover it by a maximal disjoint family.
The event is independent of the adaptively chosen list. -/
theorem cur_shift_heavy_trim {N d n : ℕ} (hd : 1≤d) (T : (Fin d→Fin N)→ℝ)
    (hT : ∀ t,0≤T t) (m ell : ℝ) (hm : 0≤m) (hell : 0<ell)
    (hG : ∀ w : (Fin d→Fin N)→ℝ,(∀ t,0≤w t ∧ w t≤1)→∀ J : ℝ,0≤J→
      (∀ i,∑ t∈Finset.univ.filter (fun t : Fin d→Fin N=>i∈Finset.univ.image t),w t*T t≤J)→
      (∑ t,w t*T t)≤2*Real.exp 1*m+2*(n:ℝ)*d*J)
    (S : Finset (Fin d→Fin N)) (D : ℕ)
    (hD : ∀ i,(S.filter fun t=>∃ k,t k=i).card≤D) :
    ∃ O : Finset (Fin N),
      O.card≤d*⌈2*Real.exp 1*m/ell+2*(n:ℝ)*d⌉₊ ∧
      (∀ t∈S,(∀ k,t k∉O)→T t≤ell) ∧
      (∑ t∈S.filter (fun t=>∀ k,t k∉O),T t)≤2*Real.exp 1*m+2*(n:ℝ)*d*(ell*D) := by
  classical
  let H := S.filter fun t=>ell<T t
  let K := ⌈2*Real.exp 1*m/ell+2*(n:ℝ)*d⌉₊
  have hc : ∀ Q⊆H,(∀ t∈Q,∀ t'∈Q,t≠t'→∀ i j,t i≠t' j)→Q.card≤K := by
    intro Q hQ hdis
    let w := fun t : Fin d→Fin N=>if t∈Q then ell/T t else 0
    have hwt (t : Fin d→Fin N) : w t*T t=if t∈Q then ell else 0 := by
      unfold w
      split_ifs with ht
      · have hpos := hell.trans (Finset.mem_filter.mp (hQ ht)).2
        field_simp
      · simp
    have hw (t : Fin d→Fin N) : 0≤w t ∧ w t≤1 := by
      unfold w
      split_ifs with ht
      · have hpos := hell.trans (Finset.mem_filter.mp (hQ ht)).2
        exact ⟨div_nonneg hell.le hpos.le,(div_le_one hpos).mpr (Finset.mem_filter.mp (hQ ht)).2.le⟩
      · norm_num
    have hrow (i : Fin N) :
        ∑ t∈Finset.univ.filter (fun t : Fin d→Fin N=>i∈Finset.univ.image t),w t*T t≤ell := by
      let U := Q.filter fun t=>∃ k,t k=i
      have hU : U.card≤1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        obtain ⟨haQ,j,hj⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbQ,k,hk⟩ := Finset.mem_filter.mp hb
        by_contra hne
        exact hdis a haQ b hbQ hne j k (hj.trans hk.symm)
      simp_rw [hwt]
      have he : ((Finset.univ.filter (fun t : Fin d→Fin N=>i∈Finset.univ.image t)).filter (·∈Q))=U := by
        ext t
        simp [U,and_comm]
      rw [←Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hU) hell.le).trans_eq (one_mul ell)
    have hsum := hG w hw ell hell.le hrow
    simp_rw [hwt] at hsum
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul] at hsum
    have hQcard : (Q.card:ℝ)≤2*Real.exp 1*m/ell+2*(n:ℝ)*d := by
      have H' := (le_div_iff₀ hell).mpr hsum
      rw [add_div,mul_div_cancel_right₀ _ hell.ne'] at H'
      exact H'
    have hK : (Q.card:ℝ)≤(K:ℝ) := hQcard.trans (Nat.le_ceil _)
    exact_mod_cast hK
  obtain ⟨⟨O,hO,hcover⟩,_⟩ := tuple_trim_proof d K H hd hc
  have hlight (t : Fin d→Fin N) (ht : t∈S) (havoid : ∀ k,t k∉O) : T t≤ell := by
    by_contra! hh
    obtain ⟨i,hi⟩ := hcover t (Finset.mem_filter.mpr ⟨ht,hh⟩)
    exact havoid i hi
  let V := S.filter fun t=>∀ k,t k∉O
  let w : (Fin d→Fin N)→ℝ := fun t=>if t∈V then 1 else 0
  have hw (t : Fin d→Fin N) : 0≤w t ∧ w t≤1 := by unfold w; split_ifs <;> norm_num
  have hwt (t : Fin d→Fin N) : w t*T t=if t∈V then T t else 0 := by unfold w; split_ifs <;> simp
  have hrow (i : Fin N) : ∑ t∈Finset.univ.filter (fun t : Fin d→Fin N=>i∈Finset.univ.image t),w t*T t≤ell*D := by
    let U := V.filter fun t=>∃ k,t k=i
    simp_rw [hwt]
    have he : ((Finset.univ.filter (fun t : Fin d→Fin N=>i∈Finset.univ.image t)).filter (·∈V))=U := by ext t; simp [U,and_comm]
    rw [←Finset.sum_filter,he]
    calc
      _ ≤ ∑ t∈U,ell := by
        apply Finset.sum_le_sum
        intro t ht
        obtain ⟨htV,_⟩ := Finset.mem_filter.mp ht
        obtain ⟨htS,havoid⟩ := Finset.mem_filter.mp htV
        exact hlight t htS havoid
      _ = (U.card:ℝ)*ell := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (D:ℝ)*ell := by
        apply mul_le_mul_of_nonneg_right _ hell.le
        exact_mod_cast (Finset.card_le_card (show U⊆S.filter (fun t=>∃ k,t k=i) from
          fun t ht=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1,(Finset.mem_filter.mp ht).2⟩)).trans (hD i)
      _ = _ := mul_comm _ _
  have hsum := hG w hw (ell*D) (by positivity) hrow
  simp_rw [hwt] at hsum
  rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] at hsum
  exact ⟨O,hO,hlight,hsum⟩

end ChaosF.Proofs
