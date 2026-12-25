module
public import ChaosF.Section7.Proofs.TupleTrim
public import ChaosF.Section7.Proofs.MktDeg

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical

/-- Convert the disjoint past-pair test to an ordered pair count.
The full near-degree bound is on S₀; its late subset need not be
closed under the near relation. -/
theorem w1_near_past_pair_count {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (S₀ : Finset (Fin N)) (Q : Fin N→Fin N→Prop)
    (Λ K : ℝ) (hΛ : 0≤Λ) (hK : 0≤K)
    (hdeg : ∀ i∈S₀,(((S₀.erase i).filter (fun j=>L.I.near F.E back (Z i) (Z j))).card:ℝ)≤Λ)
    (hQ : ∀ i j,Q i j→S7.Ne F L back Z S₀ i j)
    (hmatch : ∀ k : ℕ,∀ M : Fin k→Fin 2→Fin N,Function.Injective (Function.uncurry M)→
      (∀ e,Q (M e 0) (M e 1))→(k:ℝ)≤K) :
    (((Finset.univ : Finset (Fin N×Fin N)).filter (fun e=>Q e.1 e.2)).card:ℝ)≤4*K*Λ := by
  let T : Finset (Fin 2→Fin N) := Finset.univ.filter fun t=>Q (t 0) (t 1)
  have ht (x : Fin 2→Fin N) (hx : x∈T) : Q (x 0) (x 1) := (Finset.mem_filter.mp hx).2
  have hcap (A : Finset (Fin 2→Fin N)) (hA : A⊆T)
      (hdis : ∀ t∈A,∀ u∈A,t≠u→∀ i j,t i≠u j) : A.card≤⌊K⌋₊ := by
    let M : Fin A.card→Fin 2→Fin N := fun e=>A.equivFin.symm e
    have hM (e : Fin A.card) : M e∈A := (A.equivFin.symm e).property
    have hMinj : Function.Injective M := fun _ _ h=>A.equivFin.symm.injective (Subtype.ext h)
    apply Nat.le_floor
    refine hmatch A.card M ?_ (fun e=>ht _ (hA (hM e)))
    rintro ⟨e,i⟩ ⟨f,j⟩ heq
    have hef : e=f := by
      by_contra hne
      exact hdis _ (hM e) _ (hM f) (fun h=>hne (hMinj h)) i j heq
    subst f
    have hij : i=j := by
      have hn := (hQ _ _ (ht _ (hA (hM e)))).2.2.1
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hn heq).elim
      · exact (hn heq.symm).elim
      · rfl
    subst j
    rfl
  have hdeg' (x : Fin N) (hx : x∈S₀) : ((S₀.filter (fun y=>Ne F L back Z S₀ x y)).card:ℝ)≤Λ := by
    have he : S₀.filter (fun y=>Ne F L back Z S₀ x y)=S₀.filter (fun y=>Ne F L back Z S₀ y x) := by
      ext y
      simp only [Finset.mem_filter]
      exact and_congr_right (fun _=>⟨mkt_Ne_comm F L back Z S₀ x y,mkt_Ne_comm F L back Z S₀ y x⟩)
    rw [he]
    exact mkt_ne_card_le F L back Z S₀ Λ hdeg x hx
  let D := ⌊2*Λ⌋₊
  have hTdeg (x : Fin N) : (T.filter fun t=>∃ i,t i=x).card≤D := by
    apply Nat.le_floor
    let V := (T.filter fun t=>t 0=x)
    let W := (T.filter fun t=>t 1=x)
    have hsub : T.filter (fun t=>∃ i,t i=x)⊆V∪W := by
      intro t h
      obtain ⟨ht',i,hi⟩ := Finset.mem_filter.mp h
      fin_cases i
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht',hi⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht',hi⟩)
    have hV : (V.card:ℝ)≤Λ := by
      by_cases hx : x∈S₀
      · have h := Finset.card_le_card_of_injOn (fun t : Fin 2→Fin N=>t 1)
          (s:=V) (t:=S₀.filter (fun y=>Ne F L back Z S₀ x y)) (by
            intro t ht'
            obtain ⟨ht'',he⟩ := Finset.mem_filter.mp ht'
            have h := hQ _ _ (ht t ht'')
            rw [he] at h
            exact Finset.mem_filter.mpr ⟨h.2.1,h⟩) (by
            intro t ht' t' ht'' he
            funext i
            fin_cases i
            · exact (Finset.mem_filter.mp ht').2.trans (Finset.mem_filter.mp ht'').2.symm
            · exact he)
        exact (by exact_mod_cast h : (V.card:ℝ)≤_).trans (hdeg' x hx)
      · have h : V=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro t ht'
          obtain ⟨ht'',he⟩ := Finset.mem_filter.mp ht'
          exact hx (he ▸ (hQ _ _ (ht t ht'')).1)
        rw [h,Finset.card_empty,Nat.cast_zero]
        exact hΛ
    have hW : (W.card:ℝ)≤Λ := by
      by_cases hx : x∈S₀
      · have h := Finset.card_le_card_of_injOn (fun t : Fin 2→Fin N=>t 0)
          (s:=W) (t:=S₀.filter (fun y=>Ne F L back Z S₀ x y)) (by
            intro t ht'
            obtain ⟨ht'',he⟩ := Finset.mem_filter.mp ht'
            have h := mkt_Ne_comm F L back Z S₀ _ _ (hQ _ _ (ht t ht''))
            rw [he] at h
            exact Finset.mem_filter.mpr ⟨h.2.1,h⟩) (by
            intro t ht' t' ht'' he
            funext i
            fin_cases i
            · exact he
            · exact (Finset.mem_filter.mp ht').2.trans (Finset.mem_filter.mp ht'').2.symm)
        exact (by exact_mod_cast h : (W.card:ℝ)≤_).trans (hdeg' x hx)
      · have h : W=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro t ht'
          obtain ⟨ht'',he⟩ := Finset.mem_filter.mp ht'
          exact hx (he ▸ (hQ _ _ (ht t ht'')).2.1)
        rw [h,Finset.card_empty,Nat.cast_zero]
        exact hΛ
    have hC := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact (by exact_mod_cast hC : (((T.filter fun t=>∃ i,t i=x).card:ℝ))≤(V.card:ℝ)+W.card).trans (by linarith)
  have H := (tuple_trim_proof 2 ⌊K⌋₊ T (by decide) hcap).2 D (fun v=>by
    convert hTdeg v using 1
    congr 1
    ext t
    simp)
  have hEq : (((Finset.univ : Finset (Fin N×Fin N)).filter (fun e=>Q e.1 e.2)).card)=T.card := by
    apply Finset.card_bij (fun e _=>![e.1,e.2])
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
    · intro e he f hf h
      exact Prod.ext (congrFun h 0) (congrFun h 1)
    · intro t ht'
      refine ⟨(t 0,t 1),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht t ht'⟩,?_⟩
      funext j
      fin_cases j <;> rfl
  rw [hEq]
  have hH : (T.card:ℝ)≤2*(⌊K⌋₊:ℝ)*(D:ℝ) := by exact_mod_cast H
  have hD : (D:ℝ)≤2*Λ := Nat.floor_le (by positivity)
  exact hH.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le hK) (by norm_num)) hD
    (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring))

end ChaosF.Proofs
