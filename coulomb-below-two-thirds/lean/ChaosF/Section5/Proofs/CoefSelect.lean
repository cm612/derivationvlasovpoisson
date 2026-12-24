module
public import ChaosF.Section5.Proofs.CoefDegree
public import ChaosF.Section5.Proofs.CoefRowEvent

@[expose] public section
namespace ChaosF.Proofs
open Finset Set Classical

/-- Pair budget after graph expansion. Only receiving anchors of
over-cap pairs are deleted; the frozen source list is unchanged. -/
theorem coef_select {N : ℕ} (U : Phase→Phase→ℝ) (w : Config N)
    (hU : ∀ x y,0≤U x y) (hSym : ∀ x y,U x y=U y x)
    (t s K mV mF : ℝ) (ht : 0<t) (hs : 0≤s) (hts : t^2≤s) (hK : 0≤K)
    (D₀ B : Finset (Fin N))
    (hrow : ∀ i,((univ.filter fun j=>j∉D₀ ∧ (i≠j ∧ t<U (w i) (w j))).card:ℝ)≤K)
    (n : ℕ)
    (hV : FutureTupleBudget coefPairSupport (fun p=>coefPairValue (fun x y=>U x y^2) p w) mV n 2)
    (hF : FutureTupleBudget coefPairSupport (fun p=>coefPairValue (fun x y=>if s<U x y^2 then 1 else 0) p w) mF n 2) :
    ∃ D : Finset (Fin N), D₀∪B⊆D ∧
      (D.card:ℝ)≤((D₀.card:ℝ)+B.card)*(1+K)+2*Real.exp 1*mF+2*(n:ℝ)*2*(2*K) ∧
      (∀ i∉D,∀ j,i≠j→t<U (w i) (w j)→j∉D₀∪B) ∧
      (∀ i∉D,((univ.filter fun j=>i≠j ∧ t<U (w i) (w j)).card:ℝ)≤K) ∧
      (∀ i∉D,∀ j,i≠j→U (w i) (w j)^2≤s) ∧
      ∀ A' : Finset (Fin N×Fin N),
        (∀ p∈A',p.1∉D ∧ p.1≠p.2 ∧ t<U (w p.1) (w p.2)) →
        ∑ p∈A',U (w p.1) (w p.2)^2≤2*Real.exp 1*mV+2*(n:ℝ)*2*(2*K*s) := by
  classical
  let R := fun i j : Fin N=>i≠j ∧ t<U (w i) (w j)
  have hR (i j : Fin N) (hij : R i j) : R j i := ⟨hij.1.symm,by rw [hSym (w j) (w i)]; exact hij.2⟩
  obtain ⟨D₁,hD₁,hD₁c,hno,hout,hin⟩ := coef_expand_degree R hR D₀ B K hK (fun i=>by simpa [R] using hrow i)
  let A := univ.filter (fun p : Fin N×Fin N=>p.1∉D₁ ∧ R p.1 p.2)
  let v := fun p=>coefPairValue (fun x y=>U x y^2) p w
  let flag := fun p=>coefPairValue (fun x y=>if s<U x y^2 then 1 else 0) p w
  have hv (p : Fin N×Fin N) : 0≤v p := by unfold v coefPairValue; split <;> positivity
  have hf (p : Fin N×Fin N) : 0≤flag p ∧ flag p≤1 := by
    unfold flag coefPairValue
    split
    · norm_num
    · dsimp only; split <;> norm_num
  have hvA (p : Fin N×Fin N) (hp : p∈A) : v p=U (w p.1) (w p.2)^2 := by
    unfold v coefPairValue
    rw [if_neg (mem_filter.mp hp).2.2.1]
  have hbad (p : Fin N×Fin N) (hp : p∈A) (h : s<v p) : flag p=1 := by
    rw [hvA p hp] at h
    unfold flag coefPairValue
    rw [if_neg (mem_filter.mp hp).2.2.1]
    dsimp only
    rw [if_pos h]
  have hInc : ∀ i,((A.filter (fun p=>i∈coefPairSupport p)).card:ℝ)≤2*K := by
    intro i
    have he := coef_degree_incidence R hR D₁ K hK hout hin i
    convert he using 1
    congr 1
    congr 1
    ext p
    simp [A]
  obtain ⟨D₂,hD₂c,hcap,hsum⟩ := future_tuple_omit coefPairSupport Prod.fst A v flag (2*K) s mV mF n 2
    (by positivity) hs hv hf hbad hInc hV hF
  let D := D₁∪D₂
  have hD1 : D₁⊆D := subset_union_left
  have hD2 : D₂⊆D := subset_union_right
  have hDc : (D.card:ℝ)≤(D₁.card:ℝ)+D₂.card := by exact_mod_cast card_union_le D₁ D₂
  norm_num at hD₂c
  refine ⟨D,hD₁.trans hD1,by linarith only [hDc,hD₁c,hD₂c],?_,?_,?_,?_⟩
  · intro i hi j hij h
    exact hno i (fun hh=>hi (hD1 hh)) j ⟨hij,h⟩
  · intro i hi
    simpa [R] using hout i (fun h=>hi (hD1 h))
  · intro i hi j hij
    by_cases h : t<U (w i) (w j)
    · have hp : (i,j)∈A := mem_filter.mpr ⟨mem_univ _,fun hh=>hi (hD1 hh),hij,h⟩
      exact (hvA _ hp) ▸ hcap (i,j) hp (fun hh=>hi (hD2 hh))
    · exact (pow_le_pow_left₀ (hU _ _) (not_lt.mp h) 2).trans hts
  · intro A' hA'
    have hsub : A'⊆A := fun p hp=>mem_filter.mpr ⟨mem_univ _,fun h=>(hA' p hp).1 (hD1 h),(hA' p hp).2⟩
    have hsum' := hsum A' hsub (fun p hp h=>(hA' p hp).1 (hD2 h))
    have he : (∑ p∈A',v p)=∑ p∈A',U (w p.1) (w p.2)^2 := sum_congr rfl fun p hp=>hvA p (hsub hp)
    rw [he] at hsum'
    simpa only [Nat.cast_ofNat] using hsum'

end ChaosF.Proofs
