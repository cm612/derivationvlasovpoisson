module
public import ChaosF.Section7.Proofs.CurShiftIncidence
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace ChaosF.Proofs
open Set Classical

/-- Ordered triples written as a function on Fin 3 are equivalent
to an ordinary product. This keeps the sum and incidence conventions
identical to the disjoint-tuple test. -/
def curTripleEquiv (V : Type*) : (Fin 3→V)≃V×V×V where
  toFun f := (f 0,f 1,f 2)
  invFun t := ![t.1,t.2.1,t.2.2]
  left_inv f := by funext i; fin_cases i <;> simp
  right_inv t := by rcases t with ⟨a,b,c⟩; rfl

theorem cur_triple_sum {V : Type*} [Fintype V] (f : (Fin 3→V)→ℝ) :
    ∑ t,f t=∑ i : V,∑ j : V,∑ k : V,f ![i,j,k] := by
  classical
  calc
    _ = ∑ t : V×V×V,f ((curTripleEquiv V).symm t) := (Equiv.sum_comp (curTripleEquiv V).symm f).symm
    _ = _ := by simp_rw [Fintype.sum_prod_type]; rfl

/-- The generic star incidence algebra in the tuple indexing
used by cur_shift_disjoint_test. -/
theorem cur_star_tuple_incidence {V : Type*} [Fintype V] (A B : V→V→ℝ)
    (hA : ∀ i j,0≤A i j) (hB : ∀ i j,0≤B i j) (D E : ℝ) (hD : 0≤D) (hE : 0≤E)
    (haRow : ∀ i,∑ j,A i j≤D) (haCol : ∀ j,∑ i,A i j≤D)
    (hbRow : ∀ i,∑ k,B i k≤E) (hbCol : ∀ k,∑ i,B i k≤E) (l : V) :
    ∑ t∈Finset.univ.filter (fun t : Fin 3→V=>l∈Finset.univ.image t),
      A (t 0) (t 1)*B (t 0) (t 2)≤3*D*E := by
  classical
  rw [Finset.sum_filter]
  have he : (∑ t : Fin 3→V,if l∈Finset.univ.image t then A (t 0) (t 1)*B (t 0) (t 2) else 0)=
      ∑ t : V×V×V,if t.1=l ∨ t.2.1=l ∨ t.2.2=l then A t.1 t.2.1*B t.1 t.2.2 else 0 := by
    rw [←Equiv.sum_comp (curTripleEquiv V) (fun t : V×V×V=>if t.1=l ∨ t.2.1=l ∨ t.2.2=l then A t.1 t.2.1*B t.1 t.2.2 else 0)]
    apply Finset.sum_congr rfl
    intro t _
    have h : l∈Finset.univ.image t↔t 0=l ∨ t 1=l ∨ t 2=l := by
      constructor
      · intro H
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp H
        fin_cases i <;> tauto
      · rintro (h|h|h)
        · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,h⟩
        · exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,h⟩
        · exact Finset.mem_image.mpr ⟨2,Finset.mem_univ _,h⟩
    change (if l∈Finset.univ.image t then _ else 0)=(if t 0=l ∨ t 1=l ∨ t 2=l then _ else 0)
    by_cases hh : l∈Finset.univ.image t
    · rw [if_pos hh,if_pos (h.mp hh)]; rfl
    · rw [if_neg hh,if_neg (fun H=>hh (h.mpr H))]
  rw [he,←Finset.sum_filter]
  exact cur_star_incidence A B hA hB D E hD hE haRow haCol hbRow hbCol l

end ChaosF.Proofs
