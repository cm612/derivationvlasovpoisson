module
public import ChaosF.Section7.Proofs.SignedTupleIncidence
public import ChaosF.Section7.Proofs.MatrixFiveEvent

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

set_option maxHeartbeats 500000 in
/-- The weighted incidence on either five-label tree uses row and column
mass, not counting degree. Thus even a dense light matrix is allowed. -/
theorem matrix_light_incidence {V : Type*} [Fintype V] [DecidableEq V]
    (A B C D : V→V→ℝ) (a b c d : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hA : ∀ i j,0≤A i j) (hB : ∀ i j,0≤B i j) (hC : ∀ i j,0≤C i j) (hD : ∀ i j,0≤D i j)
    (hrA : ∀ i,∑ j,A i j≤a) (hcA : ∀ j,∑ i,A i j≤a)
    (hrB : ∀ i,∑ j,B i j≤b) (hcB : ∀ j,∑ i,B i j≤b)
    (hrC : ∀ i,∑ j,C i j≤c) (hcC : ∀ j,∑ i,C i j≤c)
    (hrD : ∀ i,∑ j,D i j≤d) (hcD : ∀ j,∑ i,D i j≤d)
    (third : Bool) (l : V) :
    ∑ t∈Finset.univ.filter (fun t : Fin 5→V=>l∈Finset.univ.image t),
      A (t 0) (t 1)*B (t 0) (t 2)*C (t (if third then 2 else 0)) (t 3)*D (t 3) (t 4)≤5*a*b*c*d := by
  let parent : Fin 4→Fin 5 := ![0,0,(if third then 2 else 0),3]
  have hp (i : Fin 4) : (parent i).val < i.val+1 := by cases third <;> fin_cases i <;> decide
  let K : Fin 4→V→V→ℝ := ![A,B,C,D]
  let M : Fin 4→ℝ := ![a,b,c,d]
  have hK (i : Fin 4) (x y : V) : 0≤K i x y := by fin_cases i <;> first | exact hA x y | exact hB x y | exact hC x y | exact hD x y
  have hM (i : Fin 4) : 0≤M i := by fin_cases i <;> assumption
  have hrow (i : Fin 4) (x : V) : ∑ y,K i x y≤M i := by fin_cases i <;> first | exact hrA x | exact hrB x | exact hrC x | exact hrD x
  have hcol (i : Fin 4) (y : V) : ∑ x,K i x y≤M i := by fin_cases i <;> first | exact hcA y | exact hcB y | exact hcC y | exact hcD y
  have H := signed_tuple_incidence parent hp K hK M hM hrow hcol (fun _=>1) (fun _=>⟨zero_le_one,le_rfl⟩) l
  have HH : (∑ t∈Finset.univ.filter (fun t : Fin 5→V=>l∈Finset.univ.image t),
      A (t 0) (t 1)*B (t 0) (t 2)*C (t (if third then 2 else 0)) (t 3)*D (t 3) (t 4))≤(4+1)*(a*b*c*d) := by
    simpa [Fin.prod_univ_four,parent,K,M] using H
  exact HH.trans_eq (by ring)

end ChaosF.Proofs
