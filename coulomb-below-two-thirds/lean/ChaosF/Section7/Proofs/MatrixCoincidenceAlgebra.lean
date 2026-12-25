module
public import ChaosF.Section7.Proofs.MatrixLightRows

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- Deterministic split on the two auxiliary labels. All diagonal
entries of the near graph vanish. The terms intersecting the original
triple are bounded by its three near rows, without any condition
on the uncapped row of the encounter matrix. -/
theorem matrix_coincidence_split {V : Type*} [Fintype V] [DecidableEq V]
    (B D : V→V→ℝ) (M : ℝ) (hM : 0≤M)
    (hB : ∀ i j,0≤B i j ∧ B i j≤M) (hD : ∀ i j,0≤D i j)
    (hDs : ∀ i j,D i j=D j i) (hDdiag : ∀ i,D i i=0)
    (r i j k : V) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    let R := fun i=>∑ n,D i n
    let H := (Finset.univ.erase i |>.erase j |>.erase k)
    ∑ l,B r l*R l≤
      2*M*(R i+R j+R k)+∑ l∈H,∑ n∈H.erase l,B r l*D l n := by
  intro R H
  let C : Finset V := {i,j,k}
  have hHC : H = Finset.univ \ C := by
    ext x
    simp [H,C]
    tauto
  have hC : (∑ l∈C,R l)=R i+R j+R k := by
    simp [C,hij,hik,hjk,add_assoc]
  have hR (l : V) : 0≤R l := Finset.sum_nonneg fun n _=>hD _ _
  have hsplit : ∑ l,B r l*R l =
      (∑ l∈C,B r l*R l)+(∑ l∈H,B r l*R l) := by
    rw [hHC,add_comm,Finset.sum_sdiff (Finset.subset_univ C)]
  rw [hsplit]
  have hfirst : ∑ l∈C,B r l*R l≤M*(R i+R j+R k) := by
    calc
      _≤∑ l∈C,M*R l := Finset.sum_le_sum fun l _=>mul_le_mul_of_nonneg_right (hB _ _).2 (hR _)
      _=_ := by rw [←Finset.mul_sum,hC]
  have hsecond : ∑ l∈H,B r l*R l≤M*(R i+R j+R k)+∑ l∈H,∑ n∈H.erase l,B r l*D l n := by
    have he (l : V) : R l=(∑ n∈C,D l n)+(∑ n∈H,D l n) := by
      unfold R
      rw [hHC,add_comm,Finset.sum_sdiff (Finset.subset_univ C)]
    have he' : ∑ l∈H,B r l*R l=
        (∑ l∈H,∑ n∈C,B r l*D l n)+(∑ l∈H,∑ n∈H,B r l*D l n) := by
      simp_rw [he,mul_add,Finset.sum_add_distrib,mul_sum]
    rw [he']
    have hCpart : ∑ l∈H,∑ n∈C,B r l*D l n≤M*(R i+R j+R k) := by
      rw [Finset.sum_comm]
      calc
        _≤∑ n∈C,∑ l∈H,M*D n l := by
          apply Finset.sum_le_sum
          intro n _
          exact Finset.sum_le_sum fun l _=>by rw [←hDs l n]; exact mul_le_mul_of_nonneg_right (hB _ _).2 (hD _ _)
        _≤∑ n∈C,M*R n := by
          apply Finset.sum_le_sum
          intro n _
          rw [←Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) (fun l _ _=>hD _ _)) hM
        _=_ := by rw [←Finset.mul_sum,hC]
    have hHpart : ∑ l∈H,∑ n∈H,B r l*D l n=∑ l∈H,∑ n∈H.erase l,B r l*D l n := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [←Finset.sum_erase_add _ _ hl,hDdiag,mul_zero,add_zero]
    rw [hHpart]
    exact add_le_add_left hCpart _
  linarith

/-- Matrix row expansion with the unchanged displacement statement. -/
theorem matrix_pointwise_expansion {V : Type*} [Fintype V] [DecidableEq V]
    (B D : V→V→ℝ) (sl : V→ℝ) (M K Λ c : ℝ)
    (hM : 0≤M) (hK : 0≤K) (hΛ : 0≤Λ) (hc : 0≤c)
    (hB : ∀ i j,0≤B i j ∧ B i j≤M) (hD : ∀ i j,0≤D i j)
    (hDs : ∀ i j,D i j=D j i) (hDdiag : ∀ i,D i i=0)
    (hrow : ∀ r,∑ l,B r l≤K)
    (hsl : ∀ r,sl r≤Λ*(c+∑ n,D r n))
    (r i j k : V) (hr : r=i∨r=k) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    let R := fun i=>∑ n,D i n
    let H := (Finset.univ.erase i |>.erase j |>.erase k)
    sl r+∑ l,B r l*(sl r+sl l)≤
      Λ*((1+2*K)*c+(1+K+2*M)*(R i+R j+R k)+∑ l∈H,∑ n∈H.erase l,B r l*D l n) := by
  intro R H
  have hR (l : V) : 0≤R l := Finset.sum_nonneg fun n _=>hD _ _
  have hRr : R r≤R i+R j+R k := by rcases hr with h|h <;> rw [h] <;> linarith [hR i,hR j,hR k]
  have hsum : ∑ l,B r l*(sl r+sl l) ≤ ∑ l,B r l*(Λ*(c+R r)+Λ*(c+R l)) :=
    Finset.sum_le_sum fun l _=>mul_le_mul_of_nonneg_left (add_le_add (hsl r) (hsl l)) (hB _ _).1
  have hEq : (∑ l,B r l*(Λ*(c+R r)+Λ*(c+R l)))=
      Λ*((2*c+R r)*(∑ l,B r l)+∑ l,B r l*R l) := by
    simp_rw [show ∀ l, B r l*(Λ*(c+R r)+Λ*(c+R l))=Λ*((2*c+R r)*B r l+B r l*R l) by intro l;ring,
      ←Finset.mul_sum,Finset.sum_add_distrib]
    rw [←Finset.mul_sum]
  rw [hEq] at hsum
  have hmat := matrix_coincidence_split B D M hM hB hD hDs hDdiag r i j k hij hik hjk
  have H₁ := mul_le_mul_of_nonneg_left (hrow r) (show 0≤2*c+R r by linarith [hR r])
  have H₂ := mul_le_mul_of_nonneg_left hRr hK
  have H₃ := mul_le_mul_of_nonneg_left (show R r+(2*c+R r)*(∑ l,B r l)+∑ l,B r l*R l≤
    (2*K)*c+(1+K+2*M)*(R i+R j+R k)+∑ l∈H,∑ n∈H.erase l,B r l*D l n by
    change _≤_ at hmat
    linarith only [hRr,H₁,H₂,hmat]) hΛ
  exact (add_le_add (hsl r) hsum).trans (by nlinarith only [H₃])

end ChaosF.Proofs
