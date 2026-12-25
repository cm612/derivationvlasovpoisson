module
public import ChaosF.Section5.Proofs.FutureMatrixTupleTest

@[expose] public section
namespace ChaosF.Proofs
open Set Finset

/-- The adaptive weighted tuple budget returned by the disjoint tuple
test. The term weights can depend on the entire sampled array. -/
def FutureTupleBudget {ι : Type*} [Fintype ι] {N : ℕ}
    (support : ι→Finset (Fin N)) (v : ι→ℝ) (m : ℝ) (n d : ℕ) : Prop :=
  ∀ w : ι→ℝ,(∀ a,0≤w a ∧ w a≤1) → ∀ J : ℝ,0≤J →
    (∀ i,∑ a∈univ.filter (fun a=>i∈support a),w a*v a≤J) →
    ∑ a,w a*v a≤2*Real.exp 1*m+2*(n:ℝ)*d*J

theorem future_tuple_budget_subset {ι : Type*} [Fintype ι] {N : ℕ}
    (support : ι→Finset (Fin N)) (v : ι→ℝ) (m : ℝ) (n d : ℕ)
    (h : FutureTupleBudget support v m n d)
    (A : Finset ι) (J : ℝ) (hJ : 0≤J)
    (hrow : ∀ i,∑ a∈A.filter (fun a=>i∈support a),v a≤J) :
    ∑ a∈A,v a≤2*Real.exp 1*m+2*(n:ℝ)*d*J := by
  classical
  let w : ι→ℝ := fun a=>if a∈A then 1 else 0
  have hw (a : ι) : 0≤w a ∧ w a≤1 := by unfold w; split <;> norm_num
  have he (i : Fin N) : (∑ a∈univ.filter (fun a=>i∈support a),w a*v a)=
      ∑ a∈A.filter (fun a=>i∈support a),v a := by
    rw [sum_filter]
    calc
      _ = ∑ a : ι,if a∈A ∧ i∈support a then v a else 0 := by
        apply sum_congr rfl; intro a _
        by_cases ha : a∈A <;> by_cases hi : i∈support a <;> simp [w,ha,hi]
      _ = _ := by rw [← sum_filter]; congr 1; ext a; simp
  have hs : (∑ a,w a*v a)=∑ a∈A,v a := by
    calc
      _ = ∑ a : ι,if a∈A then v a else 0 := by apply sum_congr rfl; intro a _; by_cases ha : a∈A <;> simp [w,ha]
      _ = _ := by rw [← sum_filter]; simp
  rw [← hs]
  exact h w hw J hJ (fun i=>by rw [he]; exact hrow i)

/-- Omit target anchors of large-weight tuples; there is no need to
alter the frozen source list. The indicator budget controls the number
of omitted targets, and the weighted budget controls the surviving sum. -/
theorem future_tuple_omit {ι : Type*} [Fintype ι] {N : ℕ}
    (support : ι→Finset (Fin N)) (anchor : ι→Fin N)
    (A : Finset ι) (v flag : ι→ℝ) (L s mV mF : ℝ) (n d : ℕ)
    (hL : 0≤L) (hs : 0≤s) (hv : ∀ a,0≤v a)
    (hFlag : ∀ a,0≤flag a ∧ flag a≤1)
    (hBad : ∀ a∈A,s<v a → flag a=1)
    (hInc : ∀ i,((A.filter (fun a=>i∈support a)).card:ℝ)≤L)
    (hV : FutureTupleBudget support v mV n d) (hF : FutureTupleBudget support flag mF n d) :
    ∃ D : Finset (Fin N), (D.card:ℝ)≤2*Real.exp 1*mF+2*(n:ℝ)*d*L ∧
      (∀ a∈A,anchor a∉D → v a≤s) ∧
      ∀ A'⊆A,(∀ a∈A',anchor a∉D) → ∑ a∈A',v a≤2*Real.exp 1*mV+2*(n:ℝ)*d*(L*s) := by
  classical
  let Bad := A.filter (fun a=>s<v a)
  let D := Bad.image anchor
  have hBadA : Bad⊆A := filter_subset _ _
  have hflag (a : ι) (ha : a∈Bad) : flag a=1 := hBad a (mem_filter.mp ha).1 (mem_filter.mp ha).2
  have hInc' (W : Finset ι) (hW : W⊆A) (i : Fin N) :
      ((W.filter (fun a=>i∈support a)).card:ℝ)≤L :=
    (show ((W.filter (fun a=>i∈support a)).card:ℝ)≤(A.filter (fun a=>i∈support a)).card by
      exact_mod_cast Finset.card_le_card (filter_subset_filter _ hW)).trans (hInc i)
  have hFrow (i : Fin N) : ∑ a∈Bad.filter (fun a=>i∈support a),flag a≤L := by
    calc
      _ ≤ ∑ a∈Bad.filter (fun a=>i∈support a),(1:ℝ) := sum_le_sum fun a _=>(hFlag a).2
      _ = _ := by simp
      _ ≤ _ := hInc' Bad hBadA i
  have hsum := future_tuple_budget_subset support flag mF n d hF Bad L hL hFrow
  have he : (∑ a∈Bad,flag a)=(Bad.card:ℝ) := by
    calc
      _ = ∑ a∈Bad,(1:ℝ) := sum_congr rfl hflag
      _ = _ := by simp
  rw [he] at hsum
  have hgood (a : ι) (ha : a∈A) (haD : anchor a∉D) : v a≤s := by
    by_contra! hh
    exact haD (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hh⟩,rfl⟩)
  refine ⟨D,(by exact_mod_cast card_image_le : (D.card:ℝ)≤Bad.card).trans hsum,hgood,?_⟩
  intro A' hA' hno
  apply future_tuple_budget_subset support v mV n d hV A' (L*s) (mul_nonneg hL hs)
  intro i
  calc
    _ ≤ ∑ a∈A'.filter (fun a=>i∈support a),s := sum_le_sum fun a ha=>
      hgood a (hA' (mem_filter.mp ha).1) (hno a (mem_filter.mp ha).1)
    _ = ((A'.filter (fun a=>i∈support a)).card:ℝ)*s := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hInc' A' hA' i) hs
end ChaosF.Proofs
