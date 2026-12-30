module

public import RieszChaos.Setting.Prelude

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

variable {ι : Type*} {N : ℕ} (p : ι → ℝ) (B : ι → Finset (Fin N))

noncomputable def cut_incident (A : Finset ι) (i : Fin N) :=
  ∑ e ∈ A, if i ∈ B e then |p e| else 0

noncomputable def cut_J (A : Finset ι) := ∑ i, (cut_incident p B A i)^2

noncomputable def cut_neighbours (A : Finset ι) (a : ι) :=
  ∑ e ∈ A, if Disjoint (B a) (B e) then 0 else |p e|

theorem cut_incident_le (A : Finset ι) (i : Fin N) :
    cut_incident p B A i ≤ Real.sqrt (cut_J p B A) := by
  have h : (cut_incident p B A i)^2 ≤ cut_J p B A :=
    single_le_sum (f := fun j => (cut_incident p B A j)^2) (fun j _ => sq_nonneg _)
      (mem_univ i)
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt h))

theorem cut_neighbours_charge (A : Finset ι) (a : ι) :
    cut_neighbours p B A a ≤ ∑ i ∈ B a, cut_incident p B A i := by
  unfold cut_incident cut_neighbours
  rw [sum_comm (s := B a)]
  refine sum_le_sum fun e _ => ?_
  have h (i : Fin N) (_ : i ∈ B a) : 0 ≤ if i ∈ B e then |p e| else 0 := by
    split <;> positivity
  split
  · exact sum_nonneg h
  next hd =>
    obtain ⟨i,ha,he⟩ := not_disjoint_iff.mp hd
    simpa only [ite_eq_left he] using single_le_sum h ha

theorem cut_neighbours_le (hB : ∀ a, (B a).card ≤ 3) (A : Finset ι) (a : ι) :
    cut_neighbours p B A a ≤ 3 * Real.sqrt (cut_J p B A) := by
  refine (cut_neighbours_charge p B A a).trans ?_
  calc
    _ ≤ ∑ _i ∈ B a, Real.sqrt (cut_J p B A) :=
      sum_le_sum fun i _ => cut_incident_le p B A i
    _ = ((B a).card : ℝ) * Real.sqrt (cut_J p B A) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hB a) (Real.sqrt_nonneg _)

/-- A collision of two blocks can be charged to a shared label. -/
theorem cut_pair_charge (A : Finset ι) :
    ∑ a ∈ A, |p a| * cut_neighbours p B A a ≤ cut_J p B A := by
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (cut_neighbours_charge p B A a)
    (abs_nonneg _)).trans ?_
  have h (a : ι) : ∑ i ∈ B a, cut_incident p B A i =
      ∑ i, if i ∈ B a then cut_incident p B A i else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [h, mul_sum]
  rw [sum_comm]
  unfold cut_J
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [sq]
  conv_rhs => lhs; unfold cut_incident
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  split <;> simp_all

end RieszChaos.ProofsB
