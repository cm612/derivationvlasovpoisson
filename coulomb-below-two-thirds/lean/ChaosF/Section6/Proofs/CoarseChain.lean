module
public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

theorem coarse_sum_cons {I : Type*} [Fintype I] {d : ℕ} (f : (Fin (d+1) → I) → ℝ) :
    ∑ t, f t = ∑ x : I, ∑ u : Fin d → I, f (Fin.cons x u) := by
  rw [←(Fin.consEquiv (fun _ : Fin (d+1) => I)).sum_comp f,Fintype.sum_prod_type]
  rfl

noncomputable def coarseChain {I : Type*} {d : ℕ} (K : Fin d → I → I → ℝ) (t : Fin (d+1) → I) : ℝ :=
  ∏ j : Fin d, K j (t j.castSucc) (t j.succ)

theorem coarseChain_cons {I : Type*} {d : ℕ} (K : Fin (d+1) → I → I → ℝ) (x : I) (u : Fin (d+1) → I) :
    coarseChain K (Fin.cons x u) = K 0 x (u 0) * coarseChain (fun j => K j.succ) u := by
  unfold coarseChain
  rw [Fin.prod_univ_succ]
  congr 1


theorem coarseChain_nonneg {I : Type*} {d : ℕ} (K : Fin d → I → I → ℝ)
    (hK : ∀ j x y, 0 ≤ K j x y) (t : Fin (d+1) → I) : 0 ≤ coarseChain K t :=
  prod_nonneg fun j _ => hK _ _ _

/-- Summing over all vertices but the fixed left endpoint of a chain. -/
theorem coarseChain_head {I : Type*} [Fintype I] {d : ℕ}
    (K : Fin d → I → I → ℝ) (B : Fin d → ℝ)
    (hK : ∀ j x y, 0 ≤ K j x y) (hB : ∀ j, 0 ≤ B j)
    (hr : ∀ j x, ∑ y, K j x y ≤ B j) (x : I) :
    ∑ u : Fin d → I, coarseChain K (Fin.cons x u) ≤ ∏ j, B j := by
  induction d generalizing x with
  | zero => simp [coarseChain]
  | succ d ih =>
    rw [coarse_sum_cons]
    simp_rw [coarseChain_cons,Fin.cons_zero,←mul_sum]
    calc
      _ ≤ ∑ y : I, K 0 x y * ∏ j : Fin d, B j.succ := sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (ih (fun j => K j.succ) (fun j => B j.succ) (fun j => hK j.succ)
          (fun j => hB j.succ) (fun j => hr j.succ) y) (hK _ _ _)
      _ = (∑ y : I, K 0 x y)*∏ j : Fin d, B j.succ := (sum_mul _ _ _).symm
      _ ≤ B 0*∏ j : Fin d, B j.succ := mul_le_mul_of_nonneg_right (hr 0 x) (prod_nonneg fun j _ => hB j.succ)
      _ = _ := (Fin.prod_univ_succ B).symm

/-- For a chain of nonnegative kernels with both row and column bounds,
the sum of the chain weights over tuples having a specified label in
any given position is bounded by the product of these bounds. -/
theorem coarseChain_fixed {I : Type*} [Fintype I] {d : ℕ}
    (K : Fin d → I → I → ℝ) (B : Fin d → ℝ)
    (hK : ∀ j x y, 0 ≤ K j x y) (hB : ∀ j, 0 ≤ B j)
    (hr : ∀ j x, ∑ y, K j x y ≤ B j) (hc : ∀ j y, ∑ x, K j x y ≤ B j)
    (i : I) (j : Fin (d+1)) :
    ∑ t : Fin (d+1) → I, (if t j=i then coarseChain K t else 0) ≤ ∏ k, B k := by
  induction d with
  | zero =>
    rw [coarse_sum_cons]
    have hj : j=0 := Fin.ext (by omega)
    subst j
    simp [coarseChain]
  | succ d ih =>
    cases j using Fin.cases with
    | zero =>
      rw [coarse_sum_cons]
      simp only [Fin.cons_zero]
      rw [sum_eq_single i]
      · simpa using coarseChain_head K B hK hB hr i
      · intro y _ hy
        simp [hy]
      · simp
    | succ j =>
      rw [coarse_sum_cons]
      simp_rw [Fin.cons_succ,coarseChain_cons]
      rw [sum_comm]
      calc
        _ ≤ ∑ u : Fin (d+1) → I, B 0*(if u j=i then coarseChain (fun k => K k.succ) u else 0) := by
          apply sum_le_sum
          intro u _
          by_cases hu : u j=i
          · simp only [if_pos hu,←sum_mul]
            exact mul_le_mul_of_nonneg_right (hc 0 (u 0)) (coarseChain_nonneg _ (fun k => hK k.succ) u)
          · simp [hu]
        _ = B 0*(∑ u : Fin (d+1) → I, if u j=i then coarseChain (fun k => K k.succ) u else 0) := (mul_sum _ _ _).symm
        _ ≤ B 0*∏ k : Fin d, B k.succ := mul_le_mul_of_nonneg_left
          (ih (fun k => K k.succ) (fun k => B k.succ) (fun k => hK k.succ) (fun k => hB k.succ)
            (fun k => hr k.succ) (fun k => hc k.succ) j) (hB 0)
        _ = _ := (Fin.prod_univ_succ B).symm

theorem coarseChain_incidence {I : Type*} [Fintype I] {d : ℕ}
    (K : Fin d → I → I → ℝ) (B : Fin d → ℝ)
    (hK : ∀ j x y, 0 ≤ K j x y) (hB : ∀ j, 0 ≤ B j)
    (hr : ∀ j x, ∑ y, K j x y ≤ B j) (hc : ∀ j y, ∑ x, K j x y ≤ B j)
    (i : I) :
    ∑ t ∈ univ.filter (fun t : Fin (d+1) → I => i ∈ univ.image t), coarseChain K t ≤ (d+1:ℝ)*∏ k, B k := by
  classical
  rw [sum_filter]
  calc
    _ ≤ ∑ t : Fin (d+1) → I, ∑ j : Fin (d+1), if t j=i then coarseChain K t else 0 := by
      apply sum_le_sum
      intro t _
      by_cases hi : i ∈ univ.image t
      · obtain ⟨j,_,hj⟩ := mem_image.mp hi
        rw [if_pos hi]
        have hh := single_le_sum (f := fun j : Fin (d+1) => if t j=i then coarseChain K t else 0)
          (fun j _ => by split_ifs; exact coarseChain_nonneg K hK t; exact le_rfl) (mem_univ j)
        simpa only [hj,eq_self,if_true] using hh
      · rw [if_neg hi]
        exact sum_nonneg fun j _ => by split_ifs; exact coarseChain_nonneg K hK t; exact le_rfl
    _ = ∑ j : Fin (d+1), ∑ t : Fin (d+1) → I, if t j=i then coarseChain K t else 0 := sum_comm
    _ ≤ ∑ _j : Fin (d+1), ∏ k, B k := sum_le_sum fun j _ => coarseChain_fixed K B hK hB hr hc i j
    _ = _ := by simp [nsmul_eq_mul]
end ChaosF.Proofs
