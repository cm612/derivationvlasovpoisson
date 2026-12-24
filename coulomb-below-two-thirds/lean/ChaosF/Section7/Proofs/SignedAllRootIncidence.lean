module

public import ChaosF.Section7.Proofs.SignedFiniteTree

@[expose] public section
namespace ChaosF.S7

/-- Incidence at any vertex of a tree. Adding a leaf costs its row cap
for existing vertices and its column cap when the added leaf is the
vertex held fixed. No rerooting or case analysis on a tree shape is
needed. -/
theorem signed_all_root_incidence {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (parent : Fin m → Fin (m+1)) (hparent : ∀ i, (parent i).val < i.val+1)
    (f : Fin m → ι → ι → ℝ) (hf : ∀ i x y, 0 ≤ f i x y)
    (B : Fin m → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hrow : ∀ i x, ∑ y, f i x y ≤ B i) (hcol : ∀ i y, ∑ x, f i x y ≤ B i)
    (k : Fin (m+1)) (x : ι) :
    (∑ Z : Fin (m+1) → ι, if Z k = x then ∏ i : Fin m, f i (Z (parent i)) (Z i.succ) else 0) ≤
      ∏ i, B i := by
  classical
  induction m generalizing x with
  | zero =>
    have hk : k = 0 := Fin.ext (by have := k.isLt; omega)
    simpa only [hk] using signed_finite_tree_sum parent hparent f hf B hB hrow x
  | succ m ih =>
    let p : Fin m → Fin (m+1) := fun i =>
      ⟨(parent i.castSucc).val,by have h := hparent i.castSucc; have hi := i.isLt; simp at h; omega⟩
    let j : Fin (m+1) := ⟨(parent (Fin.last m)).val,by simpa using hparent (Fin.last m)⟩
    have hp (i : Fin m) : (p i).castSucc = parent i.castSucc := Fin.ext rfl
    have hj : j.castSucc = parent (Fin.last m) := Fin.ext rfl
    let e := (Fin.last (m+1)).insertNthEquiv (fun _ : Fin (m+2) => ι)
    let W := fun Z : Fin (m+1) → ι => ∏ i : Fin m, f i.castSucc (Z (p i)) (Z i.succ)
    let U := fun Z : Fin (m+2) → ι => ∏ i : Fin (m+1), f i (Z (parent i)) (Z i.succ)
    let q := fun Z : Fin (m+2) → ι => if Z k=x then U Z else 0
    have hcast (i : Fin (m+1)) (z : ι) (Z : Fin (m+1) → ι) :
        e (z,Z) i.castSucc = Z i := by
      change Fin.insertNth (α:=fun _ : Fin (m+2)=>ι) (Fin.last (m+1)) z Z i.castSucc = Z i
      rw [←Fin.succAbove_last_apply,Fin.insertNth_apply_succAbove]
    have hlast (z : ι) (Z : Fin (m+1) → ι) : e (z,Z) (Fin.last (m+1)) = z := by
      change Fin.insertNth (α:=fun _ : Fin (m+2)=>ι) (Fin.last (m+1)) z Z (Fin.last (m+1)) = z
      exact Fin.insertNth_apply_same _ _ _
    have he (z : ι) (Z : Fin (m+1) → ι) : U (e (z,Z)) = W Z * f (Fin.last m) (Z j) z := by
      unfold U W
      rw [Fin.prod_univ_castSucc,←hj,show (Fin.last m).succ = Fin.last (m+1) from rfl,hcast,hlast]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [←hp,hcast,show i.castSucc.succ=i.succ.castSucc from rfl,hcast]
    have hW (Z) : 0 ≤ W Z := Finset.prod_nonneg fun i _ => hf _ _ _
    have hInd (l : Fin (m+1)) (y : ι) :
        ∑ Z : Fin (m+1) → ι, (if Z l=y then W Z else 0) ≤ ∏ i : Fin m, B i.castSucc :=
      ih p (fun i => hparent i.castSucc) (fun i => f i.castSucc)
        (fun i => hf i.castSucc) (fun i => B i.castSucc) (fun i => hB i.castSucc)
        (fun i => hrow i.castSucc) (fun i => hcol i.castSucc) l y
    change (∑ Z, q Z) ≤ _
    rw [←Fintype.sum_equiv e (q ∘ e) q (fun _ => rfl),Fintype.sum_prod_type]
    simp only [Function.comp_apply, q,he]
    refine Fin.lastCases ?_ (fun l => ?_) k
    · simp only [hlast]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      calc
        _ = ∑ y : ι, (∑ Z : Fin (m+1) → ι, if Z j=y then W Z else 0) * f (Fin.last m) y x := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro Z _
          simp_rw [ite_mul,zero_mul]
          simp [Finset.sum_ite_eq]
        _ ≤ ∑ y, (∏ i : Fin m, B i.castSucc) * f (Fin.last m) y x :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hInd j y) (hf _ _ _)
        _ = (∏ i : Fin m, B i.castSucc) * ∑ y, f (Fin.last m) y x :=
          (Finset.mul_sum ..).symm
        _ ≤ (∏ i : Fin m, B i.castSucc) * B (Fin.last m) :=
          mul_le_mul_of_nonneg_left (hcol _ _) (Finset.prod_nonneg fun i _ => hB _)
        _ = _ := (Fin.prod_univ_castSucc _).symm
    · simp only [hcast]
      rw [Finset.sum_comm]
      calc
        _ = ∑ Z : Fin (m+1) → ι, (if Z l=x then W Z else 0) * ∑ z, f (Fin.last m) (Z j) z := by
          apply Finset.sum_congr rfl
          intro Z _
          by_cases h : Z l=x <;> simp [h,Finset.mul_sum]
        _ ≤ ∑ Z : Fin (m+1) → ι, (if Z l=x then W Z else 0) * B (Fin.last m) :=
          Finset.sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left (hrow _ _) (by split_ifs <;> simp [hW])
        _ = (∑ Z, if Z l=x then W Z else 0)*B (Fin.last m) := (Finset.sum_mul ..).symm
        _ ≤ (∏ i : Fin m, B i.castSucc) * B (Fin.last m) :=
          mul_le_mul_of_nonneg_right (hInd l x) (hB _)
        _ = _ := (Fin.prod_univ_castSucc _).symm

end ChaosF.S7
