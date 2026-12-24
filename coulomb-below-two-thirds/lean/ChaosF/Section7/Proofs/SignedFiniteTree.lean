module

public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.S7

/-- The deterministic incidence calculation: sum a finite tree with its
root label fixed, allowing all labels and bounding each leaf by its row
sum. Restricting to injective assignments can only decrease the sum. -/
theorem signed_finite_tree_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (parent : Fin m → Fin (m+1)) (hparent : ∀ i, (parent i).val < i.val+1)
    (f : Fin m → ι → ι → ℝ) (hf : ∀ i x y, 0 ≤ f i x y)
    (B : Fin m → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hrow : ∀ i x, ∑ y, f i x y ≤ B i) (x : ι) :
    (∑ Z : Fin (m+1) → ι, if Z 0 = x then ∏ i : Fin m, f i (Z (parent i)) (Z i.succ) else 0) ≤
      ∏ i, B i := by
  classical
  induction m with
  | zero =>
    have hu : ∀ Z : Fin 1 → ι, Z 0 = x ↔ Z = fun _ => x := by
      intro Z
      constructor
      · intro h
        funext j
        have : j = 0 := Subsingleton.elim _ _
        simpa only [this] using h
      · rintro rfl
        rfl
    simp [hu]
  | succ m ih =>
    let p : Fin m → Fin (m+1) := fun i =>
      ⟨(parent i.castSucc).val,by have h := hparent i.castSucc; have hi := i.isLt; simp at h; omega⟩
    let j : Fin (m+1) := ⟨(parent (Fin.last m)).val,by simpa using hparent (Fin.last m)⟩
    have hp (i : Fin m) : (p i).castSucc = parent i.castSucc := Fin.ext rfl
    have hj : j.castSucc = parent (Fin.last m) := Fin.ext rfl
    let e := (Fin.last (m+1)).insertNthEquiv (fun _ : Fin (m+2) => ι)
    let W := fun Z : Fin (m+1) → ι =>
      if Z 0 = x then ∏ i : Fin m, f i.castSucc (Z (p i)) (Z i.succ) else 0
    let U := fun Z : Fin (m+2) → ι =>
      if Z 0 = x then ∏ i : Fin (m+1), f i (Z (parent i)) (Z i.succ) else 0
    have hcast (i : Fin (m+1)) (z : ι) (Z : Fin (m+1) → ι) :
        e (z,Z) i.castSucc = Z i := by
      change Fin.insertNth (α:=fun _ : Fin (m+2)=>ι) (Fin.last (m+1)) z Z i.castSucc = Z i
      rw [←Fin.succAbove_last_apply,Fin.insertNth_apply_succAbove]
    have hlast (z : ι) (Z : Fin (m+1) → ι) : e (z,Z) (Fin.last (m+1)) = z := by
      change Fin.insertNth (α:=fun _ : Fin (m+2)=>ι) (Fin.last (m+1)) z Z (Fin.last (m+1)) = z
      exact Fin.insertNth_apply_same _ _ _
    have he (z : ι) (Z : Fin (m+1) → ι) : U (e (z,Z)) = W Z * f (Fin.last m) (Z j) z := by
      unfold U W
      rw [show (0 : Fin (m+2)) = (0 : Fin (m+1)).castSucc from rfl,hcast]
      split_ifs <;> try simp
      rw [Fin.prod_univ_castSucc,←hj,show (Fin.last m).succ = Fin.last (m+1) from rfl,hcast,hlast]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [←hp,hcast,show i.castSucc.succ=i.succ.castSucc from rfl,hcast]
    have hW (Z) : 0 ≤ W Z := by
      unfold W
      split_ifs
      · exact Finset.prod_nonneg fun i _ => hf _ _ _
      · exact le_rfl
    change ∑ Z, U Z ≤ _
    calc
      _ = ∑ p₀ : ι × (Fin (m+1) → ι), U (e p₀) :=
        (Fintype.sum_equiv e (U ∘ e) U (fun _ => rfl)).symm
      _ = ∑ Z : Fin (m+1) → ι, W Z * ∑ z, f (Fin.last m) (Z j) z := by
        rw [Fintype.sum_prod_type,Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro Z _
        simp_rw [he,Finset.mul_sum]
      _ ≤ ∑ Z : Fin (m+1) → ι, W Z * B (Fin.last m) :=
        Finset.sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left (hrow _ _) (hW Z)
      _ = (∑ Z, W Z) * B (Fin.last m) := (Finset.sum_mul ..).symm
      _ ≤ (∏ i : Fin m, B i.castSucc) * B (Fin.last m) :=
        mul_le_mul_of_nonneg_right (ih p (fun i => hparent i.castSucc) (fun i => f i.castSucc)
          (fun i => hf i.castSucc) (fun i => B i.castSucc) (fun i => hB i.castSucc)
          (fun i => hrow i.castSucc)) (hB _)
      _ = _ := (Fin.prod_univ_castSucc _).symm

end ChaosF.S7
