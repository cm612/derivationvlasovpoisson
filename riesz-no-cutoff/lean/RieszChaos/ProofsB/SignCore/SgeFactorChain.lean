module

public import RieszChaos.ProofsB.SignCore.SgeStepUpdate
public import RieszChaos.ProofsB.SignCore.SgeJets

/-! # Composition of a symbol with a graph-controlled endpoint -/

@[expose] public section

open Set Finset Function

namespace RieszChaos.ProofsB

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}

private theorem sge_factor_weight_product {J : Type*} [DecidableEq J]
    (w : SgqWeight U W) {K : ℝ} (hK : 0 ≤ K)
    (hMul : ∀ p, ∀ x ∈ U p, ∀ E F, (E ∩ F).Nonempty →
      W p E x * W p F x ≤ K * W p (E ∪ F) x)
    {p : P} {x : ι × κ → ℝ} (hx : x ∈ U p)
    (e : ι) (s : Finset J) (A : J → Finset ι) :
    (∏ j ∈ s, W p (insert e (A j)) x) ≤ K^s.card * W p (insert e (s.biUnion A)) x := by
  induction s using Finset.induction_on with
  | empty => simp [w.one p e x hx]
  | insert j s hj ih =>
    rw [prod_insert hj, card_insert_of_notMem hj]
    have hUnion : (insert j s).biUnion A = A j ∪ s.biUnion A := Finset.biUnion_insert
    rw [hUnion]
    have hmeet : ((insert e (A j)) ∩ insert e (s.biUnion A)).Nonempty :=
      ⟨e, mem_inter.mpr ⟨mem_insert_self _ _, mem_insert_self _ _⟩⟩
    have heq : (insert e (A j)) ∪ insert e (s.biUnion A) = insert e (A j ∪ s.biUnion A) := by
      ext v
      simp
    calc
      _ ≤ W p (insert e (A j)) x * (K ^ s.card * W p (insert e (s.biUnion A)) x) :=
        mul_le_mul_of_nonneg_left ih (w.nonneg _ _ _)
      _ = K ^ s.card * (W p (insert e (A j)) x * W p (insert e (s.biUnion A)) x) := by ring
      _ ≤ _ := by
        rw [pow_succ, mul_assoc, ← heq]
        exact mul_le_mul_of_nonneg_left (hMul p x hx _ _ hmeet) (pow_nonneg hK _)

theorem sge_factor_comp_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (w : SgqWeight U W) (e : ι) {n : ℕ} (hn : 0 < n)
    {F : P → (ι × κ → ℝ) → X} {G : P → X → Y} {B : ℝ} (hB : 0 ≤ B)
    {β : P → ℝ} (hβ : ∀ p, 0 ≤ β p)
    (hF : ∀ p x, x ∈ U p → ContDiffAt ℝ n (F p) x)
    (hG : ∀ p x, x ∈ U p → ContDiffAt ℝ n (G p) (F p x))
    (hinner : ∀ m, 0 < m → m ≤ n → ∀ a : Fin m → ι × κ, ∀ p x, x ∈ U p →
      ‖iteratedFDeriv ℝ m (F p) x (fun i => Pi.single (a i) 1)‖ ≤
        B * W p (insert e (sgeDirLabels a)) x)
    (houter : ∀ m, 0 < m → m ≤ n → ∀ p x, x ∈ U p →
      ‖iteratedFDeriv ℝ m (G p) (F p x)‖ ≤ β p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Fin n → ι × κ, ∀ p x, x ∈ U p →
      ‖iteratedFDeriv ℝ n (G p ∘ F p) x (fun i => Pi.single (a i) 1)‖ ≤
        C * β p * W p (insert e (sgeDirLabels a)) x := by
  classical
  obtain ⟨K,hK,hMul⟩ := w.mul
  refine ⟨∑ c : OrderedFinpartition n, B^c.length * K^c.length,
    sum_nonneg (fun _ _ => by positivity), fun a p x hx => ?_⟩
  let v : Fin n → (ι × κ → ℝ) := fun i => Pi.single (a i) 1
  let A (c : OrderedFinpartition n) (j : Fin c.length) := sgeDirLabels (a ∘ c.emb j)
  have he := iteratedFDeriv_comp (i := n) (hG p x hx) (hF p x hx) le_rfl
  change ‖iteratedFDeriv ℝ n (G p ∘ F p) x v‖ ≤ _
  rw [he, FormalMultilinearSeries.taylorComp, _root_.sum_apply, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  have hp : (∏ j : Fin c.length, B * W p (insert e (A c j)) x) ≤
      B ^ c.length * (K ^ c.length * W p (insert e (sgeDirLabels a)) x) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB _)
    have h := sge_factor_weight_product w hK hMul hx e (univ : Finset (Fin c.length)) (A c)
    rw [card_univ, Fintype.card_fin, sge_partition_labels c a] at h
    exact h
  have hd := ContinuousMultilinearMap.le_opNorm_mul_prod_of_le
    (iteratedFDeriv ℝ c.length (G p) (F p x))
    (fun j => hinner (c.partSize j) (c.partSize_pos j) (c.partSize_le j) (a ∘ c.emb j) p x hx)
  refine hd.trans ?_
  calc
    _ ≤ β p * (B ^ c.length * (K ^ c.length * W p (insert e (sgeDirLabels a)) x)) :=
      mul_le_mul (houter c.length (c.length_pos hn) c.length_le p x hx) hp
        (prod_nonneg fun j _ => mul_nonneg hB (w.nonneg _ _ _)) (hβ p)
    _ = _ := by ring

#print axioms sge_factor_weight_product
#print axioms sge_factor_comp_bound

end RieszChaos.ProofsB
