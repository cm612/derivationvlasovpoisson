module

public import RieszChaos.ProofsB.SignCore.Sgq3B
public import RieszChaos.ProofsB.SignCore.Sgq2

/-! # Q3 pieces (prefix `sgq3c_`): classes of the summands of the cancellation sum. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}
variable {β : P → ℝ} {A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ}
variable {l : P → (ι × κ → ℝ) → ℝ} {M : ℕ}

/-- A summand `B_{ij} ∂_b A_{ji} B_{be}` of the cancellation sum is good as soon as one of
its blocks `k` differs from the block `f` of the column. -/
theorem sgq3c_tgood (w : SgqWeight U W) (d : SgqData M U W β A l) {m : ℕ} (hm : m + 1 ≤ M)
    {f : ι} (e0 : κ) (b i j : ι × κ) (k : ι) (hk : k = b.1 ∨ k = i.1 ∨ k = j.1) (hkf : k ≠ f) :
    SgqGood β U W f m
      (fun p x => (A p x)⁻¹ i j * sgqPd b (fun y => A p y j i) x * (A p x)⁻¹ b (f, e0)) := by
  have hm' : m ≤ M := by omega
  have hB1 := sgq_inv w d m hm' i j
  have hD : SgqCl U W (fun _ => 1) m (insert b.1 {j.1, i.1})
      (fun p x => sgqPd b (fun y => A p y j i) x) := (d.entry (m + 1) hm j i).2 b
  have P1 := sgq_mul w (b₁ := fun _ => 1) (b₂ := fun _ => 1) (fun _ => zero_le_one)
    (fun _ => zero_le_one) (E₁ := {i.1, j.1}) (E₂ := insert b.1 {j.1, i.1}) ⟨i.1, by simp⟩
    hB1 hD
  have hB2 := sgq_inv w d m hm' b (f, e0)
  have P2 := sgq_mul w (b₁ := fun p => (fun _ : P => (1 : ℝ)) p * (fun _ : P => (1 : ℝ)) p)
    (b₂ := fun _ => 1) (fun p => by norm_num) (fun _ => zero_le_one)
    (E₁ := {i.1, j.1} ∪ insert b.1 {j.1, i.1}) (E₂ := {b.1, f}) ⟨b.1, by simp⟩ P1 hB2
  refine sgq3a_good_of_one w (f := f) (k := k) (by simp) ?_ hkf
    (fun p => by norm_num) (fun p => by norm_num) P2
  rcases hk with rfl | rfl | rfl <;> simp

/-- The row `∑_{k ≠ f} ∑_c A_{(f,a),(k,c)} (A⁻¹)_{(k,c),(f,j)}` of the coupling is good. -/
theorem sgq3c_zf (w : SgqWeight U W) (d : SgqData M U W β A l) {m : ℕ} (hm : m ≤ M)
    {f : ι} (a j : κ) :
    SgqGood β U W f m
      (fun p x => ∑ k ∈ Finset.univ.erase f, ∑ c,
        A p x (f, a) (k, c) * (A p x)⁻¹ (k, c) (f, j)) := by
  refine sgq3a_good_sum w (g := fun k p x => ∑ c,
      A p x (f, a) (k, c) * (A p x)⁻¹ (k, c) (f, j)) (fun k hk => ?_)
  have hkf : k ≠ f := Finset.ne_of_mem_erase hk
  refine sgq3a_good_sum w (g := fun c p x =>
      A p x (f, a) (k, c) * (A p x)⁻¹ (k, c) (f, j)) (fun c _ => ?_)
  have E1 : SgqCl U W (fun _ => 1) m {f, k} (fun p x => A p x (f, a) (k, c)) :=
    d.entry m hm (f, a) (k, c)
  have E2 : SgqCl U W (fun _ => 1) m {k, f} (fun p x => (A p x)⁻¹ (k, c) (f, j)) :=
    sgq_inv w d m hm (k, c) (f, j)
  have P := sgq_mul w (b₁ := fun _ => 1) (b₂ := fun _ => 1) (fun _ => zero_le_one)
    (fun _ => zero_le_one) (E₁ := {f, k}) (E₂ := {k, f}) ⟨k, by simp⟩ E1 E2
  exact sgq3a_good_of_one w (f := f) (k := k) (by simp) (by simp) hkf
    (fun p => by norm_num) (fun p => by norm_num) P

/-- The inverse of the block is a class of weight one on `{f}`. -/
theorem sgq3c_dm (w : SgqWeight U W) (d : SgqData M U W β A l) {m : ℕ} (hm : m ≤ M)
    {f : ι} (a b : κ) :
    SgqCl U W (fun _ => 1) m {f} (fun p x => (sgqDiag (A p x) f)⁻¹ a b) := by
  have hent : ∀ m' ≤ M, ∀ a' b', SgqCl U W (fun _ => 1) m' {f}
      (fun p x => sgqDiag (A p x) f a' b') := by
    intro m' hm' a' b'
    have h := d.entry m' hm' (f, a') (f, b')
    rw [show ({(f, a').1, (f, b').1} : Finset ι) = {f} by simp] at h
    exact h
  obtain ⟨C, hC0, hC⟩ := d.inv_diag
  exact sgq3b_blk w (K := M) (M := fun p x => sgqDiag (A p x) f) hent
    (fun p x hx => d.det_diag p x hx f) hC0 (fun p x hx a' b' => hC p x hx f a' b') m hm a b

/-- The coupling sum `P_{ab} = ∑_{a'} Dm_{aa'} Z_{a'b}` is good. -/
theorem sgq3c_P (w : SgqWeight U W) (d : SgqData M U W β A l) {m : ℕ} (hm : m ≤ M)
    {f : ι} (a j : κ) :
    SgqGood β U W f m
      (fun p x => ∑ a', (sgqDiag (A p x) f)⁻¹ a a' * ∑ k ∈ Finset.univ.erase f, ∑ c,
        A p x (f, a') (k, c) * (A p x)⁻¹ (k, c) (f, j)) := by
  refine sgq3a_good_sum w (g := fun a' p x => (sgqDiag (A p x) f)⁻¹ a a' *
      ∑ k ∈ Finset.univ.erase f, ∑ c, A p x (f, a') (k, c) * (A p x)⁻¹ (k, c) (f, j))
    (fun a' _ => ?_)
  exact sgq3a_good_mul_cls w (S := {f}) (b := fun _ => 1) (Finset.mem_singleton_self f)
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun p => (d.beta p).1) (fun p => (d.beta p).2)
    (sgq3c_dm w d hm a a') (sgq3c_zf w d hm a' j)

end RieszChaos.ProofsB
