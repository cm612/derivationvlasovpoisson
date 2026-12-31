module

public import RieszChaos.ProofsB.SignCore.Sgq3C

/-! # Q3 all-block part (prefix `sgq3d_`): the Schur expansion of the summands whose three
blocks are all `f`. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}
variable {β : P → ℝ} {A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ}
variable {l : P → (ι × κ → ℝ) → ℝ} {M : ℕ}

/-- Algebra of the Schur expansion inside the block `f`. -/
theorem sgq3d_alg (A0 : Matrix (ι × κ) (ι × κ) ℝ) (f : ι) (hA : IsUnit A0.det)
    (hD : IsUnit (sgqDiag A0 f).det) (a e0 : κ) (g : κ → κ → ℝ) :
    ∑ i0, ∑ j0, A0⁻¹ (f, i0) (f, j0) * g j0 i0 * A0⁻¹ (f, a) (f, e0)
      = ((sgqDiag A0 f)⁻¹ a e0 - ∑ a', (sgqDiag A0 f)⁻¹ a a' * ∑ k ∈ Finset.univ.erase f,
            ∑ c, A0 (f, a') (k, c) * A0⁻¹ (k, c) (f, e0))
        * (∑ i0, ∑ j0, (sgqDiag A0 f)⁻¹ i0 j0 * g j0 i0
            - ∑ i0, ∑ j0, (∑ a', (sgqDiag A0 f)⁻¹ i0 a' * ∑ k ∈ Finset.univ.erase f,
                ∑ c, A0 (f, a') (k, c) * A0⁻¹ (k, c) (f, j0)) * g j0 i0) := by
  have hsub : ∀ F G : κ → κ → ℝ,
      ∑ i0, ∑ j0, (F i0 j0 - G i0 j0) * g j0 i0
        = ∑ i0, ∑ j0, F i0 j0 * g j0 i0 - ∑ i0, ∑ j0, G i0 j0 * g j0 i0 := by
    intro F G
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i0 _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j0 _ => by ring)
  simp only [sgq3b_schur A0 f hA hD]
  rw [← hsub (fun i0 j0 => (sgqDiag A0 f)⁻¹ i0 j0) (fun i0 j0 => ∑ a', (sgqDiag A0 f)⁻¹ i0 a' *
      ∑ k ∈ Finset.univ.erase f, ∑ c, A0 (f, a') (k, c) * A0⁻¹ (k, c) (f, j0))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i0 _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j0 _ => by ring)

/-- The all-block summands, summed over `i0 j0` and weighted by the column, are good. -/
theorem sgq3d_ff (w : SgqWeight U W) (d : SgqData M U W β A l) {m : ℕ} (hm : m + 1 ≤ M)
    {f : ι} (e0 a : κ) :
    SgqGood β U W f m (fun p x => ∑ i0, ∑ j0, (A p x)⁻¹ (f, i0) (f, j0)
      * sgqPd (f, a) (fun y => A p y (f, j0) (f, i0)) x * (A p x)⁻¹ (f, a) (f, e0)) := by
  have hm0 : m ≤ M := by omega
  have hβ0 : ∀ p, 0 ≤ β p := fun p => (d.beta p).1
  have hβ1 : ∀ p, β p ≤ 1 := fun p => (d.beta p).2
  have Vcl : SgqCl U W β m {f} (fun p x => ∑ i0, ∑ j0, (sgqDiag (A p x) f)⁻¹ i0 j0
      * sgqPd (f, a) (fun y => A p y (f, j0) (f, i0)) x) := d.volume m hm0 f a
  have Dma := sgq3c_dm (f := f) w d hm0 a e0
  have Gcl : ∀ i0 j0, SgqCl U W (fun _ => 1) m {f}
      (fun p x => sgqPd (f, a) (fun y => A p y (f, j0) (f, i0)) x) := by
    intro i0 j0
    have h := (d.entry (m + 1) hm (f, j0) (f, i0)).2 (f, a)
    simpa using h
  have Hgood : SgqGood β U W f m (fun p x => ∑ i0, ∑ j0,
      sgqPd (f, a) (fun y => A p y (f, j0) (f, i0)) x * ∑ a', (sgqDiag (A p x) f)⁻¹ i0 a' *
        ∑ k ∈ Finset.univ.erase f, ∑ c, A p x (f, a') (k, c) * (A p x)⁻¹ (k, c) (f, j0)) := by
    refine sgq3a_good_sum w (g := fun i0 p x => ∑ j0,
        sgqPd (f, a) (fun y => A p y (f, j0) (f, i0)) x * ∑ a', (sgqDiag (A p x) f)⁻¹ i0 a' *
          ∑ k ∈ Finset.univ.erase f, ∑ c, A p x (f, a') (k, c) * (A p x)⁻¹ (k, c) (f, j0))
      (fun i0 _ => ?_)
    refine sgq3a_good_sum w (g := fun j0 p x =>
        sgqPd (f, a) (fun y => A p y (f, j0) (f, i0)) x * ∑ a', (sgqDiag (A p x) f)⁻¹ i0 a' *
          ∑ k ∈ Finset.univ.erase f, ∑ c, A p x (f, a') (k, c) * (A p x)⁻¹ (k, c) (f, j0))
      (fun j0 _ => ?_)
    exact sgq3a_good_mul_cls w (S := {f}) (b := fun _ => 1) (Finset.mem_singleton_self f)
      (fun _ => zero_le_one) (fun _ => le_rfl) hβ0 hβ1 (Gcl i0 j0) (sgq3c_P (f := f) w d hm0 i0 j0)
  have Q1 : SgqGood β U W f m (fun p x => (sgqDiag (A p x) f)⁻¹ a e0 *
      ∑ i0, ∑ j0, (sgqDiag (A p x) f)⁻¹ i0 j0 * sgqPd (f, a) (fun y => A p y (f, j0) (f, i0)) x) :=
    sgq3a_good_of_two w (f := f) (E := {f} ∪ {f}) (Finset.mem_union_left _
        (Finset.mem_singleton_self f))
      (fun p => mul_nonneg zero_le_one (hβ0 p)) (fun p => by simpa using hβ1 p)
      (sgq_mul w (b₁ := fun _ => 1) (b₂ := β) (fun _ => zero_le_one) hβ0
        (E₁ := {f}) (E₂ := {f}) ⟨f, by simp⟩ Dma Vcl)
  have Q2 := sgq3a_good_mul_cls w (S := {f}) (b := fun _ => 1) (Finset.mem_singleton_self f)
    (fun _ => zero_le_one) (fun _ => le_rfl) hβ0 hβ1 Dma Hgood
  have Q3 := sgq3a_good_mul_cls w (S := {f}) (b := β) (Finset.mem_singleton_self f)
    hβ0 hβ1 hβ0 hβ1 Vcl (sgq3c_P (f := f) w d hm0 a e0)
  have Q4 := sgq3a_good_mul_good w hβ0 hβ1 (sgq3c_P (f := f) w d hm0 a e0) Hgood
  have C := sgq3a_good_add w (sgq3a_good_add w (sgq3a_good_add w Q1
      (sgq3a_good_const w (-1) Q2)) (sgq3a_good_const w (-1) Q3)) Q4
  refine sgq3a_good_congr C (fun p x hx => ?_)
  have hH : ∑ i0, ∑ j0, sgqPd (f, a) (fun y => A p y (f, j0) (f, i0)) x * ∑ a',
        (sgqDiag (A p x) f)⁻¹ i0 a' * ∑ k ∈ Finset.univ.erase f, ∑ c,
          A p x (f, a') (k, c) * (A p x)⁻¹ (k, c) (f, j0)
      = ∑ i0, ∑ j0, (∑ a', (sgqDiag (A p x) f)⁻¹ i0 a' * ∑ k ∈ Finset.univ.erase f, ∑ c,
          A p x (f, a') (k, c) * (A p x)⁻¹ (k, c) (f, j0))
          * sgqPd (f, a) (fun y => A p y (f, j0) (f, i0)) x :=
    Finset.sum_congr rfl (fun i0 _ => Finset.sum_congr rfl (fun j0 _ => mul_comm _ _))
  have hA : IsUnit (A p x).det := d.det p x hx
  have hD : IsUnit (sgqDiag (A p x) f).det := d.det_diag p x hx f
  have key := sgq3d_alg (A p x) f hA hD a e0
    (fun j0 i0 => sgqPd (f, a) (fun y => A p y (f, j0) (f, i0)) x)
  beta_reduce at key ⊢
  rw [key, hH]
  ring

end RieszChaos.ProofsB
