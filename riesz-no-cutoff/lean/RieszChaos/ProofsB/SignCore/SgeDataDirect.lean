module

public import RieszChaos.ProofsB.SignCore.SgeData
public import RieszChaos.ProofsB.SignCore.Sgq6

/-! # Endpoint bounds using only positive orders of differentiation -/
@[expose] public section

namespace RieszChaos.ProofsB

open scoped ContDiff

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def SgePositiveJets {P : Type*} (U : P → Set (ι × κ → ℝ)) (W : P → Finset ι → (ι × κ → ℝ) → ℝ)
    (b : P → ℝ) (M : ℕ) (E : Finset ι) (g : P → (ι × κ → ℝ) → ℝ) : Prop :=
  (∀ p, ContDiffOn ℝ ∞ (g p) (U p)) ∧
  ∀ m ≤ M, 1 ≤ m → ∀ c : Fin m → ι × κ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ p, ∀ x ∈ U p,
    |iteratedFDeriv ℝ m (g p) x (fun i => Pi.single (c i) 1)| ≤
      C * b p * W p (E ∪ Finset.univ.image (fun i => (c i).1)) x

variable {P : Type*} {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}
  {b : P → ℝ} {M : ℕ} {E : Finset ι} {g : P → (ι × κ → ℝ) → ℝ}

theorem sge_positive_jets_pd (ho : ∀ p, IsOpen (U p))
    (h : SgePositiveJets U W b (M+1) E g) (d : ι × κ) :
    SgeJets U W b M (insert d.1 E) (fun p => sgqPd d (g p)) := by
  constructor
  · intro p
    let L : ((ι × κ → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply (𝕜 := ℝ) (E' := ι × κ → ℝ) (Fₗ' := ℝ) (Pi.single d 1)
    exact L.contDiff.comp_contDiffOn ((contDiffOn_infty_iff_fderiv_of_isOpen (ho p)).mp (h.1 p)).2
  · intro m hm c
    let c' : Fin (m+1) → ι × κ := Fin.snoc c d
    obtain ⟨C,hC,hb⟩ := h.2 (m+1) (Nat.succ_le_succ hm) (by omega) c'
    refine ⟨C,hC,fun p x hx => ?_⟩
    have he : E ∪ Finset.univ.image (fun i => (c' i).1) =
        insert d.1 E ∪ Finset.univ.image (fun i => (c i).1) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and, Fin.exists_iff_castSucc, c', Fin.snoc_castSucc, Fin.snoc_last]
      tauto
    have hh := hb p x hx
    rw [he] at hh
    rw [sge_pd_iterated ((h.1 p).contDiffAt ((ho p).mem_nhds hx))]
    exact hh

/-- The threshold is independent of the family, its open sets and the particle count.
The index p can include the offsets and all frozen marks. -/
theorem sge_data_positive (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {K : ℝ} (hK : 0 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ {P : Type} {M : ℕ} {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}
      {β : P → ℝ} {Y : P → (ι × κ → ℝ) → (ι × κ → ℝ)} {l : P → (ι × κ → ℝ) → ℝ},
    SgqWeight U W →
    (∀ p, ∀ x ∈ U p, ∀ i j, 0 < W p {i,j} x) →
    (∀ p, ∀ x ∈ U p, ∀ i j k, W p {i,j} x * W p {j,k} x ≤ K * W p {i,k} x) →
    (∀ p, 0 ≤ β p ∧ β p ≤ 1) →
    (∀ p, ContDiffOn ℝ ∞ (Y p) (U p)) →
    (∀ i : ι × κ, SgePositiveJets U W (fun _ => 1) (M+1) {i.1} (fun p x => Y p x i)) →
    (∀ p, ∀ x ∈ U p, ∀ e, |(sgqDiag (sgeJac (Y p) x) e).det - 1| ≤ 1/2) →
    (∀ p, ∀ x ∈ U p, ∀ e a b, |sgqDiag (sgeJac (Y p) x) e a b| ≤ K) →
    (∀ p, ∀ x ∈ U p, ∀ i j : ι × κ, i.1 ≠ j.1 →
      |sgeJac (Y p) x i j| ≤ ε * W p {i.1,j.1} x) →
    (∀ e, SgeJets U W β (M+1) {e}
      (fun p x => Real.log (sgqDiag (sgeJac (Y p) x) e).det)) →
    (∀ p, ContDiffOn ℝ ∞ (l p) (U p)) →
    (∀ c : ι × κ, SgeJets U W β M {c.1} (fun p => sgqPd c (l p))) →
    SgqData M U W β (fun p => sgeJac (Y p)) l := by
  obtain ⟨ε,C,hε,hC,h⟩ := sge_inverse_threshold (ι := ι) (κ := κ) sgq_inverse_bound hK
  refine ⟨ε,hε,?_⟩
  intro P M U W β Y l w hp hm hb hy hj hd ha hoff hv hl hρ
  have hi p x hx := h (fun E => W p E x) (sgeJac (Y p) x) (fun E => w.nonneg p E x)
    (fun e => w.one p e x hx) (hp p x hx) (hm p x hx) (hd p x hx) (ha p x hx) (hoff p x hx)
  have hg (i j : ι × κ) := sge_positive_jets_pd w.isOpen (hj i) j
  refine ⟨hb,hl,?_,fun p x hx i j c => sge_jac_symm (w.isOpen p) (hy p) hx i j c,
    fun p x hx => (hi p x hx).1,⟨C,hC,fun p x hx => (hi p x hx).2.1⟩,
    fun p x hx => (hi p x hx).2.2.1,⟨C,hC,fun p x hx => (hi p x hx).2.2.2⟩,
    ?_,fun m hle c => sge_cl_of_le w.isOpen (hρ c) hle⟩
  · intro m hle i j
    rw [Finset.pair_comm]
    exact sge_cl_of_le w.isOpen (hg i j) hle
  · intro m hle e a
    exact sge_volume_class (A := fun p => sgeJac (Y p)) w.isOpen
      (fun i j => (hg i j).1) (fun p x hx => (hi p x hx).2.2.1) e a (hv e) m hle

#print axioms sge_positive_jets_pd
#print axioms sge_data_positive

end RieszChaos.ProofsB
