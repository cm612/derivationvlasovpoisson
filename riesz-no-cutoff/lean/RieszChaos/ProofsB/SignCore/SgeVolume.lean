module

public import RieszChaos.ProofsB.SignCore.SgeJac
public import RieszChaos.ProofsB.SignCore.SgeLogDet
public import RieszChaos.ProofsB.SignCore.SgeInverse

/-! # Sufficient analytic estimates for the block change of variables -/
@[expose] public section

namespace RieszChaos.ProofsB

open scoped ContDiff

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}
  {b : P → ℝ} {M : ℕ} {E : Finset ι} {g : P → (ι × κ → ℝ) → ℝ}

theorem sge_cl_of_le (ho : ∀ p, IsOpen (U p))
    (h : SgeJets U W b M E g) {m : ℕ} (hm : m ≤ M) : SgqCl U W b m E g :=
  sge_jets_cl ho ⟨h.1, fun j hj => h.2 j (hj.trans hm)⟩

theorem sge_cl_value (h : SgqCl U W b M E g) :
    ∀ p, ContDiffOn ℝ ∞ (g p) (U p) := by
  cases M <;> rw [SgqCl] at h
  · exact h.1
  · exact h.1.1

theorem sge_volume_class (ho : ∀ p, IsOpen (U p))
    {A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ}
    (ha : ∀ i j p, ContDiffOn ℝ ∞ (fun y => A p y i j) (U p))
    (hd : ∀ p, ∀ x ∈ U p, ∀ e, IsUnit (sgqDiag (A p x) e).det)
    (e : ι) (a : κ)
    (h : SgeJets U W b (M+1) {e} (fun p x => Real.log (sgqDiag (A p x) e).det)) :
    ∀ m ≤ M, SgqCl U W b m {e} (fun p x =>
      ∑ i, ∑ j, (sgqDiag (A p x) e)⁻¹ i j * sgqPd (e,a) (fun y => A p y (e,j) (e,i)) x) := by
  intro m hm
  have hc := sge_cl_of_le ho (sge_jets_pd ho h (e,a)) hm
  simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self e)] at hc
  refine sge_cl_congr ho hc ?_
  intro p x hx
  exact (sge_pd_logdet (A := fun y => sgqDiag (A p y) e)
    (fun i j => ((ha (e,i) (e,j) p).contDiffAt ((ho p).mem_nhds hx)).differentiableAt
      (by simp)) (hd p x hx e).ne_zero
    (((h.1 p).contDiffAt ((ho p).mem_nhds hx)).differentiableAt (by simp)) (e,a)).symm

#print axioms sge_cl_of_le
#print axioms sge_cl_value
#print axioms sge_volume_class

end RieszChaos.ProofsB
