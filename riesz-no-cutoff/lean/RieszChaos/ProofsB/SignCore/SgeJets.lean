module

public import RieszChaos.ProofsB.SignCore.SgqDefs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Data.Fin.Tuple.Basic

/-! # From directional estimates to the recursive attached-function class -/
@[expose] public section

namespace RieszChaos.ProofsB

open scoped ContDiff

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def SgeJets (U : P → Set (ι × κ → ℝ)) (W : P → Finset ι → (ι × κ → ℝ) → ℝ)
    (b : P → ℝ) (M : ℕ) (E : Finset ι) (g : P → (ι × κ → ℝ) → ℝ) : Prop :=
  (∀ p, ContDiffOn ℝ ∞ (g p) (U p)) ∧
  ∀ m ≤ M, ∀ c : Fin m → ι × κ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ p, ∀ x ∈ U p,
    |iteratedFDeriv ℝ m (g p) x (fun i => Pi.single (c i) 1)| ≤
      C * b p * W p (E ∪ Finset.univ.image (fun i => (c i).1)) x

theorem sge_pd_iterated {g : (ι × κ → ℝ) → ℝ} {x : ι × κ → ℝ}
    (hg : ContDiffAt ℝ ∞ g x) (d : ι × κ) {m : ℕ} (c : Fin m → ι × κ) :
    iteratedFDeriv ℝ m (sgqPd d g) x (fun i => Pi.single (c i) 1) =
    iteratedFDeriv ℝ (m+1) g x (fun i => Pi.single ((Fin.snoc c d : Fin (m+1) → ι × κ) i) 1) := by
  let L : ((ι × κ → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply (𝕜 := ℝ) (E' := ι × κ → ℝ) (Fₗ' := ℝ) (Pi.single d 1)
  have hd := hg.fderiv_right (m := ∞) (by simp)
  change iteratedFDeriv ℝ m (L ∘ fderiv ℝ g) x _ = _
  rw [L.iteratedFDeriv_comp_left hd (by simp), iteratedFDeriv_succ_apply_right]
  have hi : Fin.init (fun i => (Pi.single ((Fin.snoc c d : Fin (m+1) → ι × κ) i)
      (1:ℝ) : ι × κ → ℝ)) = (fun i => Pi.single (c i) 1) := by
    funext i
    simp [Fin.init]
  rw [hi, Fin.snoc_last]
  rfl

variable {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}
  {b : P → ℝ} {M : ℕ} {E : Finset ι} {g : P → (ι × κ → ℝ) → ℝ}

theorem sge_jets_pd (ho : ∀ p, IsOpen (U p))
    (h : SgeJets U W b (M+1) E g) (d : ι × κ) :
    SgeJets U W b M (insert d.1 E) (fun p => sgqPd d (g p)) := by
  constructor
  · intro p
    let L : ((ι × κ → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply (𝕜 := ℝ) (E' := ι × κ → ℝ) (Fₗ' := ℝ) (Pi.single d 1)
    exact L.contDiff.comp_contDiffOn ((contDiffOn_infty_iff_fderiv_of_isOpen (ho p)).mp (h.1 p)).2
  · intro m hm c
    let c' : Fin (m+1) → ι × κ := Fin.snoc c d
    obtain ⟨C,hC,hb⟩ := h.2 (m+1) (Nat.succ_le_succ hm) c'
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

theorem sge_jets_cl (ho : ∀ p, IsOpen (U p))
    (h : SgeJets U W b M E g) : SgqCl U W b M E g := by
  have hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, |g p x| ≤ C * b p * W p E x := by
    obtain ⟨C,hC,hb⟩ := h.2 0 (Nat.zero_le _) Fin.elim0
    exact ⟨C,hC,fun p x hx => by simpa using hb p x hx⟩
  induction M generalizing E g with
  | zero => exact ⟨h.1,hb⟩
  | succ m ih =>
    refine ⟨⟨h.1,hb⟩,fun c => ?_⟩
    apply ih (sge_jets_pd ho h c)
    obtain ⟨C,hC,hc⟩ := (sge_jets_pd ho h c).2 0 (Nat.zero_le _) Fin.elim0
    exact ⟨C,hC,fun p x hx => by simpa using hc p x hx⟩

#print axioms sge_pd_iterated
#print axioms sge_jets_pd
#print axioms sge_jets_cl

end RieszChaos.ProofsB
