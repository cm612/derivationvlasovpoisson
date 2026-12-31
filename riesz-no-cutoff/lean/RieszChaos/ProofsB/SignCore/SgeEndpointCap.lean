module

public import RieszChaos.ProofsB.SignCore.SgeDataDirect
public import RieszChaos.ProofsB.SignCore.SgeLogCap

/-! # Endpoint estimates needed for the diagonal and off-diagonal terms -/
@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

variable {ι κ P : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def SgeEndpointCap (U : P → Set (ι × κ → ℝ))
    (W : P → Finset ι → (ι × κ → ℝ) → ℝ)
    (Y : P → (ι × κ → ℝ) → ι × κ → ℝ)
    (g : P → ℝ) (J : ℕ) (B : ℝ) : Prop :=
  ∀ p, ∀ x ∈ U p, ∀ i : ι × κ, ∀ j, 1 ≤ j → j ≤ J → ∀ a : Fin j → ι × κ,
    |iteratedFDeriv ℝ j (fun y => Y p y i) x (fun t => Pi.single (a t) 1)| ≤
      B * (if ∀ t, (a t).1 = i.1 then 1 else g p) *
        W p (insert i.1 (Finset.univ.image fun t => (a t).1)) x

variable {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}
  {Y : P → (ι × κ → ℝ) → ι × κ → ℝ} {g : P → ℝ} {J : ℕ} {B : ℝ}

theorem SgeEndpointCap.base (h : SgeEndpointCap U W Y g J B)
    (w : SgqWeight U W) (hg : ∀ p, g p ≤ 1) (hB : 0 ≤ B)
    (p : P) (x) (hx : x ∈ U p) (i : ι × κ) (j : ℕ) (hj : 1 ≤ j) (hle : j ≤ J)
    (a : Fin j → ι × κ) :
    |iteratedFDeriv ℝ j (fun y => Y p y i) x (fun t => Pi.single (a t) 1)| ≤
      B * W p (insert i.1 (Finset.univ.image fun t => (a t).1)) x := by
  apply (h p x hx i j hj hle a).trans
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB (by split <;> simp [hg]))
    (w.nonneg _ _ _)

theorem SgeEndpointCap.jets (h : SgeEndpointCap U W Y g J B)
    (w : SgqWeight U W) (hg : ∀ p, g p ≤ 1) (hB : 0 ≤ B)
    (hy : ∀ p, ContDiffOn ℝ ∞ (Y p) (U p)) {M : ℕ} (hM : M ≤ J) (i : ι × κ) :
    SgePositiveJets U W (fun _ => 1) M {i.1} (fun p x => Y p x i) := by
  refine ⟨fun p => contDiffOn_pi.mp (hy p) i, fun j hj hj' a => ⟨B,hB,fun p x hx => ?_⟩⟩
  rw [mul_one, Finset.singleton_union]
  exact h.base w hg hB p x hx i j hj' (hj.trans hM) a

theorem SgeEndpointCap.off (h : SgeEndpointCap U W Y g J B) (hJ : 1 ≤ J)
    (p : P) (x) (hx : x ∈ U p) (i j : ι × κ) (hij : i.1 ≠ j.1) :
    |sgeJac (Y p) x i j| ≤ B * g p * W p {i.1,j.1} x := by
  have ht := h p x hx i 1 le_rfl hJ (fun _ => j)
  simpa [sgeJac, sgqPd, iteratedFDeriv_one_apply, Ne.symm hij] using ht

theorem SgeEndpointCap.entry (h : SgeEndpointCap U W Y g J B)
    (w : SgqWeight U W) (hg : ∀ p, g p ≤ 1) (hB : 0 ≤ B)
    (hy : ∀ p, ContDiffOn ℝ ∞ (Y p) (U p)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m, m + 1 ≤ J → ∀ a : Fin m → ι × κ,
      ∀ p, ∀ x ∈ U p, ∀ i j,
        |iteratedFDeriv ℝ m (fun y => sgeJac (Y p) y i j) x
           (fun u => Pi.single (a u) 1)| ≤ K := by
  obtain ⟨C,hC,hm⟩ := w.mono
  refine ⟨B*C,mul_nonneg hB hC,?_⟩
  intro m hle a p x hx i j
  change |iteratedFDeriv ℝ m (sgqPd j (fun y => Y p y i)) x _| ≤ _
  rw [sge_pd_iterated ((contDiffOn_pi.mp (hy p) i).contDiffAt ((w.isOpen p).mem_nhds hx))]
  apply (h.base w hg hB p x hx i (m+1) (by omega) hle (Fin.snoc a j)).trans
  apply mul_le_mul_of_nonneg_left _ hB
  have ht (F : Finset ι) := hm p x hx {i.1} (insert i.1 F) (by simp) (by simp)
  simpa only [w.one p i.1 x hx, mul_one] using ht
    (Finset.univ.image fun t => ((Fin.snoc a j : Fin (m+1) → ι × κ) t).1)

#print axioms SgeEndpointCap.base
#print axioms SgeEndpointCap.jets
#print axioms SgeEndpointCap.off
#print axioms SgeEndpointCap.entry
end RieszChaos.ProofsB
