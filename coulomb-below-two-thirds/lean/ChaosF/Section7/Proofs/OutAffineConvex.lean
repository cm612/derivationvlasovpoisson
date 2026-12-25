module

public import ChaosF.Section7.Proofs.OutAffineChord
public import ChaosF.Section7.Proofs.OutAffineTop
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Order.Lattice

/-! # The chord bound for sums of the largest projections -/

@[expose] public section

namespace ChaosF.Proofs

open Filter Set
open scoped Topology

/-- Nonnegative acceleration on each maximizing subset suffices for a chord bound
on every sum of the same cardinality. -/
theorem out_affine_convex {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    (p p' p'' : Fin n → ℝ → ℝ) (hc : ∀ i, ContinuousOn (p i) (Icc a b))
    (hd : ∀ i, ∀ x ∈ Ioo a b, HasDerivAt (p i) (p' i x) x ∧
      HasDerivAt (p' i) (p'' i x) x)
    (hacc : ∀ x ∈ Ioo a b, ∀ A : Finset (Fin n), A.card = k →
      (∀ i ∈ A, ∀ j ∉ A, p j x ≤ p i x) → 0 ≤ ∑ i ∈ A, p'' i x)
    (l m : ℝ)
    (ha : ∀ A : Finset (Fin n), A.card = k → ∑ i ∈ A, p i a ≤ l * a + m)
    (hb : ∀ A : Finset (Fin n), A.card = k → ∑ i ∈ A, p i b ≤ l * b + m) :
    ∀ x ∈ Icc a b, ∀ A : Finset (Fin n), A.card = k → ∑ i ∈ A, p i x ≤ l * x + m := by
  classical
  let S := (Finset.univ : Finset (Fin n)).powersetCard k
  have hS : S.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hk)
  let Q := fun (A : Finset (Fin n)) t => ∑ i ∈ A, p i t
  let F := fun t => S.sup' hS (fun A => Q A t)
  have hF : ContinuousOn F (Icc a b) :=
    ContinuousOn.finset_sup'_apply hS (fun A _ => continuousOn_finsetSum A fun i _ => hc i)
  have hsubset (A : Finset (Fin n)) : A ∈ S ↔ A.card = k := by
    simp [S]
  have hle (A : Finset (Fin n)) (hA : A.card = k) (t : ℝ) : Q A t ≤ F t :=
    Finset.le_sup' (fun B => Q B t) ((hsubset A).mpr hA)
  have hFa : F a ≤ l * a + m :=
    Finset.sup'_le hS _ fun A hA => ha A ((hsubset A).mp hA)
  have hFb : F b ≤ l * b + m :=
    Finset.sup'_le hS _ fun A hA => hb A ((hsubset A).mp hA)
  have hchord := out_affine_chord hF (fun x hx => by
    obtain ⟨A, hA, hmax, htop⟩ := out_affine_top hk (fun i => p i x)
    have he : Q A x = F x := le_antisymm (hle A hA x)
      (Finset.sup'_le hS _ fun B hB => hmax B ((hsubset B).mp hB))
    refine ⟨Q A, fun t => ∑ i ∈ A, p' i t, ∑ i ∈ A, p'' i x,
      hacc x hx A hA htop, he, Eventually.of_forall (hle A hA), ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      exact HasDerivAt.fun_sum fun i _ => (hd i t ht).1
    · exact HasDerivAt.fun_sum fun i _ => (hd i x hx).2) l m hFa hFb
  intro x hx A hA
  exact (hle A hA x).trans (hchord x hx)

end ChaosF.Proofs
