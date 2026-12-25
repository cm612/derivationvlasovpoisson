module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open Finset

/-- A finite dyadic threshold family recovers a pointwise shell
bound from incidence in the bad-cover balls. The top bound can be
anything verified on the polynomial box; no cover at that top
level is needed. -/
theorem light_far_levels (B v : ℝ) (hB : 0<B) (m : ℕ)
    (P : ℕ→Prop) [DecidablePred P]
    (htop : v≤B*2^m) (hcover : ∀ j<m,v>B*2^j→P j) :
    v ≤ B+2*(∑ j∈range m,if P j then B*2^j else 0) := by
  induction m with
  | zero => simpa using htop
  | succ m ih =>
    rw [sum_range_succ]
    have hs : 0≤∑ j∈range m,if P j then B*2^j else 0 := by
      apply sum_nonneg
      intro j _
      split_ifs <;> positivity
    have hp : 0≤(if P m then B*2^m else 0) := by split_ifs <;> positivity
    by_cases hv : v≤B*2^m
    · have h := ih hv (fun j hj=>hcover j (by omega))
      linarith
    · have hPm := hcover m (by omega) (not_le.mp hv)
      rw [if_pos hPm]
      rw [pow_succ] at htop
      nlinarith

/-- Count the dyadic shells and threshold levels jointly. This
form only uses the cardinal of the finite range and is convenient
for the union of the measurable events. -/
theorem light_far_level_pairs (J M : ℕ) (f : Fin J→Fin M→ℝ)
    (A : ℝ) (h : ∀ j k, f j k≤A) :
    (∑ j,∑ k,f j k)≤(J:ℝ)*M*A := by
  calc
    _ ≤ ∑ _j : Fin J,∑ _k : Fin M,A := Finset.sum_le_sum fun j _=>Finset.sum_le_sum fun k _=>h j k
    _ = _ := by simp; ring

end ChaosF.Proofs
