module

public import ChaosF.Section7.Proofs.SignedGroupedColour

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory

/-- The outside projection flags have an exact grouped colour mean.
This is the linear version of the weighted colour Jensen estimate. -/
theorem signed_grouped_flags {N m : ℕ} (w : (Fin (m+1) → Fin N) → ℝ)
    (hw : ∀ t, 0 ≤ w t) (X : Fin N → Fin N → ℝ) :
    let T := fun t : Fin (m+1) → Fin N => Finset.univ.image t
    let E := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
    let π := fun (c : Fin N → Bool) (i : Fin N) =>
      ∑ t∈E, if t 0=i ∧ (∀ j∈T t, c j=true) then w t else 0
    let Y := fun (c : Fin N → Bool) (i : Fin N) =>
      ∑ j, if c j=false then X i j else 0
    (∑ t∈E, w t*(∑ j∈Finset.univ \ T t, X (t 0) j)) =
      (2:ℝ)^(m+2) * ∫ c, ∑ i, π c i*Y c i ∂signedColourLaw (Fin N) := by
  classical
  have hcv (a : ℝ) : ConvexOn ℝ univ (fun x : ℝ => a*x) := by
    refine ⟨convex_univ,?_⟩
    intro x hx y hy s t hs ht hst
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have h (a : ℝ) := signed_grouped_colour w hw X (fun x : ℝ => a*x) (hcv a) (continuous_const.mul continuous_id)
  let T := fun t : Fin (m+1) → Fin N => Finset.univ.image t
  let E := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
  let π := fun (c : Fin N → Bool) (i : Fin N) =>
    ∑ t∈E, if t 0=i ∧ (∀ j∈T t, c j=true) then w t else 0
  let Y := fun (c : Fin N → Bool) (i : Fin N) =>
    ∑ j, if c j=false then X i j else 0
  let μ := signedColourLaw (Fin N)
  let L := ∑ t∈E, w t*(∑ j∈Finset.univ \ T t, X (t 0) j)
  let R := (2:ℝ)^(m+2) * ∫ c, ∑ i, π c i*Y c i ∂μ
  change L = R
  have hY (c : Fin N → Bool) (i) : (∑ j, if c j=false then (2:ℝ)•X i j else 0) = 2*Y c i := by
    unfold Y
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp [smul_eq_mul])
  have hL (a : ℝ) : (∑ t∈E, w t*(a*(∑ j∈Finset.univ \ T t, X (t 0) j))) = a*L := by
    unfold L
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => by ring)
  have hR (a : ℝ) : (2:ℝ)^(m+1)* (∫ c, ∑ i, π c i*(a*(2*Y c i)) ∂μ) = a*R := by
    have he (c) : (∑ i, π c i*(a*(2*Y c i))) = (2*a)*(∑ i, π c i*Y c i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    simp_rw [he]
    unfold R
    rw [integral_const_mul,pow_succ (2:ℝ) (m+1)]
    ring
  have h' (a : ℝ) : a*L ≤ a*R := by
    specialize h a
    change (∑ t∈E, w t*(a*(∑ j∈Finset.univ \ T t, X (t 0) j))) ≤
      (2:ℝ)^(m+1)*(∫ c, ∑ i, π c i*(a*(∑ j, if c j=false then (2:ℝ)•X i j else 0)) ∂μ) at h
    simp_rw [hY,hL,hR] at h
    exact h
  exact le_antisymm (by simpa using h' 1) (by simpa using h' (-1))

end ChaosF.S7
