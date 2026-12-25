module

public import ChaosF.Section7.Proofs.OutAffineConvex
public import Mathlib.Analysis.Convex.Slope

/-! # Convexity of the maximal coordinate sums -/

@[expose] public section

namespace ChaosF.Proofs

open Set

/-- If the acceleration of every top subset is nonnegative, each maximal sum
of a fixed number of coordinates is convex on the interval. -/
theorem out_affine_convex_ranks {n : ℕ} {a b : ℝ}
    (p p' p'' : Fin n → ℝ → ℝ) (hc : ∀ i, ContinuousOn (p i) (Icc a b))
    (hd : ∀ i, ∀ x ∈ Ioo a b, HasDerivAt (p i) (p' i x) x ∧
      HasDerivAt (p' i) (p'' i x) x)
    (hacc : ∀ k ≤ n, ∀ x ∈ Ioo a b, ∀ A : Finset (Fin n), A.card = k →
      (∀ i ∈ A, ∀ j ∉ A, p j x ≤ p i x) → 0 ≤ ∑ i ∈ A, p'' i x) :
    ∃ s : ℕ → ℝ → ℝ, (∀ k ≤ n, ConvexOn ℝ (Icc a b) (s k)) ∧
      ∀ k ≤ n, ∀ t ∈ Icc a b, ∃ A : Finset (Fin n), A.card = k ∧ s k t = ∑ i ∈ A, p i t ∧
        ∀ B : Finset (Fin n), B.card = k → ∑ i ∈ B, p i t ≤ s k t := by
  classical
  let s := fun (k : ℕ) (t : ℝ) =>
    if hk : k ≤ n then ∑ i ∈ (out_affine_top hk (fun j => p j t)).choose, p i t else 0
  have hs (k : ℕ) (hk : k ≤ n) (t : ℝ) :
      ∃ A : Finset (Fin n), A.card = k ∧ s k t = ∑ i ∈ A, p i t ∧
        ∀ B : Finset (Fin n), B.card = k → ∑ i ∈ B, p i t ≤ s k t := by
    let top := out_affine_top hk (fun j => p j t)
    have he : s k t = ∑ i ∈ top.choose, p i t := by simp only [s, dite_eq_left hk, top]
    exact ⟨top.choose, top.choose_spec.1, he, fun B hB =>
      (top.choose_spec.2.1 B hB).trans_eq he.symm⟩
  refine ⟨s, ?_, fun k hk t _ => hs k hk t⟩
  intro k hk
  apply convexOn_of_slope_mono_adjacent (convex_Icc a b)
  intro x y z hx hz hxy hyz
  have hxz := hxy.trans hyz
  let l := (s k z - s k x) / (z - x)
  let m := s k x - l * x
  have hm : l * (z - x) = s k z - s k x :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hxz.ne')
  have hlx : s k x = l * x + m := by dsimp [m]; ring
  have hlz : s k z = l * z + m := by dsimp only [m]; nlinarith only [hm]
  obtain ⟨_, _, _, hmaxx⟩ := hs k hk x
  obtain ⟨_, _, _, hmaxz⟩ := hs k hk z
  obtain ⟨A, hA, hyA, _⟩ := hs k hk y
  have hu : Icc x z ⊆ Icc a b := Icc_subset_Icc hx.1 hz.2
  have hv : Ioo x z ⊆ Ioo a b := fun _ ht => ⟨hx.1.trans_lt ht.1, ht.2.trans_le hz.2⟩
  have hy : s k y ≤ l * y + m := by
    rw [hyA]
    exact out_affine_convex hk p p' p'' (fun i => (hc i).mono hu)
      (fun i t ht => hd i t (hv ht)) (fun t ht => hacc k hk t (hv ht)) l m
      (fun B hB => (hmaxx B hB).trans_eq hlx) (fun B hB => (hmaxz B hB).trans_eq hlz)
      y ⟨hxy.le, hyz.le⟩ A hA
  have hline : (l * y + m) * (z - x) =
      s k x * (z - x) + (s k z - s k x) * (y - x) := by
    calc
      _ = s k x * (z - x) + (l * (z - x)) * (y - x) := by dsimp only [m]; ring
      _ = _ := by rw [hm]
  have hmul := mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hxz.le)
  rw [hline] at hmul
  apply (div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)).mpr
  nlinarith only [hmul]

end ChaosF.Proofs
