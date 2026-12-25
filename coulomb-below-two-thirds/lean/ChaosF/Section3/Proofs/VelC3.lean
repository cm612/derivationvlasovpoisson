module

public import ChaosF.Section3.Proofs.VelC2

/-! # Part F, Section 3: velocity centres, algebra of the internal and external parts (FILE VelC3, prefix `vlc_`)

* `vlc_sum_pairs`: a double sum of an array `K i j` with zero diagonal is the sum over the pairs `i < j` of `K i j + K j i`.
  With `K i j = ⟨∇Ψ(v_i), F_ij⟩` and `F_ji = -F_ij` this is the pair form `Work.ZB` of the internal work.
* `vlc_bump_term_le`: the bumps with centres `100 R` apart give `‖∑_α ∇ψ((v - z_α)/R)[w]‖ ≤ L ‖w‖ / R`,
  which is the bound of the external part. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- Symmetrisation of a double sum with zero diagonal over a finite linearly ordered set. -/
lemma vlc_sum_pairs {ι : Type*} [LinearOrder ι] (S : Finset ι) (K : ι → ι → ℝ) (hd : ∀ i, K i i = 0) :
    ∑ i ∈ S, ∑ j ∈ S, K i j = ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (K i j + K j i) := by
  have hpt : ∀ i j, K i j = (if i < j then K i j else 0) + (if j < i then K i j else 0) +
      (if i = j then K i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt_of_gt h]
    · subst h; simp
    · simp [h, h.ne', not_lt_of_gt h]
  have hsplit : ∀ i, ∑ j ∈ S, K i j = ∑ j ∈ S, (if i < j then K i j else 0) +
      ∑ j ∈ S, (if j < i then K i j else 0) := by
    intro i
    conv_lhs => rw [Finset.sum_congr rfl (fun j _ => hpt i j)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [hd]
  have hswap : ∑ i ∈ S, ∑ j ∈ S, (if j < i then K i j else 0) =
      ∑ i ∈ S, ∑ j ∈ S, (if i < j then K j i else 0) := by
    rw [Finset.sum_comm]
  calc ∑ i ∈ S, ∑ j ∈ S, K i j
      = ∑ i ∈ S, (∑ j ∈ S, (if i < j then K i j else 0) + ∑ j ∈ S, (if j < i then K i j else 0)) :=
        Finset.sum_congr rfl (fun i _ => hsplit i)
    _ = ∑ i ∈ S, ∑ j ∈ S, (if i < j then K i j else 0) + ∑ i ∈ S, ∑ j ∈ S, (if j < i then K i j else 0) :=
        Finset.sum_add_distrib
    _ = ∑ i ∈ S, ∑ j ∈ S, ((if i < j then K i j else 0) + (if i < j then K j i else 0)) := by
        rw [hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_add_distrib]
    _ = ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (K i j + K j i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases h : i < j <;> simp [h]

/-- The bumps with centres `100 R` apart: the velocity derivative of their sum, applied to `w`,
has norm at most `L ‖w‖ / R`. -/
lemma vlc_bump_term_le {n : ℕ} (R : ℝ) (hR : 0 < R) (z : Fin n → Pos) (T : Finset (Fin n)) (v w : Pos)
    (hsep : ∀ α ∈ T, ∀ β ∈ T, α ≠ β → 100 * R ≤ ‖z α - z β‖) {L : ℝ} (hL : 0 ≤ L)
    (hLb : ∀ x : Pos, ‖fderiv ℝ vlc_psi x‖ ≤ L) :
    ‖∑ α ∈ T, fderiv ℝ vlc_psi (R⁻¹ • (v - z α)) (R⁻¹ • w)‖ ≤ R⁻¹ * L * ‖w‖ := by
  have e : ∑ α ∈ T, fderiv ℝ vlc_psi (R⁻¹ • (v - z α)) (R⁻¹ • w) =
      (∑ α ∈ T, R⁻¹ • fderiv ℝ vlc_psi (R⁻¹ • (v - z α))) w := by
    refine Finset.induction_on T ?_ ?_
    · simp
    · intro a s ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
      simp [map_smul]
  rw [e]
  exact vlc_fderiv_sum_le T R hR z v w hsep hL hLb

end ChaosF.Proofs
