module

public import RieszChaos.ProofsB.SoftUniform.KernelIdentities

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.SoftUniform

open RieszChaos
open RieszChaos.ProofsB.M2PairFourth

section KernelSymmetry

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {H : Phase → Phase → ℝ}

/-- Expanding the square of a sum of kernel sections gives the Gram kernel sum. -/
lemma sun_Q_eq_sum_G (hHm : Measurable (Function.uncurry H))
    {L : ℝ} (hL0 : 0 ≤ L) (hSup : ∀ z z', |H z z'| ≤ L)
    (N : ℕ) (Z : Config N) :
    ∫ x : Phase, (∑ i : Fin N, H x (Z i)) ^ 2 ∂μ =
      ∑ i : Fin N, ∑ j : Fin N, sun_G μ H (Z i) (Z j) := by
  have hslice : ∀ c : Phase, Measurable (fun x : Phase => H x c) :=
    fun c => sun_slice_H_measurable hHm c
  have hsq : (fun x : Phase => (∑ i : Fin N, H x (Z i)) ^ 2) =
      fun x : Phase => ∑ i : Fin N, ∑ j : Fin N, H x (Z i) * H x (Z j) := by
    funext x
    rw [sq, Finset.sum_mul_sum]
  rw [hsq]
  have houter_int : ∀ i : Fin N,
      Integrable (fun x : Phase => ∑ j : Fin N, H x (Z i) * H x (Z j)) μ := by
    intro i
    refine integrable_of_bounded_prob (C := ∑ j : Fin N, L ^ 2) ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg L) (fun x => ?_)
    · exact Finset.measurable_sum _ (fun j _ => (hslice (Z i)).mul (hslice (Z j)))
    · calc |∑ j : Fin N, H x (Z i) * H x (Z j)|
          ≤ ∑ j : Fin N, |H x (Z i) * H x (Z j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin N, L ^ 2 := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            calc |H x (Z i) * H x (Z j)| = |H x (Z i)| * |H x (Z j)| := abs_mul _ _
              _ ≤ L * L := mul_le_mul (hSup x (Z i)) (hSup x (Z j)) (abs_nonneg _) hL0
              _ = L ^ 2 := by ring
        _ = ∑ j : Fin N, L ^ 2 := rfl
  rw [integral_finsetSum Finset.univ
    (f := fun i : Fin N => fun x : Phase => ∑ j : Fin N, H x (Z i) * H x (Z j))
    (fun i _ => houter_int i)]
  apply Finset.sum_congr rfl
  intro i _
  have hinner_int : ∀ j : Fin N,
      Integrable (fun x : Phase => H x (Z i) * H x (Z j)) μ := by
    intro j
    refine sun_integrable_mul_bounded (A := L) (B := L)
      (hslice (Z i)) (hslice (Z j)) hL0 hL0 ?_ ?_
    · intro x; exact hSup x (Z i)
    · intro x; exact hSup x (Z j)
  rw [integral_finsetSum Finset.univ
    (f := fun j : Fin N => fun x : Phase => H x (Z i) * H x (Z j))
    (fun j _ => hinner_int j)]
  rfl


/-- Symmetric form of the pair average as a sum over all ordered distinct pairs. -/
lemma sun_pairKernelAverage_eq_offdiag
    (hHsym : IsPointwiseSymmetricKernel H) (N : ℕ) (Z : Config N) :
    pairKernelAverage H Z =
      ((2 : ℝ) * (N : ℝ))⁻¹ *
        ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else H (Z i) (Z j) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [pairKernelAverage]
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    let S : ℝ := ∑ i : Fin N, ∑ j : Fin N, if i < j then H (Z i) (Z j) else 0
    let T : ℝ := ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else H (Z i) (Z j)
    let Lt : ℝ := ∑ i : Fin N, ∑ j : Fin N, if j < i then H (Z i) (Z j) else 0
    have hT : T = S + Lt := by
      dsimp [T, S, Lt]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst hij
        simp
      · rcases lt_or_gt_of_ne hij with h | h
        · simp [hij, h, not_lt_of_gt h]
        · simp [hij, h, not_lt_of_gt h]
    have hLt : Lt = S := by
      dsimp [Lt, S]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases hab : a < b
      · rw [if_pos hab, if_pos hab]
        exact hHsym (Z b) (Z a)
      · rw [if_neg hab, if_neg hab]
    have hpair : pairKernelAverage H Z = ((N : ℝ))⁻¹ * S := by
      dsimp [pairKernelAverage, S]
    rw [hpair]
    have hT2 : T = 2 * S := by
      rw [hT, hLt]; ring
    have hcoef : ((2 : ℝ) * (N : ℝ))⁻¹ * T = ((N : ℝ))⁻¹ * S := by
      rw [hT2]
      field_simp [hNpos.ne']
    exact hcoef.symm

/-- The pair average is invariant under permutations of the particle labels. -/
lemma sun_pairKernelAverage_comp_perm
    (hHsym : IsPointwiseSymmetricKernel H) {N : ℕ}
    (p : Equiv.Perm (Fin N)) (Z : Config N) :
    pairKernelAverage H (fun i => Z (p i)) = pairKernelAverage H Z := by
  rw [sun_pairKernelAverage_eq_offdiag hHsym, sun_pairKernelAverage_eq_offdiag hHsym]
  congr 1
  let G : Fin N → Fin N → ℝ := fun a b => if a = b then (0 : ℝ) else H (Z a) (Z b)
  have hL : (∑ i : Fin N, ∑ j : Fin N,
      if i = j then (0 : ℝ) else H ((fun k => Z (p k)) i) ((fun k => Z (p k)) j)) =
      ∑ i : Fin N, ∑ j : Fin N, G (p i) (p j) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst h; simp [G]
    · have hp : p i ≠ p j := fun hh => h (p.injective hh)
      simp [G, h, hp]
  rw [hL]
  have hout := Equiv.sum_comp p (fun a : Fin N => ∑ j : Fin N, G a (p j))
  rw [hout]
  apply Finset.sum_congr rfl
  intro a _
  exact Equiv.sum_comp p (G a)

/-- Integrals of configuration functions are invariant under reindexing by a permutation. -/
lemma sun_integral_comp_perm {N : ℕ} (p : Equiv.Perm (Fin N)) (F : Config N → ℝ) :
    ∫ Z : Config N, F (fun i => Z (p i)) ∂(Measure.pi fun _ : Fin N => μ) =
      ∫ Z : Config N, F Z ∂(Measure.pi fun _ : Fin N => μ) := by
  let e : Fin N ≃ Fin N := p.symm
  have hmp := measurePreserving_piCongrLeft (α := fun _ : Fin N => Phase)
    (μ := fun _ : Fin N => μ) e
  have h := hmp.integral_comp' (f := MeasurableEquiv.piCongrLeft (fun _ : Fin N => Phase) e) F
  have hfun : ∀ Z : Config N,
      (MeasurableEquiv.piCongrLeft (fun _ : Fin N => Phase) e) Z =
        fun i => Z (p i) := by
    intro Z
    funext i
    have h1 := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin N => Phase) e Z (e.symm i)
    simpa [MeasurableEquiv.piCongrLeft, e] using h1
  have hsrc : Measure.pi (fun i' : Fin N => (fun _ : Fin N => μ) (e i')) =
      Measure.pi (fun _ : Fin N => μ) := rfl
  rw [hsrc] at h
  simp only [hfun] at h
  exact h

end KernelSymmetry

end RieszChaos.ProofsB.SoftUniform
