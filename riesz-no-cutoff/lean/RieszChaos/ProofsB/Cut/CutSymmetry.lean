module

public import RieszChaos.ProofsB.Cut.CutDefs

@[expose] public section

namespace RieszChaos.ProofsB

open scoped BigOperators

private theorem cut_pair_sum_double {N : ℕ} {F : Fin N → Fin N → ℝ}
    (hF : ∀ i j, F i j = F j i) :
    (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then F i j else 0) =
      2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), F i j := by
  have hsplit (i j : Fin N) :
      (if i ≠ j then F i j else 0) =
        (if i < j then F i j else 0) + (if j < i then F i j else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, ne_of_lt hij, lt_asymm hij]
    · simp
    · simp [hji, ne_of_gt hji, lt_asymm hji]
  let S := ∑ i : Fin N, ∑ j : Fin N, if i < j then F i j else 0
  have hswap : (∑ i : Fin N, ∑ j : Fin N, if j < i then F i j else 0) = S := by
    rw [Finset.sum_comm]
    unfold S
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hF j i]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hswap, two_mul]
  simp only [S, Finset.sum_filter]

/-- A pair multiplier that is equivariant in the labels and symmetric in
the marks yields a permutation-symmetric tapered correction. -/
theorem cut_P_symmetric_conditional {N : ℕ} {row : ScalesRow}
    {L : ℝ → Fin N → Fin N → ℝ → Config N → ℝ}
    (hL : ∀ s i j u Z, L s i j u Z = L s j i u Z)
    (hperm : ∀ s (σ : Equiv.Perm (Fin N)) i j u Z,
      L s i j u (Z ∘ σ) = L s (σ i) (σ j) u Z) :
    ∀ s (σ : Equiv.Perm (Fin N)) Z, cutP row L s (Z ∘ σ) = cutP row L s Z := by
  intro s σ Z
  let F (W : Config N) (i j : Fin N) :=
    ∫ u in (0 : ℝ)..signH row N, (1 - u / signH row N) * L s i j u W
  have hF (W : Config N) (i j : Fin N) : F W i j = F W j i := by
    dsimp [F]
    simp_rw [hL s i j]
  have hσ (i j : Fin N) : F (Z ∘ σ) i j = F Z (σ i) (σ j) := by
    dsimp [F]
    simp_rw [hperm s σ i j]
  have hsum : (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then F (Z ∘ σ) i j else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then F Z i j else 0 := by
    calc
      _ = ∑ i : Fin N, ∑ j : Fin N, if σ i ≠ σ j then F Z (σ i) (σ j) else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst j; simp
        · simp [hσ, hij, σ.injective.ne hij]
      _ = ∑ i : Fin N, ∑ j : Fin N, if σ i ≠ j then F Z (σ i) j else 0 :=
        Finset.sum_congr rfl fun i _ =>
          Equiv.sum_comp σ (fun j => if σ i ≠ j then F Z (σ i) j else 0)
      _ = _ := Equiv.sum_comp σ (fun i => ∑ j : Fin N, if i ≠ j then F Z i j else 0)
  rw [cut_pair_sum_double (hF (Z ∘ σ)), cut_pair_sum_double (hF Z)] at hsum
  unfold cutP
  apply congrArg (fun v : ℝ => (N : ℝ)⁻¹ * v)
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hsum

end RieszChaos.ProofsB
