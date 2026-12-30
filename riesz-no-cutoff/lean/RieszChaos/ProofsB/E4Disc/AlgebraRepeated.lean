module

public import RieszChaos.ProofsB.E4Disc.AlgebraTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal InnerProductSpace
namespace RieszChaos.ProofsB.E4Disc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E4Inc

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- Generic off-diagonal raw-force split into repeated-pair and distinct-triple
sums, for an arbitrary force kernel `L`. -/
lemma sum_offdiag_rawAccOf_eq {N : ℕ} (hN : 2 ≤ N) (Z : Config N)
    (G : Phase → Phase → Pos) (L : Phase → Phase → Pos) :
    (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then
          inner ℝ (G (Z i) (Z j)) (rawAccOf L Z i)
        else 0) =
      (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then
          inner ℝ (G (Z i) (Z j)) (L (Z i) (Z j))
        else 0) +
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then
          inner ℝ (G (Z i) (Z j)) (L (Z i) (Z k))
        else 0) := by
  classical
  have hinner : ∀ i j : Fin N, i ≠ j →
      (∑ k ∈ Finset.univ.erase i,
        inner ℝ (G (Z i) (Z j)) (L (Z i) (Z k))) =
      inner ℝ (G (Z i) (Z j)) (L (Z i) (Z j)) +
        ∑ k ∈ (Finset.univ.erase i).erase j,
          inner ℝ (G (Z i) (Z j)) (L (Z i) (Z k)) := by
    intro i j hij
    have hj : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    exact (Finset.add_sum_erase _ _ hj).symm
  have hL : (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then
          inner ℝ (G (Z i) (Z j)) (rawAccOf L Z i)
        else 0) =
      (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then
          inner ℝ (G (Z i) (Z j)) (L (Z i) (Z j))
        else 0) +
      (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then
          ∑ k ∈ (Finset.univ.erase i).erase j,
            inner ℝ (G (Z i) (Z j)) (L (Z i) (Z k))
        else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i ≠ j
    · rw [ite_eq_left hij, ite_eq_left hij, ite_eq_left hij]
      unfold rawAccOf
      rw [inner_sum (Finset.univ.erase i)
        (fun k : Fin N => L (Z i) (Z k))
        (G (Z i) (Z j))]
      exact hinner i j hij
    · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right hij]
      simp
  rw [hL]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i ≠ j
  · rw [ite_eq_left hij]
    have herase : (Finset.univ.erase i).erase j =
        Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j) := by
      ext k; simp [and_comm]
    have hfilter : Finset.univ.filter (fun k : Fin N => i ≠ j ∧ j ≠ k ∧ i ≠ k) =
        Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hjk, hik⟩
        exact ⟨hik.symm, hjk.symm⟩
      · rintro ⟨hki, hkj⟩
        exact ⟨hij, fun h => hkj h.symm, fun h => hki h.symm⟩
    rw [herase, ← Finset.sum_filter, hfilter]
  · rw [ite_eq_right hij]
    symm
    apply Finset.sum_eq_zero
    intro k _
    simp [hij]

/-- The force functional splits into the normalised repeated-pair kernel and
the distinct-triple kernel of the velocity gradient `beG P`. -/
theorem forceTermOf_eq_repeated_add_triple
    {N : ℕ} (hN : 2 ≤ N) (Z : Config N)
    (L : Phase → Phase → Pos) (P : Phase → Phase → ℝ)
    (hPdiff : Differentiable ℝ (fun p : Phase × Phase => P p.1 p.2))
    (hPsym : ∀ z z', P z z' = P z' z) :
    forceTermOf L P Z =
      forceRepeatedPairSum (beG P) L N Z + tripleDotSum (beG P) L N Z := by
  classical
  let G : Phase → Phase → Pos := beG P
  let h : Fin N → Fin N → ℝ := fun i j =>
    inner ℝ (G (Z i) (Z j)) (rawAccOf L Z i)
  have hforce : forceTermOf L P Z =
      (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then (h i j + h j i) else 0) := by
    have h1 := forceTermOf_eq_inner L P hPdiff hPsym Z
    rw [h1]
    have hpair : ∀ i j : Fin N,
        (if i < j then
          inner ℝ (beG P (Z i) (Z j)) (rawAccOf L Z i) +
            inner ℝ (beG P (Z j) (Z i)) (rawAccOf L Z j)
        else 0) = if i < j then (h i j + h j i) else 0 := by
      intro i j
      by_cases hij : i < j <;> simp [hij, h, G]
    simp only [hpair]
    ring
  have hswap : (∑ i : Fin N, ∑ j : Fin N, if i < j then (h i j + h j i) else 0) =
      ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then h i j else 0) :=
    (sum_ne_eq_sum_lt_add_swap (N := N) h).symm
  have hsmul : ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        (if i ≠ j then h i j else 0)) =
      ∑ i : Fin N, ∑ j : Fin N,
        (if i ≠ j then inner ℝ (G (Z i) (Z j)) ((N : ℝ)⁻¹ • rawAccOf L Z i)
        else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i ≠ j
    · rw [ite_eq_left hij, ite_eq_left hij]
      dsimp only [h, G]
      rw [inner_smul_right]
    · rw [ite_eq_right hij, ite_eq_right hij, mul_zero]
  have hsmul' : (∑ i : Fin N, ∑ j : Fin N,
        (if i ≠ j then inner ℝ (G (Z i) (Z j)) ((N : ℝ)⁻¹ • rawAccOf L Z i)
        else 0)) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        (if i ≠ j then inner ℝ (G (Z i) (Z j)) (rawAccOf L Z i) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i ≠ j
    · rw [ite_eq_left hij, ite_eq_left hij]
      dsimp only [h, G]
      rw [inner_smul_right]
    · rw [ite_eq_right hij, ite_eq_right hij, mul_zero]
  have hraw := sum_offdiag_rawAccOf_eq (N := N) hN Z G L
  have hsum_eq : forceTermOf L P Z =
      (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        (if i ≠ j then inner ℝ (G (Z i) (Z j)) (rawAccOf L Z i) else 0)) := by
    calc forceTermOf L P Z
        = (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            (if i < j then (h i j + h j i) else 0)) := hforce
      _ = (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            (if i ≠ j then h i j else 0)) := by rw [hswap]
      _ = (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j : Fin N,
            (if i ≠ j then inner ℝ (G (Z i) (Z j)) ((N : ℝ)⁻¹ • rawAccOf L Z i)
            else 0)) := by rw [hsmul]
      _ = (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            (if i ≠ j then inner ℝ (G (Z i) (Z j)) (rawAccOf L Z i) else 0)) := by
            rw [hsmul']
  rw [hsum_eq, hraw]
  unfold forceRepeatedPairSum tripleDotSum indeA tripleDotKernel
  simp only [G]
  ring

end RieszChaos.ProofsB.E4Disc
