module

public import RieszChaos.ProofsB.SoftUniform.IGBound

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

section ICross

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {H : Phase → Phase → ℝ}

lemma sun_G_diag (hHsym : IsPointwiseSymmetricKernel H) (y : Phase) :
    sun_G μ H y y = sun_rowSq μ H y := by
  unfold sun_G sun_rowSq
  apply integral_congr_ae
  filter_upwards with x
  rw [hHsym x y]
  ring

lemma sun_exists_perm_pair {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) (hij : i ≠ j) :
    ∃ p : Equiv.Perm (Fin N),
      p ⟨0, by omega⟩ = i ∧ p ⟨1, by omega⟩ = j := by
  let z0 : Fin N := ⟨0, by omega⟩
  let z1 : Fin N := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := by
    intro h
    have := congrArg Fin.val h
    simp [z0, z1] at this
  let a : Equiv.Perm (Fin N) := Equiv.swap z0 i
  have ha0 : a z0 = i := Equiv.swap_apply_left z0 i
  let j' : Fin N := a j
  have hj'0 : j' ≠ z0 := by
    intro h
    have h1 : a j' = a z0 := congrArg a h
    rw [ha0] at h1
    have h2 : a j' = j := by
      dsimp [j', a]
      exact Equiv.swap_apply_self z0 i j
    rw [h2] at h1
    exact hij h1.symm
  let b : Equiv.Perm (Fin N) := Equiv.swap j' z1
  refine ⟨b.trans a, ?_, ?_⟩
  · change a (b z0) = i
    have hb0 : b z0 = z0 :=
      Equiv.swap_apply_of_ne_of_ne hj'0.symm hz01
    rw [hb0, ha0]
  · change a (b z1) = j
    have hb1 : b z1 = j' := Equiv.swap_apply_right j' z1
    rw [hb1]
    dsimp [j', a]
    exact Equiv.swap_apply_self z0 i j


lemma sun_integral_B_sq_mul_G_diag_le
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2)
    (n : ℕ) (i : Fin (n + 2)) :
    ∫ Z : Config (n + 2),
        (pairKernelAverage H Z) ^ 2 * sun_G μ H (Z i) (Z i)
          ∂(Measure.pi fun _ : Fin (n + 2) => μ)
      ≤ 2 * R ^ 4 := by
  have hGdiag : ∀ Z : Config (n + 2), sun_G μ H (Z i) (Z i) = sun_rowSq μ H (Z i) :=
    fun Z => sun_G_diag (μ := μ) hHsym (Z i)
  have hEq1 : ∫ Z : Config (n + 2),
        (pairKernelAverage H Z) ^ 2 * sun_G μ H (Z i) (Z i)
          ∂(Measure.pi fun _ : Fin (n + 2) => μ)
      = ∫ Z : Config (n + 2),
        (pairKernelAverage H Z) ^ 2 * sun_rowSq μ H (Z i)
          ∂(Measure.pi fun _ : Fin (n + 2) => μ) := by
    apply integral_congr_ae
    filter_upwards with Z
    rw [hGdiag Z]
  rw [hEq1]
  let F0 : Config (n + 2) → ℝ := fun Z =>
    (pairKernelAverage H Z) ^ 2 * sun_rowSq μ H (Z 0)
  let p : Equiv.Perm (Fin (n + 2)) := Equiv.swap (0 : Fin (n + 2)) i
  have hp0 : p 0 = i := Equiv.swap_apply_left (0 : Fin (n + 2)) i
  have hsymEq : ∫ Z : Config (n + 2),
        (pairKernelAverage H Z) ^ 2 * sun_rowSq μ H (Z i)
          ∂(Measure.pi fun _ : Fin (n + 2) => μ)
      = ∫ Z : Config (n + 2), F0 Z ∂(Measure.pi fun _ : Fin (n + 2) => μ) := by
    have hcomp : (fun Z : Config (n + 2) =>
        (pairKernelAverage H Z) ^ 2 * sun_rowSq μ H (Z i)) =
        fun Z => F0 (fun k => Z (p k)) := by
      funext Z
      dsimp [F0]
      rw [sun_pairKernelAverage_comp_perm hHsym p Z]
      have hp : p 0 = i := hp0
      simp [hp]
    rw [hcomp]
    exact sun_integral_comp_perm (μ := μ) p F0
  rw [hsymEq]
  have hIr := sun_integral_B_sq_mul_rowSq_succ_le (μ := μ)
    hHm hHsym hHcent hL0 hR0 hSup hRow (n + 1)
  have hIr' : ∫ Z : Config (n + 2), F0 Z ∂(Measure.pi fun _ : Fin (n + 2) => μ)
      ≤ (kernelHSSq μ H) ^ 2 + ∫ x : Phase, (sun_rowSq μ H x) ^ 2 ∂μ := by
    simpa [F0, Nat.add_assoc] using hIr
  have hKnn : 0 ≤ kernelHSSq μ H := sun_kernelHSSq_nonneg μ H
  have hKle : kernelHSSq μ H ≤ R ^ 2 := sun_kernelHSSq_le (μ := μ) hHm hR0 hRow
  have hK2 : (kernelHSSq μ H) ^ 2 ≤ R ^ 4 := by
    calc (kernelHSSq μ H) ^ 2 ≤ (R ^ 2) ^ 2 := pow_le_pow_left₀ hKnn hKle 2
      _ = R ^ 4 := by ring
  have hJle : ∫ x : Phase, (sun_rowSq μ H x) ^ 2 ∂μ ≤ R ^ 4 :=
    sun_rowSq_sq_integral_le (μ := μ) hHm hR0 hRow
  nlinarith [hIr', hK2, hJle]

lemma sun_integral_B_sq_mul_G_offdiag_abs_le
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2)
    (n : ℕ) (i j : Fin (n + 2)) (hij : i ≠ j) :
    |∫ Z : Config (n + 2),
        (pairKernelAverage H Z) ^ 2 * sun_G μ H (Z i) (Z j)
          ∂(Measure.pi fun _ : Fin (n + 2) => μ)|
      ≤ 2 * R ^ 4 / ((n + 2 : ℕ) : ℝ) := by
  obtain ⟨p, hp0, hp1⟩ := sun_exists_perm_pair (N := n + 2) (by omega) i j hij
  let F01 : Config (n + 2) → ℝ := fun Z =>
    (pairKernelAverage H Z) ^ 2 * sun_G μ H (Z 0) (Z 1)
  have hEq : ∫ Z : Config (n + 2),
        (pairKernelAverage H Z) ^ 2 * sun_G μ H (Z i) (Z j)
          ∂(Measure.pi fun _ : Fin (n + 2) => μ)
      = ∫ Z : Config (n + 2), F01 Z ∂(Measure.pi fun _ : Fin (n + 2) => μ) := by
    have hcomp : (fun Z : Config (n + 2) =>
        (pairKernelAverage H Z) ^ 2 * sun_G μ H (Z i) (Z j)) =
        fun Z => F01 (fun k => Z (p k)) := by
      funext Z
      dsimp [F01]
      rw [sun_pairKernelAverage_comp_perm hHsym p Z]
      have h0 : p 0 = i := hp0
      have h1 : p 1 = j := hp1
      simp [h0, h1]
    rw [hcomp]
    exact sun_integral_comp_perm (μ := μ) p F01
  rw [hEq]
  exact sun_integral_B_sq_mul_G_abs_le_succ_succ (μ := μ)
    hHm hHcent hHsym hL0 hR0 hSup hRow n


lemma sun_integral_B_sq_Q_succ_succ_le
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2)
    (n : ℕ) :
    ∫ Z : Config (n + 2),
        (pairKernelAverage H Z) ^ 2 *
          (∫ x : Phase, (∑ i : Fin (n + 2), H x (Z i)) ^ 2 ∂μ)
          ∂(Measure.pi fun _ : Fin (n + 2) => μ)
      ≤ 4 * ((n + 2 : ℕ) : ℝ) * R ^ 4 := by
  let N : ℕ := n + 2
  haveI hprobN : IsProbabilityMeasure (Measure.pi fun _ : Fin N => μ) :=
    Measure.pi.instIsProbabilityMeasure _
  let μN : Measure (Config N) := Measure.pi fun _ : Fin N => μ
  let Bfun : Config N → ℝ := fun Z => (pairKernelAverage H Z) ^ 2
  let Qfun : Config N → ℝ := fun Z =>
    ∫ x : Phase, (∑ i : Fin N, H x (Z i)) ^ 2 ∂μ
  let T : Fin N → Fin N → ℝ := fun i j =>
    ∫ Z : Config N, Bfun Z * sun_G μ H (Z i) (Z j) ∂μN
  have hmB : Measurable (fun Z : Config N => pairKernelAverage H Z) :=
    measurable_pairKernelAverage hHm
  have hBmeas : Measurable Bfun := (hmB.pow_const 2)
  have hmGfun : Measurable (fun p : Phase × Phase => sun_G μ H p.1 p.2) := by
    change Measurable (Function.uncurry (sun_G μ H))
    exact sun_G_measurable (μ := μ) hHm
  have hGij_meas : ∀ i j : Fin N,
      Measurable (fun Z : Config N => sun_G μ H (Z i) (Z j)) := by
    intro i j
    have hpair : Measurable (fun Z : Config N => (Z i, Z j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hmGfun.comp hpair
  have hBbd : ∀ Z : Config N, |pairKernelAverage H Z| ≤ (N : ℝ) * L :=
    fun Z => pairKernelAverage_abs_le hSup Z
  have hint : ∀ i j : Fin N,
      Integrable (fun Z : Config N => Bfun Z * sun_G μ H (Z i) (Z j)) μN := by
    intro i j
    refine sun_integrable_mul_bounded (ν := μN) (A := ((N : ℝ) * L) ^ 2) (B := R ^ 2)
      hBmeas (hGij_meas i j) (by positivity) (sq_nonneg R) ?_ ?_
    · intro Z
      dsimp [Bfun]
      rw [abs_of_nonneg (sq_nonneg _)]
      calc (pairKernelAverage H Z) ^ 2 = |pairKernelAverage H Z| ^ 2 := by rw [sq_abs]
        _ ≤ ((N : ℝ) * L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hBbd Z) 2
    · intro Z
      exact sun_G_abs_le (μ := μ) hHm hHsym hR0 hL0 hRow hSup (Z i) (Z j)
  have hQeq : ∀ Z : Config N, Qfun Z =
      ∑ i : Fin N, ∑ j : Fin N, sun_G μ H (Z i) (Z j) := by
    intro Z
    exact sun_Q_eq_sum_G (μ := μ) hHm hL0 hSup N Z
  have hMain : ∫ Z : Config N, Bfun Z * Qfun Z ∂μN = ∑ i : Fin N, ∑ j : Fin N, T i j := by
    have hpoint : ∀ Z : Config N, Bfun Z * Qfun Z =
        ∑ i : Fin N, ∑ j : Fin N, Bfun Z * sun_G μ H (Z i) (Z j) := by
      intro Z
      rw [hQeq Z, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    have h1 : ∫ Z : Config N, Bfun Z * Qfun Z ∂μN =
        ∫ Z : Config N, (∑ i : Fin N, ∑ j : Fin N,
          Bfun Z * sun_G μ H (Z i) (Z j)) ∂μN := by
      apply integral_congr_ae
      filter_upwards with Z
      exact hpoint Z
    rw [h1]
    have hsumInt : ∀ i : Fin N, Integrable (fun Z : Config N =>
        ∑ j : Fin N, Bfun Z * sun_G μ H (Z i) (Z j)) μN :=
      fun i => integrable_finsetSum Finset.univ (fun j _ => hint i j)
    rw [integral_finsetSum Finset.univ
      (f := fun i : Fin N => fun Z : Config N =>
        ∑ j : Fin N, Bfun Z * sun_G μ H (Z i) (Z j))
      (fun i _ => hsumInt i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum Finset.univ
      (f := fun j : Fin N => fun Z : Config N =>
        Bfun Z * sun_G μ H (Z i) (Z j))
      (fun j _ => hint i j)]
  have hrow : ∀ i : Fin N, ∑ j : Fin N, T i j ≤ 4 * R ^ 4 := by
    intro i
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin N => T i j)
      (Finset.mem_univ i)
    rw [← hsplit]
    have hdiag : T i i ≤ 2 * R ^ 4 := by
      have h := sun_integral_B_sq_mul_G_diag_le (μ := μ)
        hHm hHcent hHsym hL0 hR0 hSup hRow n i
      simpa [T, Bfun, μN, N] using h
    have hoff : ∑ j ∈ Finset.univ.erase i, T i j ≤
        ∑ j ∈ Finset.univ.erase i, (2 * R ^ 4 / (N : ℝ)) := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have h := sun_integral_B_sq_mul_G_offdiag_abs_le (μ := μ)
        hHm hHcent hHsym hL0 hR0 hSup hRow n i j hji.symm
      have hle : T i j ≤ |T i j| := le_abs_self _
      have h' : |T i j| ≤ 2 * R ^ 4 / (N : ℝ) := by
        simpa [T, Bfun, μN, N] using h
      exact le_trans hle h'
    calc T i i + ∑ j ∈ Finset.univ.erase i, T i j
        ≤ 2 * R ^ 4 + ∑ j ∈ Finset.univ.erase i, (2 * R ^ 4 / (N : ℝ)) :=
          add_le_add hdiag hoff
      _ = 2 * R ^ 4 + (((N - 1 : ℕ)) : ℝ) * (2 * R ^ 4 / (N : ℝ)) := by
          congr 1
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 4 * R ^ 4 := by
          have hNpos : (0 : ℝ) < (N : ℝ) := by
            have hNposNat : 0 < N := by dsimp [N]; omega
            exact_mod_cast hNposNat
          have hcoef : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast Nat.sub_le N 1
          have hnn : 0 ≤ 2 * R ^ 4 / (N : ℝ) := by positivity
          have hstep := mul_le_mul_of_nonneg_right hcoef hnn
          have hsimpl : (N : ℝ) * (2 * R ^ 4 / (N : ℝ)) = 2 * R ^ 4 := by
            field_simp [hNpos.ne']
          have hR4 : 0 ≤ R ^ 4 := pow_nonneg hR0 4
          nlinarith [hstep, hsimpl, hR4]
  have hrows : ∑ i : Fin N, ∑ j : Fin N, T i j ≤ ∑ _i : Fin N, 4 * R ^ 4 :=
    Finset.sum_le_sum (fun i _ => hrow i)
  have hfinal : ∫ Z : Config N, Bfun Z * Qfun Z ∂μN ≤
      4 * ((n + 2 : ℕ) : ℝ) * R ^ 4 := by
    rw [hMain]
    calc ∑ i : Fin N, ∑ j : Fin N, T i j
        ≤ ∑ _i : Fin N, 4 * R ^ 4 := hrows
      _ = (N : ℝ) * (4 * R ^ 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 4 * ((n + 2 : ℕ) : ℝ) * R ^ 4 := by
          dsimp [N]; ring
  simpa [N, Bfun, Qfun, μN] using hfinal

end ICross

end RieszChaos.ProofsB.SoftUniform

