module
public import RepulsiveChaos.Stress.Rest.Removable.GatedDefs

/-! # R4 in the nominal form (`nominalRemovalJump`, scale `Tn ≥ p.T`, `k ≤ Tn`)

Copy of `removal_jump_count` (JumpCount.lean) with the free-coordinate scale `p.T` replaced by `Tn`:
the chord bound uses `r ≤ Tn`, the long pairs `r > Tn` give `μ(r) ≤ 2/Tn`, and `k/Tn ≤ 1`.
Helpers `positiveBump_nonneg'`, `int_Icc01_le`, `stressPsi_bounds'`, `stressMu_pos_le_one'`,
`stressMu_le_two_div'`, `free_diff_phaseE_le` are reused from JumpCount / JumpGeom. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Finset
open Classical

/-- Chord bound at the nominal scale `Tn` (copy of `bumpAtChord_le'`). -/
theorem nominalBumpAtChord_le {n : ℕ} (Tn : ℝ) (a : StressPaths n) (b : RemovableBumps) (α : Fin b.m)
    (t : ℝ) (i j : Fin n) (u : ℝ) (hTn : 0 < Tn) (ht0 : 0 ≤ t) (htT : t ≤ Tn) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hr : relR a t i j ≤ Tn) (hv : ‖relV a t i j‖ < 11) :
    nominalBumpAtChord Tn a b α t i j u ≤
      Real.exp 23 * positiveBump (freeCoordinate Tn t (a.x t i, a.v t i) - b.center α) := by
  unfold nominalBumpAtChord
  have hfd : phaseEuclideanNorm (freeCoordinate Tn t (chordPt a t i j u) -
      freeCoordinate Tn t (a.x t i, a.v t i)) ≤ 23 :=
    free_diff_phaseE_le (a.x t i) (a.x t j) (a.v t i) (a.v t j) Tn t u hTn ht0 htT hu0 hu1 hr hv
  calc positiveBump (freeCoordinate Tn t (chordPt a t i j u) - b.center α)
      = positiveBump ((freeCoordinate Tn t (a.x t i, a.v t i) - b.center α) +
          (freeCoordinate Tn t (chordPt a t i j u) - freeCoordinate Tn t (a.x t i, a.v t i))) := by
        congr 1; abel
    _ ≤ Real.exp (phaseEuclideanNorm (freeCoordinate Tn t (chordPt a t i j u) -
          freeCoordinate Tn t (a.x t i, a.v t i))) *
          positiveBump (freeCoordinate Tn t (a.x t i, a.v t i) - b.center α) := positiveBump_add_le _ _
    _ ≤ Real.exp 23 * positiveBump (freeCoordinate Tn t (a.x t i, a.v t i) - b.center α) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hfd) (positiveBump_nonneg' _)

/-- One pair at a removal, nominal scale: `μ ψ ∫β ≤ e^{23} β(z_i) + 2/Tn` (copy of `removal_pair_bound`). -/
theorem removal_pair_bound_nom {n : ℕ} (Tn : ℝ) (p : StressParams) (a : StressPaths n) (b : RemovableBumps)
    (α : Fin b.m) (i j : Fin n) (hTn : 0 < Tn) (hT1 : 1 ≤ Tn) (hpT : p.T ≤ Tn) (ht0 : 0 ≤ b.removal α)
    (htT : b.removal α ≤ p.T) :
    stressMu (relR a (b.removal α) i j) * stressPsi (relV a (b.removal α) i j) *
      ∫ u in Icc (0 : ℝ) 1, nominalBumpAtChord Tn a b α (b.removal α) i j u ≤
    Real.exp 23 * positiveBump (freeCoordinate Tn (b.removal α) (a.x (b.removal α) i, a.v (b.removal α) i) -
      b.center α) + 2 / Tn := by
  have hB0 := positiveBump_nonneg' (freeCoordinate Tn (b.removal α) (a.x (b.removal α) i, a.v (b.removal α) i) -
      b.center α)
  have hE0 : 0 ≤ Real.exp 23 * positiveBump (freeCoordinate Tn (b.removal α) (a.x (b.removal α) i, a.v (b.removal α) i) -
      b.center α) := mul_nonneg (Real.exp_pos _).le hB0
  have h2T : 0 ≤ 2 / Tn := by positivity
  have hI0 : 0 ≤ ∫ u in Icc (0 : ℝ) 1, nominalBumpAtChord Tn a b α (b.removal α) i j u :=
    setIntegral_nonneg measurableSet_Icc (fun u _ => positiveBump_nonneg' _)
  have htTn : b.removal α ≤ Tn := htT.trans hpT
  by_cases hr : relR a (b.removal α) i j ≤ Tn
  · by_cases hv : ‖relV a (b.removal α) i j‖ < 11
    · have hI' := int_Icc01_le _ _ hE0 (fun u hu =>
        nominalBumpAtChord_le Tn a b α (b.removal α) i j u hTn ht0 htTn hu.1 hu.2 hr hv)
      have hμ := stressMu_pos_le_one' (relR a (b.removal α) i j)
      have hψ := stressPsi_bounds' (relV a (b.removal α) i j)
      have hμψ : stressMu (relR a (b.removal α) i j) * stressPsi (relV a (b.removal α) i j) ≤ 1 := by
        have := mul_le_mul hμ.2 hψ.2 hψ.1 zero_le_one
        linarith
      calc stressMu (relR a (b.removal α) i j) * stressPsi (relV a (b.removal α) i j) *
            ∫ u in Icc (0 : ℝ) 1, nominalBumpAtChord Tn a b α (b.removal α) i j u
          ≤ ∫ u in Icc (0 : ℝ) 1, nominalBumpAtChord Tn a b α (b.removal α) i j u :=
            mul_le_of_le_one_left hI0 hμψ
        _ ≤ _ := le_trans hI' (le_add_of_nonneg_right h2T)
    · have hψ0 : stressPsi (relV a (b.removal α) i j) = 0 :=
        stressPsi_zero_of' _ (le_of_not_gt hv)
      rw [hψ0, mul_zero, zero_mul]
      linarith
  · have hr' : Tn < relR a (b.removal α) i j := not_le.1 hr
    have hμ : stressMu (relR a (b.removal α) i j) ≤ 2 / Tn :=
      (stressMu_le_two_div' _ (by linarith)).trans (div_le_div_of_nonneg_left (by norm_num) hTn hr'.le)
    have hI1 : ∫ u in Icc (0 : ℝ) 1, nominalBumpAtChord Tn a b α (b.removal α) i j u ≤ 1 :=
      int_Icc01_le (fun u => nominalBumpAtChord Tn a b α (b.removal α) i j u) 1 zero_le_one
        (fun u _ => positiveBump_le_one' _)
    have hμ0 := (stressMu_pos_le_one' (relR a (b.removal α) i j)).1.le
    have hψ := stressPsi_bounds' (relV a (b.removal α) i j)
    calc stressMu (relR a (b.removal α) i j) * stressPsi (relV a (b.removal α) i j) *
          ∫ u in Icc (0 : ℝ) 1, nominalBumpAtChord Tn a b α (b.removal α) i j u
        ≤ stressMu (relR a (b.removal α) i j) * 1 :=
          mul_le_mul (mul_le_of_le_one_right hμ0 hψ.2) hI1 hI0 hμ0
      _ = stressMu (relR a (b.removal α) i j) := mul_one _
      _ ≤ 2 / Tn := hμ
      _ ≤ _ := le_add_of_nonneg_left hE0

/-- (R4 nominal) Counting the jumps at the nominal scale `Tn ≥ p.T`, `k ≤ Tn`:
`∑_α nominalRemovalJump ≤ C (λ k² + λ k ∑_α nominalRemovedValue)`. Copy of `removal_jump_count`. -/
theorem removal_jump_count_nominal :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n) (Tn : ℝ), StressData p a →
      (p.k : ℝ) ≤ Tn → p.T ≤ Tn →
      ∀ (m : ℝ → Finset (Fin n)) (b : RemovableBumps), b.m ≤ p.k → (∀ α, b.removal α ∈ Icc 0 p.T) →
      ∑ α, nominalRemovalJump Tn p a m b α ≤
        C * (p.lam * (p.k : ℝ) ^ 2 + p.lam * p.k * ∑ α, nominalRemovedValue Tn p a m b α) := by
  refine ⟨Real.exp 23 + 2, by positivity, ?_⟩
  intro n p a Tn hd hkT hpT m b hbm hb
  obtain ⟨-, hk, hT0, -, -, -, -, hlam, -⟩ := hd.valid
  have hk1 : (1:ℝ) ≤ p.k := by exact_mod_cast hk
  have hk0 : (0:ℝ) ≤ p.k := by positivity
  have hTn : 0 < Tn := by linarith
  have hT1 : 1 ≤ Tn := by linarith
  have hcardU : ∀ s : Finset (Fin n), (s.card : ℝ) ≤ p.k := fun s => by
    have : s.card ≤ p.k := (Finset.card_le_univ s).trans (by simpa using hd.count)
    exact_mod_cast this
  have hc0 : (0:ℝ) ≤ 2 / Tn := by positivity
  have hper : ∀ α : Fin b.m, nominalRemovalJump Tn p a m b α ≤
      p.lam * ((p.k:ℝ) * (Real.exp 23 * nominalRemovedValue Tn p a m b α) +
        (p.k:ℝ) * (((m (b.removal α)).card : ℝ) * (2 / Tn))) := by
    intro α
    have h1 : ∑ i ∈ m (b.removal α), ∑ j ∈ (m (b.removal α)).filter (fun j => i < j),
        stressMu (relR a (b.removal α) i j) * stressPsi (relV a (b.removal α) i j) *
          ∫ u in Icc (0 : ℝ) 1, nominalBumpAtChord Tn a b α (b.removal α) i j u ≤
        ∑ i ∈ m (b.removal α), ∑ j ∈ (m (b.removal α)).filter (fun j => i < j),
          (Real.exp 23 * positiveBump (freeCoordinate Tn (b.removal α) (a.x (b.removal α) i, a.v (b.removal α) i) -
            b.center α) + 2 / Tn) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        removal_pair_bound_nom Tn p a b α i j hTn hT1 hpT (hb α).1 (hb α).2
    have h2 : ∀ i ∈ m (b.removal α), ∑ j ∈ (m (b.removal α)).filter (fun j => i < j),
          (Real.exp 23 * positiveBump (freeCoordinate Tn (b.removal α) (a.x (b.removal α) i, a.v (b.removal α) i) -
            b.center α) + 2 / Tn) ≤
        (p.k:ℝ) * (Real.exp 23 * positiveBump (freeCoordinate Tn (b.removal α) (a.x (b.removal α) i, a.v (b.removal α) i) -
            b.center α) + 2 / Tn) := by
      intro i _
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcardU _)
        (add_nonneg (mul_nonneg (Real.exp_pos _).le (positiveBump_nonneg' _)) hc0)
    have h3 : ∑ i ∈ m (b.removal α), (p.k:ℝ) * (Real.exp 23 * positiveBump (freeCoordinate Tn (b.removal α) (a.x (b.removal α) i, a.v (b.removal α) i) -
            b.center α) + 2 / Tn) =
        (p.k:ℝ) * (Real.exp 23 * nominalRemovedValue Tn p a m b α) +
          (p.k:ℝ) * (((m (b.removal α)).card : ℝ) * (2 / Tn)) := by
      unfold nominalRemovedValue
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      ring
    unfold nominalRemovalJump
    refine (mul_le_mul_of_nonneg_left (h1.trans (Finset.sum_le_sum h2)) hlam.le).trans ?_
    rw [h3]
  have hper2 : ∀ α : Fin b.m, nominalRemovalJump Tn p a m b α ≤
      p.lam * (p.k:ℝ) * Real.exp 23 * nominalRemovedValue Tn p a m b α + p.lam * (p.k:ℝ)^2 * (2 / Tn) := by
    intro α
    refine (hper α).trans ?_
    have h5 : (p.k:ℝ) * (((m (b.removal α)).card : ℝ) * (2 / Tn)) ≤ (p.k:ℝ) * ((p.k:ℝ) * (2 / Tn)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcardU _) hc0) hk0
    have h7 : p.lam * ((p.k:ℝ) * (Real.exp 23 * nominalRemovedValue Tn p a m b α) +
        (p.k:ℝ) * (((m (b.removal α)).card : ℝ) * (2 / Tn))) ≤
        p.lam * ((p.k:ℝ) * (Real.exp 23 * nominalRemovedValue Tn p a m b α) + (p.k:ℝ) * ((p.k:ℝ) * (2 / Tn))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h5) hlam.le
    refine h7.trans (le_of_eq ?_)
    ring
  have hS0 : 0 ≤ ∑ α, nominalRemovedValue Tn p a m b α :=
    Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun i _ => positiveBump_nonneg' _
  have hsumB : ∑ α, nominalRemovalJump Tn p a m b α ≤
      p.lam * (p.k:ℝ) * Real.exp 23 * ∑ α, nominalRemovedValue Tn p a m b α +
        (b.m:ℝ) * (p.lam * (p.k:ℝ)^2 * (2 / Tn)) := by
    refine (Finset.sum_le_sum fun α _ => hper2 α).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hbm' : (b.m:ℝ) ≤ p.k := by exact_mod_cast hbm
  have hcub : (b.m:ℝ) * (p.lam * (p.k:ℝ)^2 * (2 / Tn)) ≤
      (p.k:ℝ) * (p.lam * (p.k:ℝ)^2 * (2 / Tn)) :=
    mul_le_mul_of_nonneg_right hbm' (by positivity)
  have h8 : (p.k:ℝ) * (p.lam * (p.k:ℝ)^2 * (2 / Tn)) ≤ 2 * p.lam * (p.k:ℝ)^2 := by
    have hkT' : (p.k:ℝ) / Tn ≤ 1 := (div_le_one hTn).2 hkT
    have e : (p.k:ℝ) * (p.lam * (p.k:ℝ)^2 * (2 / Tn)) = (2 * p.lam * (p.k:ℝ)^2) * ((p.k:ℝ) / Tn) := by
      ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) hkT'
  have e2 : p.lam * (p.k:ℝ) * Real.exp 23 * ∑ α, nominalRemovedValue Tn p a m b α =
      Real.exp 23 * (p.lam * (p.k:ℝ) * ∑ α, nominalRemovedValue Tn p a m b α) := by ring
  have hfin : ∑ α, nominalRemovalJump Tn p a m b α ≤
      Real.exp 23 * (p.lam * (p.k:ℝ) * ∑ α, nominalRemovedValue Tn p a m b α) + 2 * (p.lam * (p.k:ℝ)^2) := by
    linarith [hsumB, hcub, h8, e2]
  have hA : 0 ≤ Real.exp 23 * (p.lam * (p.k:ℝ)^2) := by positivity
  have hB : 0 ≤ p.lam * (p.k:ℝ) * ∑ α, nominalRemovedValue Tn p a m b α := mul_nonneg (by positivity) hS0
  have hexp : (Real.exp 23 + 2) * (p.lam * (p.k:ℝ)^2 + p.lam * p.k * ∑ α, nominalRemovedValue Tn p a m b α) =
      Real.exp 23 * (p.lam * (p.k:ℝ)^2) + 2 * (p.lam * (p.k:ℝ)^2) +
        Real.exp 23 * (p.lam * (p.k:ℝ) * ∑ α, nominalRemovedValue Tn p a m b α) +
        2 * (p.lam * p.k * ∑ α, nominalRemovedValue Tn p a m b α) := by ring
  rw [hexp]
  nlinarith [hfin, hA, hB]

end RepulsiveChaos.StressRest
end
