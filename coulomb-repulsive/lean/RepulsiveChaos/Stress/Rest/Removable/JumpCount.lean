module

public import RepulsiveChaos.Stress.Rest.Removable.JumpGeom
public import RepulsiveChaos.Stress.Rest.Removable.Packing
public import RepulsiveChaos.Stress.Rest.Growing.Defs

/-! # Removable work: jump terms (blueprint `R4`, `removal_jump_count`).

The definitions `bumpAtChord`, `removalJump`, `removedValue` are those of the blueprint file
`harness/blueprint/lean/StressRest.lean`, transcribed into the `RepulsiveChaos` namespace. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Finset

/-- `β_α` evaluated in free coordinates at the chord point at time `t`. -/
noncomputable def bumpAtChord {n : ℕ} (p : StressParams) (a : StressPaths n) (b : RemovableBumps) (α : Fin b.m) (t : ℝ)
    (i j : Fin n) (u : ℝ) : ℝ :=
  positiveBump (freeCoordinate p.T t (chordPt a t i j u) - b.center α)

/-- Jump cost at the removal `α` (`C λ μ(r) ψ(w) ∫β` summed over the pairs present). -/
noncomputable def removalJump {n : ℕ} (p : StressParams) (a : StressPaths n) (m : ℝ → Finset (Fin n)) (b : RemovableBumps)
    (α : Fin b.m) : ℝ :=
  p.lam * ∑ i ∈ m (b.removal α), ∑ j ∈ (m (b.removal α)).filter (fun j => i < j),
    stressMu (relR a (b.removal α) i j) * stressPsi (relV a (b.removal α) i j) *
      ∫ u in Icc (0 : ℝ) 1, bumpAtChord p a b α (b.removal α) i j u

/-- Removed value of the majorant: `β_α` at the labels present at their removal. -/
noncomputable def removedValue {n : ℕ} (p : StressParams) (a : StressPaths n) (m : ℝ → Finset (Fin n)) (b : RemovableBumps)
    (α : Fin b.m) : ℝ :=
  ∑ i ∈ m (b.removal α), positiveBump (freeCoordinate p.T (b.removal α) (a.x (b.removal α) i, a.v (b.removal α) i) -
    b.center α)

theorem positiveBump_nonneg' (w : Phase) : 0 ≤ positiveBump w := by
  unfold positiveBump; exact (Real.exp_pos _).le

theorem positiveBump_le_one' (w : Phase) : positiveBump w ≤ 1 := by
  unfold positiveBump
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.sqrt_nonneg _))

/-- An integral over `[0,1]` of a function bounded pointwise by `K ≥ 0` is `≤ K`. -/
theorem int_Icc01_le (f : ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hf : ∀ u ∈ Icc (0:ℝ) 1, f u ≤ K) :
    ∫ u in Icc (0:ℝ) 1, f u ≤ K := by
  by_cases hint : IntegrableOn f (Icc (0:ℝ) 1)
  · calc ∫ u in Icc (0:ℝ) 1, f u ≤ ∫ _u in Icc (0:ℝ) 1, K :=
          setIntegral_mono_on hint integrableOn_const measurableSet_Icc hf
      _ = K := by rw [setIntegral_const]; simp
  · rw [integral_undef hint]; exact hK

theorem stressPsi_bounds' (w : Pos) : 0 ≤ stressPsi w ∧ stressPsi w ≤ 1 := by
  unfold stressPsi
  obtain ⟨h0, h1⟩ := smoothSwitch_mem_Icc (‖w‖ - 10)
  constructor <;> linarith

theorem stressPsi_zero_of' (w : Pos) (h : 11 ≤ ‖w‖) : stressPsi w = 0 := by
  unfold stressPsi
  have hs : smoothSwitch (‖w‖ - 10) = 1 := by
    unfold smoothSwitch
    rw [if_neg (not_le.2 (show (0:ℝ) < ‖w‖ - 10 by linarith)), if_pos (show (1:ℝ) ≤ ‖w‖ - 10 by linarith)]
  rw [hs]; ring

theorem stressMu_pos_le_one' (r : ℝ) : 0 < stressMu r ∧ stressMu r ≤ 1 := by
  unfold stressMu
  have hs := smoothSwitch_mem_Icc (r - 1)
  have hprod : 0 ≤ smoothSwitch (r - 1) * (r - 1) := by
    rcases le_total (r - 1) 0 with h | h
    · have h0 : smoothSwitch (r - 1) = 0 := by unfold smoothSwitch; rw [if_pos h]
      rw [h0, zero_mul]
    · exact mul_nonneg hs.1 h
  have hpos : 0 < 1 + smoothSwitch (r - 1) * (r - 1) := by linarith
  exact ⟨inv_pos.2 hpos, inv_le_one_of_one_le₀ (by linarith)⟩

theorem stressMu_le_two_div' (r : ℝ) (hr : 1 ≤ r) : stressMu r ≤ 2 / r := by
  rcases le_total r 2 with h2 | h2
  · have h1 := (stressMu_pos_le_one' r).2
    have : 1 ≤ 2 / r := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  · have hs : smoothSwitch (r - 1) = 1 := by
      unfold smoothSwitch
      rw [if_neg (not_le.2 (show (0:ℝ) < r - 1 by linarith)), if_pos (show (1:ℝ) ≤ r - 1 by linarith)]
    unfold stressMu
    rw [hs, one_mul]
    have e : 1 + (r - 1) = r := by ring
    rw [e, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by linarith)

/-- Pointwise chord bound: `β(chord) ≤ e^{23} β(z_i)` for pairs with `r ≤ T`, `|Δv| < 11`. -/
theorem bumpAtChord_le' {n : ℕ} (p : StressParams) (a : StressPaths n) (b : RemovableBumps) (α : Fin b.m)
    (t : ℝ) (i j : Fin n) (u : ℝ) (hT : 0 < p.T) (ht0 : 0 ≤ t) (htT : t ≤ p.T) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hr : relR a t i j ≤ p.T) (hv : ‖relV a t i j‖ < 11) :
    bumpAtChord p a b α t i j u ≤
      Real.exp 23 * positiveBump (freeCoordinate p.T t (a.x t i, a.v t i) - b.center α) := by
  unfold bumpAtChord
  have hfd : phaseEuclideanNorm (freeCoordinate p.T t (chordPt a t i j u) -
      freeCoordinate p.T t (a.x t i, a.v t i)) ≤ 23 :=
    free_diff_phaseE_le (a.x t i) (a.x t j) (a.v t i) (a.v t j) p.T t u hT ht0 htT hu0 hu1 hr hv
  calc positiveBump (freeCoordinate p.T t (chordPt a t i j u) - b.center α)
      = positiveBump ((freeCoordinate p.T t (a.x t i, a.v t i) - b.center α) +
          (freeCoordinate p.T t (chordPt a t i j u) - freeCoordinate p.T t (a.x t i, a.v t i))) := by
        congr 1; abel
    _ ≤ Real.exp (phaseEuclideanNorm (freeCoordinate p.T t (chordPt a t i j u) -
          freeCoordinate p.T t (a.x t i, a.v t i))) *
          positiveBump (freeCoordinate p.T t (a.x t i, a.v t i) - b.center α) := positiveBump_add_le _ _
    _ ≤ Real.exp 23 * positiveBump (freeCoordinate p.T t (a.x t i, a.v t i) - b.center α) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hfd) (positiveBump_nonneg' _)

/-- One pair at a removal: `μ ψ ∫β ≤ e^{23} β(z_i) + 2/T`. -/
theorem removal_pair_bound {n : ℕ} (p : StressParams) (a : StressPaths n) (b : RemovableBumps) (α : Fin b.m)
    (i j : Fin n) (hT : 0 < p.T) (hT1 : 1 ≤ p.T) (ht0 : 0 ≤ b.removal α) (htT : b.removal α ≤ p.T) :
    stressMu (relR a (b.removal α) i j) * stressPsi (relV a (b.removal α) i j) *
      ∫ u in Icc (0 : ℝ) 1, bumpAtChord p a b α (b.removal α) i j u ≤
    Real.exp 23 * positiveBump (freeCoordinate p.T (b.removal α) (a.x (b.removal α) i, a.v (b.removal α) i) -
      b.center α) + 2 / p.T := by
  have hB0 := positiveBump_nonneg' (freeCoordinate p.T (b.removal α) (a.x (b.removal α) i, a.v (b.removal α) i) -
      b.center α)
  have hE0 : 0 ≤ Real.exp 23 * positiveBump (freeCoordinate p.T (b.removal α) (a.x (b.removal α) i, a.v (b.removal α) i) -
      b.center α) := mul_nonneg (Real.exp_pos _).le hB0
  have h2T : 0 ≤ 2 / p.T := by positivity
  have hI0 : 0 ≤ ∫ u in Icc (0 : ℝ) 1, bumpAtChord p a b α (b.removal α) i j u :=
    setIntegral_nonneg measurableSet_Icc (fun u _ => positiveBump_nonneg' _)
  by_cases hr : relR a (b.removal α) i j ≤ p.T
  · by_cases hv : ‖relV a (b.removal α) i j‖ < 11
    · have hI' := int_Icc01_le _ _ hE0 (fun u hu =>
        bumpAtChord_le' p a b α (b.removal α) i j u hT ht0 htT hu.1 hu.2 hr hv)
      have hμ := stressMu_pos_le_one' (relR a (b.removal α) i j)
      have hψ := stressPsi_bounds' (relV a (b.removal α) i j)
      have hμψ : stressMu (relR a (b.removal α) i j) * stressPsi (relV a (b.removal α) i j) ≤ 1 := by
        have := mul_le_mul hμ.2 hψ.2 hψ.1 zero_le_one
        linarith
      calc stressMu (relR a (b.removal α) i j) * stressPsi (relV a (b.removal α) i j) *
            ∫ u in Icc (0 : ℝ) 1, bumpAtChord p a b α (b.removal α) i j u
          ≤ ∫ u in Icc (0 : ℝ) 1, bumpAtChord p a b α (b.removal α) i j u :=
            mul_le_of_le_one_left hI0 hμψ
        _ ≤ _ := le_trans hI' (le_add_of_nonneg_right h2T)
    · have hψ0 : stressPsi (relV a (b.removal α) i j) = 0 :=
        stressPsi_zero_of' _ (le_of_not_gt hv)
      rw [hψ0, mul_zero, zero_mul]
      linarith
  · have hr' : p.T < relR a (b.removal α) i j := not_le.1 hr
    have hμ : stressMu (relR a (b.removal α) i j) ≤ 2 / p.T :=
      (stressMu_le_two_div' _ (by linarith)).trans (div_le_div_of_nonneg_left (by norm_num) hT hr'.le)
    have hI1 : ∫ u in Icc (0 : ℝ) 1, bumpAtChord p a b α (b.removal α) i j u ≤ 1 :=
      int_Icc01_le (fun u => bumpAtChord p a b α (b.removal α) i j u) 1 zero_le_one
        (fun u _ => positiveBump_le_one' _)
    have hμ0 := (stressMu_pos_le_one' (relR a (b.removal α) i j)).1.le
    have hψ := stressPsi_bounds' (relV a (b.removal α) i j)
    calc stressMu (relR a (b.removal α) i j) * stressPsi (relV a (b.removal α) i j) *
          ∫ u in Icc (0 : ℝ) 1, bumpAtChord p a b α (b.removal α) i j u
        ≤ stressMu (relR a (b.removal α) i j) * 1 :=
          mul_le_mul (mul_le_of_le_one_right hμ0 hψ.2) hI1 hI0 hμ0
      _ = stressMu (relR a (b.removal α) i j) := mul_one _
      _ ≤ 2 / p.T := hμ
      _ ≤ _ := le_add_of_nonneg_left hE0

/-- (R4) Counting the jumps: (i) pairs with `r > T` contribute `≤ C λ k³ / T ≤ C λ k²` (`μ(r) ≤ 2/r`, `k ≤ T`);
(ii) `r ≤ T` and `ψ ≠ 0` give `‖w‖ ≤ 11`, the chord points stay within phase distance `23` of the `i`-point, and `β`
changes by at most `e^{23}`, so the sum is `≤ C λ k · ∑_α removedValue` (at most `k` partners per label).
Repair: the removal times are assumed to lie in `[0, T]` (part of `RemovableBumps.Valid`); the free-coordinate
bound needs `t ≤ T`. -/
theorem removal_jump_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a → (p.k : ℝ) ≤ p.T →
      ∀ (m : ℝ → Finset (Fin n)) (b : RemovableBumps), b.m ≤ p.k → (∀ α, b.removal α ∈ Icc 0 p.T) →
      ∑ α, removalJump p a m b α ≤ C * (p.lam * (p.k : ℝ) ^ 2 + p.lam * p.k * ∑ α, removedValue p a m b α) := by
  refine ⟨Real.exp 23 + 2, by positivity, ?_⟩
  intro n p a hd hkT m b hbm hb
  obtain ⟨-, hk, hT0, -, -, -, -, hlam, -⟩ := hd.valid
  have hk1 : (1:ℝ) ≤ p.k := by exact_mod_cast hk
  have hk0 : (0:ℝ) ≤ p.k := by positivity
  have hT : 0 < p.T := by linarith
  have hT1 : 1 ≤ p.T := by linarith
  have hcardU : ∀ s : Finset (Fin n), (s.card : ℝ) ≤ p.k := fun s => by
    have : s.card ≤ p.k := (Finset.card_le_univ s).trans (by simpa using hd.count)
    exact_mod_cast this
  have hc0 : (0:ℝ) ≤ 2 / p.T := by positivity
  have hper : ∀ α : Fin b.m, removalJump p a m b α ≤
      p.lam * ((p.k:ℝ) * (Real.exp 23 * removedValue p a m b α) +
        (p.k:ℝ) * (((m (b.removal α)).card : ℝ) * (2 / p.T))) := by
    intro α
    have h1 : ∑ i ∈ m (b.removal α), ∑ j ∈ (m (b.removal α)).filter (fun j => i < j),
        stressMu (relR a (b.removal α) i j) * stressPsi (relV a (b.removal α) i j) *
          ∫ u in Icc (0 : ℝ) 1, bumpAtChord p a b α (b.removal α) i j u ≤
        ∑ i ∈ m (b.removal α), ∑ j ∈ (m (b.removal α)).filter (fun j => i < j),
          (Real.exp 23 * positiveBump (freeCoordinate p.T (b.removal α) (a.x (b.removal α) i, a.v (b.removal α) i) -
            b.center α) + 2 / p.T) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        removal_pair_bound p a b α i j hT hT1 (hb α).1 (hb α).2
    have h2 : ∀ i ∈ m (b.removal α), ∑ j ∈ (m (b.removal α)).filter (fun j => i < j),
          (Real.exp 23 * positiveBump (freeCoordinate p.T (b.removal α) (a.x (b.removal α) i, a.v (b.removal α) i) -
            b.center α) + 2 / p.T) ≤
        (p.k:ℝ) * (Real.exp 23 * positiveBump (freeCoordinate p.T (b.removal α) (a.x (b.removal α) i, a.v (b.removal α) i) -
            b.center α) + 2 / p.T) := by
      intro i _
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcardU _)
        (add_nonneg (mul_nonneg (Real.exp_pos _).le (positiveBump_nonneg' _)) hc0)
    have h3 : ∑ i ∈ m (b.removal α), (p.k:ℝ) * (Real.exp 23 * positiveBump (freeCoordinate p.T (b.removal α) (a.x (b.removal α) i, a.v (b.removal α) i) -
            b.center α) + 2 / p.T) =
        (p.k:ℝ) * (Real.exp 23 * removedValue p a m b α) +
          (p.k:ℝ) * (((m (b.removal α)).card : ℝ) * (2 / p.T)) := by
      unfold removedValue
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      ring
    unfold removalJump
    refine (mul_le_mul_of_nonneg_left (h1.trans (Finset.sum_le_sum h2)) hlam.le).trans ?_
    rw [h3]
  have hper2 : ∀ α : Fin b.m, removalJump p a m b α ≤
      p.lam * (p.k:ℝ) * Real.exp 23 * removedValue p a m b α + p.lam * (p.k:ℝ)^2 * (2 / p.T) := by
    intro α
    refine (hper α).trans ?_
    have h5 : (p.k:ℝ) * (((m (b.removal α)).card : ℝ) * (2 / p.T)) ≤ (p.k:ℝ) * ((p.k:ℝ) * (2 / p.T)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcardU _) hc0) hk0
    have h7 : p.lam * ((p.k:ℝ) * (Real.exp 23 * removedValue p a m b α) +
        (p.k:ℝ) * (((m (b.removal α)).card : ℝ) * (2 / p.T))) ≤
        p.lam * ((p.k:ℝ) * (Real.exp 23 * removedValue p a m b α) + (p.k:ℝ) * ((p.k:ℝ) * (2 / p.T))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h5) hlam.le
    refine h7.trans (le_of_eq ?_)
    ring
  have hS0 : 0 ≤ ∑ α, removedValue p a m b α :=
    Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun i _ => positiveBump_nonneg' _
  have hsumB : ∑ α, removalJump p a m b α ≤
      p.lam * (p.k:ℝ) * Real.exp 23 * ∑ α, removedValue p a m b α +
        (b.m:ℝ) * (p.lam * (p.k:ℝ)^2 * (2 / p.T)) := by
    refine (Finset.sum_le_sum fun α _ => hper2 α).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hbm' : (b.m:ℝ) ≤ p.k := by exact_mod_cast hbm
  have hcub : (b.m:ℝ) * (p.lam * (p.k:ℝ)^2 * (2 / p.T)) ≤
      (p.k:ℝ) * (p.lam * (p.k:ℝ)^2 * (2 / p.T)) :=
    mul_le_mul_of_nonneg_right hbm' (by positivity)
  have h8 : (p.k:ℝ) * (p.lam * (p.k:ℝ)^2 * (2 / p.T)) ≤ 2 * p.lam * (p.k:ℝ)^2 := by
    have hkT' : (p.k:ℝ) / p.T ≤ 1 := (div_le_one hT).2 hkT
    have e : (p.k:ℝ) * (p.lam * (p.k:ℝ)^2 * (2 / p.T)) = (2 * p.lam * (p.k:ℝ)^2) * ((p.k:ℝ) / p.T) := by
      ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) hkT'
  have e2 : p.lam * (p.k:ℝ) * Real.exp 23 * ∑ α, removedValue p a m b α =
      Real.exp 23 * (p.lam * (p.k:ℝ) * ∑ α, removedValue p a m b α) := by ring
  have hfin : ∑ α, removalJump p a m b α ≤
      Real.exp 23 * (p.lam * (p.k:ℝ) * ∑ α, removedValue p a m b α) + 2 * (p.lam * (p.k:ℝ)^2) := by
    linarith [hsumB, hcub, h8, e2]
  have hA : 0 ≤ Real.exp 23 * (p.lam * (p.k:ℝ)^2) := by positivity
  have hB : 0 ≤ p.lam * (p.k:ℝ) * ∑ α, removedValue p a m b α := mul_nonneg (by positivity) hS0
  have hexp : (Real.exp 23 + 2) * (p.lam * (p.k:ℝ)^2 + p.lam * p.k * ∑ α, removedValue p a m b α) =
      Real.exp 23 * (p.lam * (p.k:ℝ)^2) + 2 * (p.lam * (p.k:ℝ)^2) +
        Real.exp 23 * (p.lam * (p.k:ℝ) * ∑ α, removedValue p a m b α) +
        2 * (p.lam * p.k * ∑ α, removedValue p a m b α) := by ring
  rw [hexp]
  nlinarith [hfin, hA, hB]

end RepulsiveChaos
