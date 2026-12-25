module
public import RepulsiveChaos.Stress.Rest.Removable.GatedPair
public import RepulsiveChaos.Stress.Rest.Removable.LocalBudgets
public import RepulsiveChaos.Stress.Rest.Growing.TransitionDerivative

/-!
# Part V (assembly): the gated work budget with the jump hypothesis `hJ`

RS27 `scalarKDeriv_norm_le` (wrapper of `scalarKDeriv_plain_le`), RS30 `jump_term_le`,
RS31 `gated_budget_form`. The jump input `hJ : JumpTransition sigma B` is a hypothesis (W1, RS29).
-/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open StressChord

/-- (RS27) Bound of `K'` used in the abstract `G9`: the derivative estimate `scalarKDeriv_plain_le`. -/
theorem scalarKDeriv_norm_le {n : ℕ} {p : StressParams} (hp : p.Valid) (a : StressPaths n) (ha : StressData p a)
    {Cs : ℝ} {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) {Cψ : ℝ}
    (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ) {t : ℝ} (ht : t ∈ Icc 0 p.T) {i j : Fin n} (hij : i ≠ j) :
    ‖scalarKDeriv p g a t i j‖ ≤
      Cψ * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) * Cs +
        stressPsi (relV a t i j) * (Cs / (1 + p.T) + Cs * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) +
          2 * (Cs * ((relR a t i j)⁻¹ * ‖perpV a t i j‖))) :=
  scalarKDeriv_plain_le a ha hg hCψ ht hij

/-- The chord integral of `‖D_v² bump_α‖` is bounded by `Jc` times the nominal bump, times `ψ`
(the last clause of `Packed` integrated over the chord, as in `scalarK_bump_le`). -/
theorem bumpHessSize_le {n m : ℕ} {p : StressParams} (a : StressPaths n) (Tn : ℝ) (c : Fin m → Phase)
    (β : Fin m → Phase → ℝ) {A Jc : ℝ} (hP : Packed p Tn c β A Jc) (α : Fin m) {t : ℝ} (ht : t ∈ Icc 0 p.T)
    (i j : Fin n) :
    bumpHessSize Tn (c α) (β α) a t i j ≤
      Jc * (stressPsi (relV a t i j) *
        ∫ u in Icc (0 : ℝ) 1, positiveBump (freeCoordinate Tn t (chordPt a t i j u) - c α)) := by
  have hcont : Continuous (fun u : ℝ => Jc * positiveBump (freeCoordinate Tn t (chordPt a t i j u) - c α)) := by
    have hfc : Continuous (fun z : Phase => freeCoordinate Tn t z - c α) := by
      unfold freeCoordinate; fun_prop
    exact continuous_const.mul (positiveBump_contDiff.continuous.comp (hfc.comp (chordPt_continuous_u a t i j)))
  have hint : IntegrableOn (fun u : ℝ => Jc * positiveBump (freeCoordinate Tn t (chordPt a t i j u) - c α))
      (Icc (0 : ℝ) 1) := hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hpt : ∀ u : ℝ, ‖velHess (bumpIn Tn (c α) (β α)) t (chordPt a t i j u)‖ ≤
      Jc * positiveBump (freeCoordinate Tn t (chordPt a t i j u) - c α) :=
    fun u => hP.2.2 α t ht (chordPt a t i j u)
  have hI : ∫ u in Icc (0 : ℝ) 1, ‖velHess (bumpIn Tn (c α) (β α)) t (chordPt a t i j u)‖ ≤
      ∫ u in Icc (0 : ℝ) 1, Jc * positiveBump (freeCoordinate Tn t (chordPt a t i j u) - c α) :=
    integral_mono_of_nonneg (ae_of_all _ fun u => norm_nonneg _) hint (ae_of_all _ hpt)
  rw [integral_const_mul] at hI
  unfold bumpHessSize
  have hψ := StressChord.stressPsi_facts.2.1 (relV a t i j)
  refine (mul_le_mul_of_nonneg_left hI hψ.1).trans (le_of_eq ?_)
  ring

/-- (RS30) Jump term against `nominalRemovalJump`: `λ ∑_α ∑_{pairs ∈ M(ρ_α)} μ ‖D_v² bump_α‖-size ≤ Jc ∑_α nominalRemovalJump α`. -/
theorem jump_term_le {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) (Tn : ℝ)
    (b : RemovableBumps) (β : Fin b.m → Phase → ℝ) {A Jc : ℝ} (hρ : ∀ α, b.removal α ∈ Icc 0 p.T)
    (hP : Packed p Tn b.center β A Jc) (hJ : 0 ≤ Jc) (M : ℝ → Finset (Fin n)) :
    p.lam * ∑ α, ∑ i ∈ M (b.removal α), ∑ j ∈ (M (b.removal α)).filter (fun j => i < j),
        stressMu (relR a (b.removal α) i j) *
          bumpHessSize Tn (b.center α) (β α) a (b.removal α) i j ≤
      Jc * ∑ α, nominalRemovalJump Tn p a M b α := by
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  simp only [nominalRemovalJump, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hμ := stressMu_pos_le_one (relR a (b.removal α) i j)
  have hK := bumpHessSize_le a Tn b.center β hP α (hρ α) i j
  have hK' : bumpHessSize Tn (b.center α) (β α) a (b.removal α) i j ≤
      Jc * (stressPsi (relV a (b.removal α) i j) *
        ∫ u in Icc (0 : ℝ) 1, nominalBumpAtChord Tn a b α (b.removal α) i j u) := hK
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK' hμ.1.le) hlam) (le_of_eq ?_)
  ring

/-- The gated scalar is the sum of the alive bumps' scalars. -/
theorem scalarK_gated_alive {n m : ℕ} {p : StressParams} (a : StressPaths n) (Tn : ℝ) (c : Fin m → Phase)
    (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) {A Jc : ℝ} (hP : Packed p Tn c β A Jc) (i j : Fin n) (t : ℝ) :
    scalarK (gatedSum Tn c ρ β) a t i j = ∑ α ∈ aliveAt ρ t, scalarK (bumpIn Tn (c α) (β α)) a t i j := by
  have hK : scalarK (gatedSum Tn c ρ β) a t i j = scalarK (subSum Tn c β (aliveAt ρ t)) a t i j := by
    unfold scalarK hessNN
    simp only [(gated_slice Tn c ρ β t).2]
  rw [hK, scalarK_subSum Tn c β hP.1]

/-- Integrability of the θ-integrand of the gated sum on `[0,T]`. -/
theorem gated_theta_integrableOn {n m : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) (Tn : ℝ)
    (c : Fin m → Phase) (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) {A Jc : ℝ} (hP : Packed p Tn c β A Jc)
    {i j : Fin n} (hij : i ≠ j) :
    IntegrableOn (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
      scalarK (gatedSum Tn c ρ β) a t i j) (Icc 0 p.T) := by
  have hfun : (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
      scalarK (gatedSum Tn c ρ β) a t i j) =
      fun t => ∑ α, (Iio (ρ α)).indicator (fun t => deriv stressTheta (relR a t i j) *
        inner ℝ (relN a t i j) (relV a t i j) * scalarK (bumpIn Tn (c α) (β α)) a t i j) t := by
    funext t
    have h := indicator_alive_sum Set.univ ρ
      (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j))
      (fun α t => scalarK (bumpIn Tn (c α) (β α)) a t i j) t
    simp only [Set.indicator_univ, Set.univ_inter] at h
    rw [scalarK_gated_alive a Tn c ρ β hP i j t]
    exact h
  rw [hfun]
  refine integrable_finsetSum _ (fun α _ => ?_)
  have hs : StressScore p A (bumpIn Tn (c α) (β α)) := by
    have h := hP.2.1 {α}
    rwa [subSum_singleton] at h
  exact ((Y3_continuousOn a ha hs hij).integrableOn_compact isCompact_Icc).indicator measurableSet_Iio

/-- (RS31) The gated work budget with the jump hypothesis `hJ` (W1's `JumpTransition`, RS29). -/
theorem gated_budget_form (sigma B : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B)
    (hJ : JumpTransition sigma B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → ∀ (M : ℝ → Finset (Fin n)), GrowingList p M → ∀ (b : RemovableBumps)
      (β : Fin b.m → Phase → ℝ) (Tn : ℝ) {A Jc : ℝ}, 0 ≤ Jc → (∀ α, b.removal α ∈ Icc 0 p.T) →
      Packed p Tn b.center β A Jc →
      |signedGrowingWork p a M (gatedSum Tn b.center b.removal β)| ≤
        C * (1 + A) * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
          p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal) +
        C * Jc * ∑ α, nominalRemovalJump Tn p a M b α := by
  obtain ⟨C8, hC8, hG8⟩ := gated_remainder sigma B hsigma hsigma' hB
  obtain ⟨C9, hC9, hJ'⟩ := hJ
  have hKp := corrM_pos
  have hKg : 12 * ProfileFamily.Cg ≤ corrM := by
    unfold corrM
    nlinarith [corrK_ge_twelve, (ProfileFamily.one_le : 1 ≤ ProfileFamily.Cg)]
  refine ⟨30 * corrM + C8 + C9, by linarith, ?_⟩
  intro n p a hσ hBx ha M hM b β Tn A Jc hJc hρ hP
  unfold signedGrowingWork
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hA : 0 ≤ A := le_trans (norm_nonneg _) (velHess_norm_le hT (hP.2.1 ∅) ⟨le_rfl, hT⟩ 0)
  have hk0 : (0:ℝ) ≤ p.k := Nat.cast_nonneg _
  have hnk : (n:ℝ) ≤ p.k := Nat.cast_le.2 ha.count
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨-, -, -, hnn, -⟩ := StressRest.budgets_continuous_nonneg p a ha
  obtain ⟨hWn, hTn, hBn, hEn⟩ := hnn p.T ⟨hT, le_rfl⟩
  have hexc : 0 ≤ (excursionBudget p a p.T).toReal := ENNReal.toReal_nonneg
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
      p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal := ⟨_, rfl⟩
  have hlk : 0 ≤ p.lam * (p.k : ℝ) ^ 2 := mul_nonneg hlam (sq_nonneg _)
  have hlB : 0 ≤ p.lam * (budgetB p a p.T + p.k * budgetE a p.T) :=
    mul_nonneg hlam (add_nonneg hBn (mul_nonneg hk0 hEn))
  have hX0 : 0 ≤ X := by rw [hX]; linarith
  have hlkX : p.lam * (p.k : ℝ) ^ 2 ≤ X := by rw [hX]; linarith
  have hTWX : budgetT p a p.T + budgetW p a p.T ≤ X := by rw [hX]; linarith
  have hWX : budgetW p a p.T ≤ X := by rw [hX]; linarith
  have hX8 : p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
      p.lam * (budgetB p a p.T + p.k * budgetE a p.T) ≤ X := by rw [hX]; linarith
  have hJS : 0 ≤ Jc * ∑ α, nominalRemovalJump Tn p a M b α :=
    mul_nonneg hJc (Finset.sum_nonneg fun α _ => nominalRemovalJump_nonneg Tn ha.valid a M b α)
  rw [← hX]
  -- (1) the pointwise four-term split of the gated work
  have hpt : ∀ t : ℝ, ∀ i j : Fin n, dimForce p (relR a t i j) * inner ℝ (relN a t i j)
      (velGrad (gatedSum Tn b.center b.removal β) t (a.x t i, a.v t i) -
        velGrad (gatedSum Tn b.center b.removal β) t (a.x t j, a.v t j)) =
      pieceA p a (gatedSum Tn b.center b.removal β) t i j + pieceK p a (gatedSum Tn b.center b.removal β) t i j +
        pieceC p a (gatedSum Tn b.center b.removal β) t i j + pieceD p a (gatedSum Tn b.center b.removal β) t i j := by
    intro t i j
    have hs := pair_split_pointwise p a (hP.2.1 (aliveAt b.removal t)).2.1
      (hP.2.1 (aliveAt b.removal t)).2.2.1 t i j
    obtain ⟨h1, h2, h3, h4⟩ := pieces_gated p a Tn b.center b.removal β t i j
    rw [h1, h2, h3, h4]
    simp only [(gated_slice Tn b.center b.removal β t).1]
    exact hs
  have hfun : ∀ t : ℝ, (∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j), dimForce p (relR a t i j) *
      inner ℝ (relN a t i j) (velGrad (gatedSum Tn b.center b.removal β) t (a.x t i, a.v t i) -
        velGrad (gatedSum Tn b.center b.removal β) t (a.x t j, a.v t j))) =
      (∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j), pieceA p a (gatedSum Tn b.center b.removal β) t i j) +
      (∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j), pieceK p a (gatedSum Tn b.center b.removal β) t i j) +
      (∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j), pieceC p a (gatedSum Tn b.center b.removal β) t i j) +
      (∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j), pieceD p a (gatedSum Tn b.center b.removal β) t i j) := by
    intro t
    simp only [hpt t, Finset.sum_add_distrib]
  -- (2) integrability of the four pieces
  have iA := memSum_integrableOn' hM (fun i j t => pieceA p a (gatedSum Tn b.center b.removal β) t i j)
    (fun i j hij => (gated_pieces_integrable a ha Tn b.center b.removal β hP hij.ne).1)
  have iK := memSum_integrableOn' hM (fun i j t => pieceK p a (gatedSum Tn b.center b.removal β) t i j)
    (fun i j hij => (gated_pieces_integrable a ha Tn b.center b.removal β hP hij.ne).2.1)
  have iC := memSum_integrableOn' hM (fun i j t => pieceC p a (gatedSum Tn b.center b.removal β) t i j)
    (fun i j hij => (gated_pieces_integrable a ha Tn b.center b.removal β hP hij.ne).2.2.1)
  have iD := memSum_integrableOn' hM (fun i j t => pieceD p a (gatedSum Tn b.center b.removal β) t i j)
    (fun i j hij => (gated_pieces_integrable a ha Tn b.center b.removal β hP hij.ne).2.2.2)
  -- (3) the spatial, transverse and fast pieces (local bounds)
  have hl := localScore_gated hP b.removal
  have hbA := local_spatial_term p a ha M hM hl
  have hbC := local_pieceC p a ha M hM hl
  have hbD := local_pieceD p a ha M hM hl
  have hPA : |∫ t in Icc 0 p.T, ∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j),
      pieceA p a (gatedSum Tn b.center b.removal β) t i j| ≤ ProfileFamily.Cg * (A * X) :=
    le_trans hbA (by
      have hc0 : (0:ℝ) ≤ ProfileFamily.Cg * A := mul_nonneg (zero_le_one.trans ProfileFamily.one_le) hA
      nlinarith [mul_le_mul_of_nonneg_left hlkX hc0])
  have hPC : |∫ t in Icc 0 p.T, ∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j),
      pieceC p a (gatedSum Tn b.center b.removal β) t i j| ≤ A * X :=
    le_trans hbC (mul_le_mul_of_nonneg_left hTWX hA)
  have hPD : |∫ t in Icc 0 p.T, ∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j),
      pieceD p a (gatedSum Tn b.center b.removal β) t i j| ≤ A * X :=
    le_trans hbD (mul_le_mul_of_nonneg_left hWX hA)
  -- (4) the kernel piece: per-pair transfer, then the sum form
  have hxK : ∀ i j : Fin n, i < j → IntegrableOn (fun t => pieceK p a (gatedSum Tn b.center b.removal β) t i j)
      (Icc 0 p.T) := fun i j hij => (gated_pieces_integrable a ha Tn b.center b.removal β hP hij.ne).2.1
  have hxθ : ∀ i j : Fin n, i < j → IntegrableOn (fun t => deriv stressTheta (relR a t i j) *
      inner ℝ (relN a t i j) (relV a t i j) * scalarK (gatedSum Tn b.center b.removal β) a t i j) (Icc 0 p.T) :=
    fun i j hij => gated_theta_integrableOn a ha Tn b.center b.removal β hP hij.ne
  have hK1 : ∫ t in Icc 0 p.T, ∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j),
      pieceK p a (gatedSum Tn b.center b.removal β) t i j =
      ∑ i, ∑ j ∈ Finset.Ioi i, ∫ t in Icc 0 p.T, (growingPairSet M p.T i j).indicator
        (fun t => pieceK p a (gatedSum Tn b.center b.removal β) t i j) t :=
    memSum_integral_eq hM (fun i j t => pieceK p a (gatedSum Tn b.center b.removal β) t i j) hxK
  have hθ : ∫ t in Icc 0 p.T, ∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j),
      deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
        scalarK (gatedSum Tn b.center b.removal β) a t i j =
      ∑ i, ∑ j ∈ Finset.Ioi i, ∫ t in Icc 0 p.T, (growingPairSet M p.T i j).indicator
        (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
          scalarK (gatedSum Tn b.center b.removal β) a t i j) t :=
    memSum_integral_eq hM (fun i j t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
      scalarK (gatedSum Tn b.center b.removal β) a t i j) hxθ
  have hpairs : ∑ i, ∑ j ∈ Finset.Ioi i, ∫ t in Icc 0 p.T, (growingPairSet M p.T i j).indicator
        (fun t => pieceK p a (gatedSum Tn b.center b.removal β) t i j) t =
      ∑ i, ∑ j ∈ Finset.Ioi i,
        (entryCost p a Tn b.center b.removal β M i j - removalCost p a Tn b.center b.removal β M i j +
          (∫ t in Icc 0 p.T, (growingPairSet M p.T i j).indicator
            (fun t => correctionC p 1 (relR a t i j) * Kdsum p Tn b.center b.removal β a t i j) t) +
          (corrC0 p) * p.lam * ∫ t in Icc 0 p.T, (growingPairSet M p.T i j).indicator
            (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
              scalarK (gatedSum Tn b.center b.removal β) a t i j) t) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
      pair_transfer_gated a ha Tn b.center b.removal β hρ hP hM (Finset.mem_Ioi.1 hj).ne
  have hKint : ∫ t in Icc 0 p.T, ∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j),
      pieceK p a (gatedSum Tn b.center b.removal β) t i j =
      (∑ i, ∑ j ∈ Finset.Ioi i, entryCost p a Tn b.center b.removal β M i j) -
      (∑ i, ∑ j ∈ Finset.Ioi i, removalCost p a Tn b.center b.removal β M i j) +
      (∑ i, ∑ j ∈ Finset.Ioi i, ∫ t in Icc 0 p.T, (growingPairSet M p.T i j).indicator
        (fun t => correctionC p 1 (relR a t i j) * Kdsum p Tn b.center b.removal β a t i j) t) +
      (corrC0 p) * p.lam * ∫ t in Icc 0 p.T, ∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j),
        deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
          scalarK (gatedSum Tn b.center b.removal β) a t i j := by
    rw [hK1, hθ, hpairs]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  -- (5) bounds on the four pieces of the kernel term
  have hEabs : |∑ i, ∑ j ∈ Finset.Ioi i, entryCost p a Tn b.center b.removal β M i j| ≤ 12 * ProfileFamily.Cg * (A * X) := by
    have hc : (0:ℝ) ≤ 12 * ProfileFamily.Cg * p.lam * A := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans ProfileFamily.one_le)) hlam) hA
    have h1 := pairsum_const_le hc (fun i j => entryCost p a Tn b.center b.removal β M i j)
      (fun i j _ => entry_cost_le a ha Tn b.center b.removal β hP hM i j)
    have hnc : (n:ℝ) * ((n:ℝ) * (12 * ProfileFamily.Cg * p.lam * A)) ≤ (p.k:ℝ) * ((p.k:ℝ) * (12 * ProfileFamily.Cg * p.lam * A)) :=
      mul_le_mul hnk (mul_le_mul_of_nonneg_right hnk hc) (mul_nonneg hn0 hc) hk0
    have hc' : (0:ℝ) ≤ 12 * ProfileFamily.Cg * A := mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans ProfileFamily.one_le)) hA
    nlinarith [h1, hnc, mul_le_mul_of_nonneg_left hlkX hc']
  have hRabs : |∑ i, ∑ j ∈ Finset.Ioi i, removalCost p a Tn b.center b.removal β M i j| ≤
      corrM * Jc * ∑ α, nominalRemovalJump Tn p a M b α :=
    ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)).trans
      (removal_cost_le a ha Tn b β hρ hP hJc hM)
  have hKdabs : |∑ i, ∑ j ∈ Finset.Ioi i, ∫ t in Icc 0 p.T, (growingPairSet M p.T i j).indicator
        (fun t => correctionC p 1 (relR a t i j) * Kdsum p Tn b.center b.removal β a t i j) t| ≤ C8 * (A * X) := by
    have h1 := pairsum_indicator_abs_le (fun i j => growingPairSet M p.T i j)
      (fun i j => growingPairSet_measurable hM i j)
      (fun i j t => correctionC p 1 (relR a t i j) * Kdsum p Tn b.center b.removal β a t i j)
      (fun i j hij => kdsum_integrableOn a ha Tn b.center b.removal β hP (ne_of_lt hij))
    have h2 := hG8 p a hσ hBx ha Tn b.center b.removal β hP
    have h3 : C8 * A * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
        p.lam * (budgetB p a p.T + p.k * budgetE a p.T)) ≤ C8 * A * X :=
      mul_le_mul_of_nonneg_left hX8 (mul_nonneg hC8.le hA)
    exact le_trans h1 (le_trans h2 (by linarith [h3]))
  -- (6) the θ-term against the jump hypothesis, then the jump sum against `nominalRemovalJump`
  have hJ2 := hJ' p a hσ hBx ha M hM Tn b.center b.removal β hρ hP
  rw [← hX] at hJ2
  have hJT := jump_term_le a ha Tn b β hρ hP hJc M
  have hT9 : C9 * (p.lam * ∑ α, ∑ i ∈ M (b.removal α), ∑ j ∈ (M (b.removal α)).filter (fun j => i < j),
      stressMu (relR a (b.removal α) i j) * bumpHessSize Tn (b.center α) (β α) a (b.removal α) i j) ≤
      C9 * (Jc * ∑ α, nominalRemovalJump Tn p a M b α) :=
    mul_le_mul_of_nonneg_left hJT hC9.le
  -- (7) assemble
  rw [integral_four_congr hfun iA iK iC iD, hKint]
  have hCg1 : 1 ≤ ProfileFamily.Cg := ProfileFamily.one_le
  have hk3 : 2 + 13 * ProfileFamily.Cg ≤ 30 * corrM := by linarith
  have e1 : (2 + 13 * ProfileFamily.Cg) * (A * X) ≤ (30 * corrM) * (A * X) :=
    mul_le_mul_of_nonneg_right hk3 (mul_nonneg hA hX0)
  have e2 : corrM * (Jc * ∑ α, nominalRemovalJump Tn p a M b α) ≤
      (30 * corrM) * (Jc * ∑ α, nominalRemovalJump Tn p a M b α) :=
    mul_le_mul_of_nonneg_right (by linarith) hJS
  have hfin : (2 + 13 * ProfileFamily.Cg + C8 + C9) * (A * X) +
      (corrM + C9) * (Jc * ∑ α, nominalRemovalJump Tn p a M b α) ≤
      (30 * corrM + C8 + C9) * (1 + A) * X +
        (30 * corrM + C8 + C9) * Jc * ∑ α, nominalRemovalJump Tn p a M b α := by
    nlinarith [mul_nonneg hC8.le hX0, mul_nonneg hC9.le hX0, mul_nonneg hA hX0,
      mul_nonneg hC8.le hJS, hJS, hX0, mul_nonneg hKp.le hX0, mul_nonneg hKp.le hJS,
      mul_nonneg hC8.le (mul_nonneg hA hX0), mul_nonneg hC9.le (mul_nonneg hA hX0), e1, e2]
  obtain ⟨hJ2a, hJ2b⟩ := abs_le.1 hJ2
  obtain ⟨hEa, hEb⟩ := abs_le.1 hEabs
  obtain ⟨hRa, hRb⟩ := abs_le.1 hRabs
  obtain ⟨hKa, hKb⟩ := abs_le.1 hKdabs
  obtain ⟨hPAa, hPAb⟩ := abs_le.1 hPA
  obtain ⟨hPCa, hPCb⟩ := abs_le.1 hPC
  obtain ⟨hPDa, hPDb⟩ := abs_le.1 hPD
  rw [abs_le]
  constructor <;> linarith [hPAa, hPAb, hPCa, hPCb, hPDa, hPDb, hEa, hEb, hRa, hRb, hKa, hKb,
    hJ2a, hJ2b, hT9, hfin, hX0, hA]

end RepulsiveChaos.StressRest
end
