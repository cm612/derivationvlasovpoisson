module

public import RieszChaos.ProofsB.S9.Velocity.MicJVelShellSum
public import RieszChaos.ProofsB.S9.MicJSpatialShellBound

/-!
# S9 velocity shell: final assembly of `MicJVelocityShellBound`

Fixed-row estimate (for each of the two prediction rows) and the full
`RieszChaos.MicJVelocityShellBound` structure of `MicJWeightedAux.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

set_option maxHeartbeats 790000 in
/-- Fixed-row velocity shell bound: the dyadic velocity-shell sum of the
`eq:J` second integrand is bounded by a constant (hence by `C N^η`). -/
theorem micJVel_row_bound
    (hbase : BaseProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hα : IsRieszExponent α)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd2 : (row.d : ℝ) ≤ 2 - α)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval →
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase, ∀ ζ : Pos,
          ∫ u in (0 : ℝ)..(signH row N),
            (∫ z' : Phase,
              predictionJCoeff row N lval flow.Φ s z z' u *
              ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s))
            ≤ C * (N : ℝ) ^ η := by
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hd1 : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hd12 : (row.d : ℝ) < 1 / 2 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hα1 : 1 < α := hα.1
  have hα3 : α < 3 := hα.2
  have hdα : α ≤ 2 - (row.d : ℝ) := by linarith
  obtain ⟨h0w, Cw, hh0wpos, hCw0, hshl⟩ :=
    micJ_shl_constants hbase flow hframe hα hrow hd2
  have hweighted : ∀ r h s u : ℝ, 0 < r → r ≤ h → 0 < h → h ≤ h0w →
      s ∈ Set.Icc (0 : ℝ) T → 0 ≤ u → u ≤ h → ∀ (ζ : Pos) (zi : Phase),
        ∫⁻ zj : Phase, ENNReal.ofReal
            (Set.indicator {zj : Phase |
                ‖position (flow.Φ (s + u) s zi) - position (flow.Φ (s + u) s zj)‖ ≤ 2 * r}
              (fun zj => ‖rieszKernel α (position zj - ζ)‖) zj)
          ∂(vlasovMeasure f s)
          ≤ ENNReal.ofReal (Cw * r ^ 3 * (r + u) ^ (-2 + (row.d : ℝ))) := by
    intro r h s u hr hrh hh hh0 hs hu0 huh ζ zi
    exact hshl r hr (le_trans hrh hh0) s hs u hu0 (le_trans huh hh0) ζ zi
  obtain ⟨Cv, hCv0, u₀, hu0pos, hu0le1, hcoord⟩ :=
    micJVel_coord_change_bound (f := f) (α := α) (T := T) (d := (row.d : ℝ))
      hbase hframe hα1 hα3 hd0 hdα
  have ha_pos : 0 < micJVelA row := micJVelA_pos hrow
  have hr0 : 0 ≤ (1 / 2 : ℝ) ^ (micJVelA row) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (1 / 2 : ℝ) ^ (micJVelA row) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) ha_pos
  have hinv_nn : 0 ≤ (1 - (1 / 2 : ℝ) ^ (micJVelA row))⁻¹ :=
    inv_nonneg.mpr (by linarith)
  have hCst0 : 0 ≤ micJVelShellConst row Cv Cw :=
    micJVelShellConst_nonneg (row := row) hd1 hCv0 hCw0
  let Crow : ℝ := micJVelShellConst row Cv Cw * (1 - (1 / 2 : ℝ) ^ (micJVelA row))⁻¹
  have hCrow0 : 0 ≤ Crow := mul_nonneg hCst0 hinv_nn
  refine ⟨Crow, hCrow0, ?_⟩
  have hp : 0 < predictionP row := predictionP_pos_s1 hd1
  have hCrpos : 0 < (3 / 2 : ℝ) * (2 : ℝ) ^ (predictionP row) := by
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (predictionP row)
    positivity
  have hEv_u0 : ∀ᶠ N : ℕ in atTop, signH row N ≤ u₀ :=
    micJ_eventually_signH_le hrow hu0pos
  have hEv_h0w : ∀ᶠ N : ℕ in atTop,
      ((3 / 2 : ℝ) * (2 : ℝ) ^ (predictionP row)) * signH row N ≤ h0w := by
    have hRpos : 0 < h0w / ((3 / 2 : ℝ) * (2 : ℝ) ^ (predictionP row)) :=
      div_pos hh0wpos hCrpos
    filter_upwards [micJ_eventually_signH_le hrow hRpos] with N hN
    have hN' := (le_div_iff₀ hCrpos).mp hN
    nlinarith [hN']
  have hEv_small : ∀ᶠ N : ℕ in atTop,
      3 * (2 : ℝ) ^ (predictionP row) * signH row N ≤ 1 / 4 := by
    have hcoefpos : 0 < 3 * (2 : ℝ) ^ (predictionP row) := by
      have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (predictionP row)
      positivity
    have hRpos : 0 < (1 / 4) / (3 * (2 : ℝ) ^ (predictionP row)) := by positivity
    filter_upwards [micJ_eventually_signH_le hrow hRpos] with N hN
    have hN' := (le_div_iff₀ hcoefpos).mp hN
    nlinarith [hN']
  filter_upwards [eventually_ge_atTop 1, hEv_u0, hEv_h0w, hEv_small] with
    N hN hsign_u0 hsign_h0w hsign_small
  intro lval hlval s hs z ζ
  have hlpos : 0 < lval := by
    rcases hlval with h | h <;> rw [h]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hlh : lval ≤ signH row N := by
    rcases hlval with h | h <;> rw [h]
    · exact signB_le_signH row hrow hN
    · exact signBPrime_le_signH row hrow hN
  have hhle1 : signH row N ≤ 1 := signH_le_one' row hrow hN
  have houter := micJVel_outer_eq_tsum (f := f) flow hbase hα hrow hd1 hN hlpos hlh hs z ζ
  rw [houter]
  let B : ℕ → ℝ := fun k => micJVelShellConst row Cv Cw *
    (micJVelC row lval k) ^ (2 * (row.d : ℝ)) *
    (micJVelU k) ^ ((1 - 2 * (row.d : ℝ)) / (2 - (row.d : ℝ)))
  have hBnn : ∀ k, 0 ≤ B k := by
    intro k
    exact mul_nonneg (mul_nonneg hCst0 (Real.rpow_nonneg (micJVelC_pos hlpos k).le _))
      (Real.rpow_nonneg (micJVelU_pos k).le _)
  have hper : ∀ k : ℕ,
      ∫ u in (0 : ℝ)..(signH row N),
        micJVelShellTerm (f := f) flow row N lval s z ζ k u ≤ B k := by
    intro k
    by_cases hUge : predictionTheta row N lval ≤ micJVelU k
    · exact micJVel_shell_term_bound (flow := flow) (hbase := hbase) (hframe := hframe)
        (hα1 := hα1) (hα3 := hα3) (row := row) (hrow := hrow) (N := N) (hN := hN)
        (lval := lval) (hlval := hlval) (Cv := Cv) (hCv0 := hCv0) (u₀ := u₀)
        (hu0pos := hu0pos) (hcoord := hcoord) (Cw := Cw) (hCw0 := hCw0)
        (h0w := h0w) (hh0wpos := hh0wpos) (hweighted := hweighted) (s := s) (hs := hs)
        (z := z) (ζ := ζ) (k := k) (hu0h := hsign_u0) (hh0w := hsign_h0w)
        (hsmall := hsign_small) (hUge := hUge)
    · have hgt : micJVelU k < predictionTheta row N lval := lt_of_not_ge hUge
      have hfun0 : (fun u : ℝ => micJVelShellTerm (f := f) flow row N lval s z ζ k u) =
          fun _ => 0 := by
        funext u
        exact micJVel_shellTerm_eq_zero_of_theta_gt (f := f) flow row hd1 hN hlpos hlh s z ζ k hgt
      rw [hfun0]
      simpa using hBnn k
  have hBsum : Summable B := by
    have h := micJVel_shell_majorant_summable (row := row) hrow hlpos (micJVelShellConst row Cv Cw)
    simpa [B] using h
  have hint_sum : Summable (fun k : ℕ =>
      ∫ u in (0 : ℝ)..(signH row N),
        micJVelShellTerm (f := f) flow row N lval s z ζ k u) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => hper k) hBsum
    exact intervalIntegral.integral_nonneg (signH_pos' row hN).le
      (fun u _ => micJVelShellTerm_nonneg (f := f) flow row hrow hN hlpos s z ζ k u)
  have hsum_le := Summable.tsum_le_tsum (fun k => hper k) hint_sum hBsum
  have hB_eq : B = fun k : ℕ => micJVelShellConst row Cv Cw *
      lval ^ (2 * (row.d : ℝ)) * ((1 / 2 : ℝ) ^ (micJVelA row)) ^ k := by
    funext k
    dsimp only [B]
    calc micJVelShellConst row Cv Cw * (micJVelC row lval k) ^ (2 * (row.d : ℝ)) *
          (micJVelU k) ^ ((1 - 2 * (row.d : ℝ)) / (2 - (row.d : ℝ)))
        = micJVelShellConst row Cv Cw *
            ((micJVelC row lval k) ^ (2 * (row.d : ℝ)) *
              (micJVelU k) ^ ((1 - 2 * (row.d : ℝ)) / (2 - (row.d : ℝ)))) := by ring
      _ = micJVelShellConst row Cv Cw *
            (lval ^ (2 * (row.d : ℝ)) * (micJVelU k) ^ (micJVelA row)) := by
            rw [micJVelC_rpow_mul row hlpos k]
      _ = micJVelShellConst row Cv Cw * lval ^ (2 * (row.d : ℝ)) *
            ((1 / 2 : ℝ) ^ (micJVelA row)) ^ k := by
            rw [micJVelU_rpow_A row k]; ring
  have hlval_le1 : lval ≤ 1 := le_trans hlh hhle1
  have hlpow_le1 : lval ^ (2 * (row.d : ℝ)) ≤ 1 :=
    Real.rpow_le_one hlpos.le hlval_le1 (by linarith [hd0])
  have htsum_B : ∑' k : ℕ, B k =
      micJVelShellConst row Cv Cw * lval ^ (2 * (row.d : ℝ)) *
        (1 - (1 / 2 : ℝ) ^ (micJVelA row))⁻¹ := by
    rw [hB_eq]
    rw [show (fun k : ℕ => micJVelShellConst row Cv Cw * lval ^ (2 * (row.d : ℝ)) *
        ((1 / 2 : ℝ) ^ (micJVelA row)) ^ k) =
        fun k => (micJVelShellConst row Cv Cw * lval ^ (2 * (row.d : ℝ))) *
          ((1 / 2 : ℝ) ^ (micJVelA row)) ^ k from rfl]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have hB_le_Crow : ∑' k : ℕ, B k ≤ Crow := by
    calc ∑' k : ℕ, B k
        = micJVelShellConst row Cv Cw * lval ^ (2 * (row.d : ℝ)) *
            (1 - (1 / 2 : ℝ) ^ (micJVelA row))⁻¹ := htsum_B
      _ ≤ micJVelShellConst row Cv Cw * 1 *
            (1 - (1 / 2 : ℝ) ^ (micJVelA row))⁻¹ := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlpow_le1 hCst0) hinv_nn
      _ = Crow := by
            dsimp only [Crow]; ring
  calc ∑' k : ℕ, ∫ u in (0 : ℝ)..(signH row N),
        micJVelShellTerm (f := f) flow row N lval s z ζ k u
      ≤ ∑' k : ℕ, B k := hsum_le
    _ ≤ Crow := hB_le_Crow
    _ ≤ Crow * (N : ℝ) ^ η := by
        have hNpow : 1 ≤ (N : ℝ) ^ η :=
          Real.one_le_rpow (by exact_mod_cast hN) hη.le
        simpa using mul_le_mul_of_nonneg_left hNpow hCrow0

/-- Full velocity-shell bound for any Riesz exponent satisfying the row
condition `d ≤ 2 - α` for both rows. -/
theorem micJVelocityShellBound_proved
    (hbase : BaseProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hα : IsRieszExponent α)
    (hd2 : ∀ row : ScalesRow, IsSignScaleRow row → (row.d : ℝ) ≤ 2 - α) :
    MicJVelocityShellBound α T f flow := by
  constructor
  intro η hη
  obtain ⟨Cs, hCs0, hCsev⟩ :=
    micJVel_row_bound hbase flow hframe hα (Or.inl rfl) (hd2 _ (Or.inl rfl)) η hη
  obtain ⟨Cc, hCc0, hCcev⟩ :=
    micJVel_row_bound hbase flow hframe hα (Or.inr rfl) (hd2 _ (Or.inr rfl)) η hη
  refine ⟨max Cs Cc, le_max_of_le_left hCs0, ?_⟩
  filter_upwards [hCsev, hCcev] with N hNs hNc
  intro row hrow lval hlval s hs z ζ
  rcases hrow with rfl | rfl
  · have h := hNs lval hlval s hs z ζ
    refine le_trans (by simpa [predictionJCoeff] using h) ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  · have h := hNc lval hlval s hs z ζ
    refine le_trans (by simpa [predictionJCoeff] using h) ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-- Version of `micJVelocityShellBound_proved` under the paper's exponent range
`1 < α ≤ maxSubcriticalAlpha = 1927/1000`. -/
theorem micJVelocityShellBound_proved_of_maxSubcriticalAlpha
    (hbase : BaseProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha) :
    MicJVelocityShellBound α T f flow := by
  have hα : IsRieszExponent α := by
    refine ⟨hα1, ?_⟩
    rw [maxSubcriticalAlpha_eq] at hαmax
    norm_num at hαmax ⊢
    linarith
  refine micJVelocityShellBound_proved hbase flow hframe hα ?_
  intro row hrow
  have hdrow : (row.d : ℝ) ≤ (73 : ℝ) / 1000 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  rw [maxSubcriticalAlpha_eq] at hαmax
  linarith

end RieszChaos
