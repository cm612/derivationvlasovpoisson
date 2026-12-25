module

public import RieszChaos.ProofsB.S10.R0.S10RowsR0Assemble
public import RieszChaos.ProofsB.S10.R0.S10RowsR0Integrable

/-!
# S10 row bounds at `r = 0`: the proved `B1W_mean` and `B0W_mean` fields

`predictionBStar_W_mean_le` proves the exact asymptotic bound
`C N^η (h² b^(1+d) + 1/N)` for the mean row of `B_l^* W^{b,-j}` uniformly
in `lval ∈ {b, b'}`, using the explicit `S9JInput` and the integrated S2
conditional `Q`-closeness.  `B1W_mean_proved`, `B0W_mean_proved` and the
integrability statements specialise this to the two `r = 0` fields of
`S10RowInputs`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-- Elementary real inequality used to absorb the constants of the three
row pieces into `C N^η (h² b^(1+d) + 1/N)`. -/
lemma row_const_ineq {Cf Cw CQ CD Kr h2 b N Nη : ℝ}
    (hCf0 : 0 ≤ Cf) (hCw0 : 0 ≤ Cw) (hCQ0 : 0 ≤ CQ) (hCD0 : 0 ≤ CD)
    (hKr0 : 0 ≤ Kr) (hh2 : 0 ≤ h2) (hh2le : h2 ≤ 1) (hb0 : 0 ≤ b)
    (hN : 0 < N) (hNη0 : 0 ≤ Nη) :
    2 * (Cf * Nη * h2) * CQ * b +
        (2 * CD * (Cw * Nη) + 2 * (Cf * Nη * h2) * Kr) / N ≤
      (2 * Cf * CQ + 2 * CD * Cw + 2 * Cf * Kr) * Nη * (h2 * b + 1 / N) := by
  have hNne : N ≠ 0 := hN.ne'
  have hfac : 2 * (Cf * Nη * h2) * CQ * b +
        (2 * CD * (Cw * Nη) + 2 * (Cf * Nη * h2) * Kr) / N =
      Nη * (2 * Cf * CQ * h2 * b +
        (2 * CD * Cw + 2 * Cf * Kr * h2) / N) := by
    field_simp [hNne]
  have hA : 2 * Cf * CQ * h2 * b +
        (2 * CD * Cw + 2 * Cf * Kr * h2) / N ≤
      (2 * Cf * CQ + 2 * CD * Cw + 2 * Cf * Kr) * (h2 * b + 1 / N) := by
    have h1 : 0 ≤ (2 * CD * Cw) * h2 * b := by positivity
    have h2' : 0 ≤ (2 * Cf * Kr) * h2 * b := by positivity
    have h3 : 0 ≤ (2 * Cf * CQ) / N := by positivity
    have h4 : 0 ≤ (2 * Cf * Kr) * (1 - h2) / N := by
      have : 0 ≤ 1 - h2 := by linarith
      positivity
    have hid :
        (2 * Cf * CQ + 2 * CD * Cw + 2 * Cf * Kr) * (h2 * b + 1 / N) -
          (2 * Cf * CQ * h2 * b + (2 * CD * Cw + 2 * Cf * Kr * h2) / N) =
        (2 * CD * Cw) * h2 * b + (2 * Cf * Kr) * h2 * b +
          (2 * Cf * CQ) / N + (2 * Cf * Kr) * (1 - h2) / N := by
      field_simp [hNne]
      ring
    linarith
  calc 2 * (Cf * Nη * h2) * CQ * b +
        (2 * CD * (Cw * Nη) + 2 * (Cf * Nη * h2) * Kr) / N
      = Nη * (2 * Cf * CQ * h2 * b +
          (2 * CD * Cw + 2 * Cf * Kr * h2) / N) := hfac
    _ ≤ Nη * ((2 * Cf * CQ + 2 * CD * Cw + 2 * Cf * Kr) * (h2 * b + 1 / N)) :=
        mul_le_mul_of_nonneg_left hA hNη0
    _ = (2 * Cf * CQ + 2 * CD * Cw + 2 * Cf * Kr) * Nη * (h2 * b + 1 / N) := by
        ring

set_option maxHeartbeats 700000 in
/-- Exact asymptotic mean-row bound for `B_l^* W^{b,-j}` (`r = 0`),
uniform over the two admissible radii `lval = b, b'`; both the `lintegral`
bound (needed for integrability) and the Bochner integral bound are recorded. -/
theorem predictionBStar_W_mean_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInput α T f χ flow s)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 ≤ N) (i j : Fin N)
      (lval : ℝ), IsS2Radius row N lval →
      (∫⁻ Z : Config N, ENNReal.ofReal
        (predictionRowMean (predictionIndexSet i j)
          (fun k => predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
            (predictionIndexSet i j)
            (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k))
        ∂(productLaw f s N) ≤
        ENNReal.ofReal (C * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹))) ∧
      (∫ Z, predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
        ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  classical
  obtain ⟨Cf, hCf0, hCf_ev⟩ := hS9.eqJ_first row hrow η hη
  obtain ⟨Cw, hCw0, hCw_ev⟩ := hS9.eqJ_weighted row hrow η hη
  obtain ⟨CQ, hCQ0, hCQ_ev⟩ :=
    s2_conditional_Q_close_proved (f := f) hbase hχ hrow hα hd2
  have hd1 : (row.d : ℝ) < 1 := predictionRow_d_lt_one row hrow
  obtain ⟨CD, hCD0, hCD_unif⟩ :=
    predictionQ_sub_rieszKernel_le_uniform hα hχ row hd1
  obtain ⟨Kr, hKr0, hKr_all⟩ := RieszChaos.Proofs.be_K_norm_bound hbase hα
  let Ctot : ℝ := 2 * Cf * CQ + 2 * CD * Cw + 2 * Cf * Kr
  have hCtot0 : 0 ≤ Ctot := by
    dsimp only [Ctot]
    positivity
  refine ⟨Ctot, hCtot0, ?_⟩
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  filter_upwards [hCf_ev, hCw_ev, hCQ_ev] with N hCfN hCwN hCQN
  intro hN i j lval hlval
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hNη0 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hNpos.le η
  have hh2_0 : 0 ≤ (signH row N) ^ 2 := sq_nonneg _
  have hHle1 : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have hHpos : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hh2le : (signH row N) ^ 2 ≤ 1 := by nlinarith [hHpos, hHle1]
  have hlpos_b : 0 < signB row N := signB_pos' row hN
  have hlh_b : signB row N ≤ signH row N := signB_le_signH row hrow hN
  have hbpow0 : 0 ≤ (signB row N) ^ (1 + (row.d : ℝ)) :=
    Real.rpow_nonneg hlpos_b.le _
  let Kf : ℝ := Cf * (N : ℝ) ^ η * (signH row N) ^ 2
  let Kw : ℝ := Cw * (N : ℝ) ^ η
  have hKf0 : 0 ≤ Kf := by
    dsimp only [Kf]
    positivity
  have hKw0 : 0 ≤ Kw := by
    dsimp only [Kw]
    positivity
  have hJf : ∀ z : Phase, ∫ z' : Phase,
      predictionJKernelOffDiag row N lval flow.Φ s z z'
        ∂(vlasovMeasure f s) ≤ Kf := by
    intro z
    dsimp only [Kf]
    exact hCfN lval hlval z
  have hJw : ∀ z : Phase, ∀ ζ : Pos, ∫ z' : Phase,
      predictionJKernelOffDiag row N lval flow.Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s) ≤ Kw := by
    intro z ζ
    dsimp only [Kw]
    exact hCwN lval hlval z ζ
  have hQ : ∀ ξ : Phase, ∫ z : Phase,
      ‖predictionQ α χ row N (signB row N) (ξ.1 - z.1) (ξ.2 - z.2) -
        rieszKernel α (ξ.1 - z.1)‖ ∂(vlasovMeasure f s) ≤
      CQ * (signB row N) ^ (1 + (row.d : ℝ)) := by
    intro ξ
    exact hCQN (signB row N) (Or.inl rfl) s hsprof ξ
  have hCD : ∀ (Y W : Pos),
      ‖predictionQ α χ row N (signB row N) Y W - rieszKernel α Y‖ ≤
        CD * ‖rieszKernel α Y‖ :=
    fun Y W => hCD_unif hN hlpos_b hlh_b Y W
  have hKr : ∀ ζ : Pos,
      Integrable (fun w : Phase => ‖rieszKernel α (position w - ζ)‖)
        (vlasovMeasure f s) ∧
      ∫ w : Phase, ‖rieszKernel α (position w - ζ)‖
        ∂(vlasovMeasure f s) ≤ Kr :=
    fun ζ => hKr_all s hsprof ζ
  have hlint := lintegral_rowMean_BStar_le (α := α) (T := T) (f := f) (χ := χ)
    (i := i) (j := j) hbase hframe hχ hrow hα hs hN hlval
    hCQ0 hKf0 hKw0 hCD0 hKr0 hCD hQ hJf hJw hKr
  have hgoal0 : 0 ≤ Ctot * (N : ℝ) ^ η *
      ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    have hNinv0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
    have hbplus : 0 ≤ (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) +
        (N : ℝ)⁻¹ := add_nonneg (mul_nonneg hh2_0 hbpow0) hNinv0
    exact mul_nonneg (mul_nonneg hCtot0 hNη0) hbplus
  have hlint' :
      ∫⁻ Z : Config N, ENNReal.ofReal
        (predictionRowMean (predictionIndexSet i j)
          (fun k => predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
            (predictionIndexSet i j)
            (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k))
        ∂(productLaw f s N) ≤
      ENNReal.ofReal
        (Ctot * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) +
            (N : ℝ)⁻¹)) := by
    refine le_trans hlint ?_
    apply ENNReal.ofReal_le_ofReal
    have hconst := row_const_ineq (Cf := Cf) (Cw := Cw) (CQ := CQ) (CD := CD)
      (Kr := Kr) (h2 := (signH row N) ^ 2)
      (b := (signB row N) ^ (1 + (row.d : ℝ)))
      (N := (N : ℝ)) (Nη := (N : ℝ) ^ η)
      hCf0 hCw0 hCQ0 hCD0 hKr0 hh2_0 hh2le hbpow0 hNpos hNη0
    simpa [Kf, Kw, Ctot] using hconst
  have hlpos_l : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hmeas : Measurable (fun Z : Config N =>
      predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)) :=
    measurable_predictionRowMean_BStar hχ flow s row N hN hlpos_l i j
  have hnn : ∀ Z : Config N, 0 ≤
      predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k) :=
    fun Z => predictionRowMean_BStar_nonneg row hrow s hN hlval i j Z
  refine ⟨hlint', ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (μ := productLaw f s N)
    (Eventually.of_forall hnn) hmeas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hgoal0 hlint'

/-- The `S10RowInputs.B1W_mean` field (`l = b'`). -/
theorem B1W_mean_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInput α T f χ flow s)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 ≤ N) (i j : Fin N),
      (∫ Z, predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
        ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  obtain ⟨C, hC0, hCev⟩ :=
    predictionBStar_W_mean_le hbase hframe hχ hrow hα hd2 hs hS9 η hη
  exact ⟨C, hC0, hCev.mono fun N hN hNproof i j =>
    (hN hNproof i j (signBPrime row N) (Or.inr rfl)).2⟩

/-- The `S10RowInputs.B0W_mean` field (`l = b`). -/
theorem B0W_mean_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInput α T f χ flow s)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 ≤ N) (i j : Fin N),
      (∫ Z, predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
        ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  obtain ⟨C, hC0, hCev⟩ :=
    predictionBStar_W_mean_le hbase hframe hχ hrow hα hd2 hs hS9 η hη
  exact ⟨C, hC0, hCev.mono fun N hN hNproof i j =>
    (hN hNproof i j (signB row N) (Or.inl rfl)).2⟩

/-- `B_1^* W^{b,-j}` mean row: simultaneous bound and integrability on the
same eventual set. -/
theorem B1W_mean_proved_and_integrable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInput α T f χ flow s)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 ≤ N) (i j : Fin N),
      Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k))
        (productLaw f s N) ∧
      (∫ Z, predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
        ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  obtain ⟨C, hC0, hCev⟩ :=
    predictionBStar_W_mean_le hbase hframe hχ hrow hα hd2 hs hS9 η hη
  refine ⟨C, hC0, hCev.mono fun N hN hNproof i j => ?_⟩
  have hpair := hN hNproof i j (signBPrime row N) (Or.inr rfl)
  exact ⟨predictionBStar_W_mean_integrable hbase hframe hχ hrow hα hs hNproof i j
    (Or.inr rfl), hpair.2⟩

/-- `B_0^* W^{b,-j}` mean row: simultaneous bound and integrability on the
same eventual set. -/
theorem B0W_mean_proved_and_integrable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInput α T f χ flow s)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 ≤ N) (i j : Fin N),
      Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k))
        (productLaw f s N) ∧
      (∫ Z, predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
        ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  obtain ⟨C, hC0, hCev⟩ :=
    predictionBStar_W_mean_le hbase hframe hχ hrow hα hd2 hs hS9 η hη
  refine ⟨C, hC0, hCev.mono fun N hN hNproof i j => ?_⟩
  have hpair := hN hNproof i j (signB row N) (Or.inl rfl)
  exact ⟨predictionBStar_W_mean_integrable hbase hframe hχ hrow hα hs hNproof i j
    (Or.inl rfl), hpair.2⟩

/-- Unconditional integrability of the `B_1^* W^{b,-j}` mean row for every
`N ≥ 1`. -/
theorem B1W_mean_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k))
      (productLaw f s N) :=
  predictionBStar_W_mean_integrable hbase hframe hχ hrow hα hs hN i j (Or.inr rfl)

/-- Unconditional integrability of the `B_0^* W^{b,-j}` mean row for every
`N ≥ 1`. -/
theorem B0W_mean_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signB row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k))
      (productLaw f s N) :=
  predictionBStar_W_mean_integrable hbase hframe hχ hrow hα hs hN i j (Or.inl rfl)

end RieszChaos.ProofsB.S10
