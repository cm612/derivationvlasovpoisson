module

public import RepulsiveChaos.Stress.Setting
public import RepulsiveChaos.Stress.Rest.Budgets
public import RepulsiveChaos.Stress.Chord.CorrectionAssemble
public import RepulsiveChaos.Stress.Chord.CorrectionDeriv

/-! # Part C (D3a). `stress_action_bound` from the pair and transition bounds.

Upstream of `Stress/Correction.lean`: the pair bound is proved here from `StressChord.pair_correction_bound_of`
and `StressChord.ci_ac_deriv`; the transition bound stays a hypothesis (`htrans`) of `stress_action_bound_of`.
No pressure bound is used. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

/-- The fixed parameter set of the stress section (moved verbatim from `Stress/Correction.lean`, which imports this file). -/
def fixedStressParams (p : StressParams) (D Delta sigma B : ℝ) : Prop :=
  p.D=D ∧ p.delta=Delta ∧ p.sigma=sigma ∧ p.extBound=B

/-- (D5, copied statement) The pair correction bound, proved from `StressChord.pair_correction_bound_of`. -/
theorem pair_correction_bound_chord (sigma B alpha : ℝ)
    (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) (halpha : 0 < alpha) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      p.sigma = sigma → p.extBound = B → StressData p a →
      ∀ (P : CoordinateProj d) H s, speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      (actionFamily p a P H s c).toReal ≤
      C * (p.k + p.lam * (p.k : ℝ) ^ 2 + budgetW p a s + budgetT p a s +
        p.lam * budgetB p a s + chordBudgetU p a P H s c) +
        alpha * (actionFamily p a P H s c).toReal + |transitionIntegral p a P H s c| := by
  exact StressChord.pair_correction_bound_of StressChord.ci_ac_deriv sigma B alpha hsigma hsigma' hB halpha

end RepulsiveChaos

namespace RepulsiveChaos.StressRest
open MeasureTheory Set
open scoped ENNReal

section PartC
variable {n d : ℕ}

/-- (C1) All budget terms are nonnegative, so `k ≤ budgetZ` and every term is `≤ budgetZ`. -/
theorem budgetZ_ge (p : StressParams) (a : StressPaths n) (ha : StressData p a) {s : ℝ}
    (hs : s ∈ Icc 0 p.T) :
    (p.k : ℝ) ≤ budgetZ p a s ∧ 0 ≤ budgetZ p a s ∧ budgetW p a s ≤ budgetZ p a s ∧
      budgetT p a s ≤ budgetZ p a s ∧ p.lam * budgetB p a s ≤ budgetZ p a s ∧
      (excursionBudget p a s).toReal ≤ budgetZ p a s := by
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  obtain ⟨-, -, -, hnn, -⟩ := budgets_continuous_nonneg p a ha
  obtain ⟨hW, hT, hB, -⟩ := hnn s hs
  have hk : (0 : ℝ) ≤ p.k := Nat.cast_nonneg _
  have hEb : 0 ≤ (excursionBudget p a s).toReal := ENNReal.toReal_nonneg
  have hLB : 0 ≤ p.lam * budgetB p a s := mul_nonneg hlam hB
  unfold budgetZ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- (C2) Real absorption: `0 ≤ A`, `A ≤ K + A/2 + κ A`, `κ ≤ 1/4` give `A ≤ 4 K`. -/
theorem absorb_aux {A K κ : ℝ} (hA : 0 ≤ A) (hκ : κ ≤ 1 / 4) (h : A ≤ K + A / 2 + κ * A) : A ≤ 4 * K := by
  nlinarith [mul_nonneg hA (sub_nonneg.2 hκ)]

/-- (C3a) Pure arithmetic behind `action_le_budgetZ`: from the pair bound and the transition bound (both with
`alpha = 1/4`) and the chord bound, the action `A` is at most `4 M (2 + Cc (3 + B)) Z`, where `M = Cp + Ct`
and `Z = k + W + T + λB + Ebud`, provided `λ k ≤ 1` and `M Cc λ k ≤ 1/4`. The term `λ k² ≤ k` uses `λ k ≤ 1`. -/
theorem action_core {A U Tr k L W T Bb Eb Ebud Cp Ct Cc B : ℝ}
    (hk : 0 ≤ k) (hL : 0 ≤ L) (hW : 0 ≤ W) (hT : 0 ≤ T) (hBb : 0 ≤ Bb) (hEbud : 0 ≤ Ebud)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hCp : 0 ≤ Cp) (hCt : 0 ≤ Ct) (hCc : 0 ≤ Cc)
    (hLk : L * k ≤ 1) (hκ : (Cp + Ct) * Cc * (L * k) ≤ 1 / 4) (hE : Eb ≤ B * k)
    (hpair : A ≤ Cp * (k + L * k ^ 2 + W + T + L * Bb + U) + 1 / 4 * A + |Tr|)
    (htr : |Tr| ≤ Ct * (L * k ^ 2 + W + T + L * Bb + U + Ebud) + 1 / 4 * A)
    (hchord : U ≤ Cc * (L * k * A + L * (k ^ 2 + Bb + k * Eb) + W)) :
    A ≤ 4 * ((Cp + Ct) * (2 + Cc * (3 + B))) * (k + W + T + L * Bb + Ebud) := by
  have hM0 : 0 ≤ Cp + Ct := add_nonneg hCp hCt
  have hQ0 : 0 ≤ (Cp + Ct) * Cc := mul_nonneg hM0 hCc
  have hLBn : 0 ≤ L * Bb := mul_nonneg hL hBb
  have hLk2 : L * k ^ 2 ≤ k := by
    have h := mul_le_mul_of_nonneg_right hLk hk
    nlinarith
  have hLk2Z : L * k ^ 2 ≤ k + W + T + L * Bb + Ebud := by linarith
  have hLBZ : L * Bb ≤ k + W + T + L * Bb + Ebud := by linarith
  have hWZ : W ≤ k + W + T + L * Bb + Ebud := by linarith
  have hBLk2 : B * (L * k ^ 2) ≤ B * (k + W + T + L * Bb + Ebud) :=
    mul_le_mul_of_nonneg_left hLk2Z hB
  have hkEb : k * Eb ≤ B * k ^ 2 := by
    have := mul_le_mul_of_nonneg_left hE hk
    linarith
  have hLkEb : L * (k * Eb) ≤ L * (B * k ^ 2) := mul_le_mul_of_nonneg_left hkEb hL
  have hU' : U ≤ Cc * (L * k * A + L * k ^ 2 + L * Bb + L * (B * k ^ 2) + W) := by
    have h := mul_le_mul_of_nonneg_left
      (show L * k * A + L * (k ^ 2 + Bb + k * Eb) + W ≤
        L * k * A + L * k ^ 2 + L * Bb + L * (B * k ^ 2) + W by linarith) hCc
    linarith
  have hMU : (Cp + Ct) * U ≤ (Cp + Ct) * (Cc * (L * k * A + L * k ^ 2 + L * Bb + L * (B * k ^ 2) + W)) :=
    mul_le_mul_of_nonneg_left hU' hM0
  have hPairR : Cp * (k + L * k ^ 2 + W + T + L * Bb + U) ≤
      Cp * (k + W + T + L * Bb + Ebud + L * k ^ 2 + U) :=
    mul_le_mul_of_nonneg_left (by linarith) hCp
  have hTrR : Ct * (L * k ^ 2 + W + T + L * Bb + U + Ebud) ≤
      Ct * (k + W + T + L * Bb + Ebud + L * k ^ 2 + U) :=
    mul_le_mul_of_nonneg_left (by linarith) hCt
  have chain1 : A ≤ (Cp + Ct) * (k + W + T + L * Bb + Ebud + L * k ^ 2 + U) + 1 / 2 * A := by
    linarith
  have hin : L * k ^ 2 + L * Bb + L * (B * k ^ 2) + W ≤ (3 + B) * (k + W + T + L * Bb + Ebud) := by
    linarith
  have hK2 : (Cp + Ct) * Cc * (L * k ^ 2 + L * Bb + L * (B * k ^ 2) + W) ≤
      (Cp + Ct) * Cc * ((3 + B) * (k + W + T + L * Bb + Ebud)) :=
    mul_le_mul_of_nonneg_left hin hQ0
  have hK1 : (Cp + Ct) * (k + W + T + L * Bb + Ebud + L * k ^ 2) ≤
      (Cp + Ct) * (2 * (k + W + T + L * Bb + Ebud)) :=
    mul_le_mul_of_nonneg_left (by linarith) hM0
  have habs_in : A ≤ (Cp + Ct) * (2 + Cc * (3 + B)) * (k + W + T + L * Bb + Ebud) +
      A / 2 + (Cp + Ct) * Cc * (L * k) * A := by
    linarith
  have := absorb_aux hA hκ habs_in
  linarith

/-- (C3) Per-test inequality from the pair bound (proved in this file), the transition bound (hypothesis
`htrans`) and the chord bound, with `alpha = 1/4` each.  No pressure bound.  `N₀` is chosen so that `λ k ≤ N^{-Δ}`
is below `1/(4(M Cc + 1))`. -/
theorem action_le_budgetZ
    (htrans : ∀ (sigma B alpha : ℝ), 0 < sigma → sigma < 1 → 0 ≤ B → 0 < alpha →
      ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
        p.sigma = sigma → p.extBound = B → StressData p a →
        ∀ (P : CoordinateProj d) H s, (d = 1 ∨ d = 2) → speedScale p H → s ∈ Icc 0 p.T →
        ∀ c : FrameTests d, c.Valid →
        |transitionIntegral p a P H s c| ≤
          C * (p.lam * (p.k : ℝ) ^ 2 + budgetW p a s + budgetT p a s +
            p.lam * budgetB p a s + chordBudgetU p a P H s c + (excursionBudget p a s).toReal) +
          alpha * (actionFamily p a P H s c).toReal)
    (D Delta sigma B : ℝ) (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma)
    (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      ∀ (P : CoordinateProj d) (H s : ℝ), (d = 1 ∨ d = 2) → speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid → (actionFamily p a P H s c).toReal ≤ C * budgetZ p a s := by
  obtain ⟨Cp, hCp, hPair⟩ := RepulsiveChaos.pair_correction_bound_chord sigma B (1 / 4) hsigma hsigma' hB
    (by norm_num)
  obtain ⟨Ct, hCt, hTr⟩ := htrans sigma B (1 / 4) hsigma hsigma' hB (by norm_num)
  obtain ⟨Cc, hCc, hChord⟩ := StressChord.stress_chord_bound_of
  have hQ0 : 0 ≤ (Cp + Ct) * Cc := mul_nonneg (by linarith) hCc.le
  -- the threshold `ε` with `4 (M Cc + 1) ε = 1`
  obtain ⟨ε, hε0, hεmul⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (4 * ((Cp + Ct) * Cc + 1)) = 1 := by
    have hX : (0 : ℝ) < 4 * ((Cp + Ct) * Cc + 1) := by linarith
    exact ⟨1 / (4 * ((Cp + Ct) * Cc + 1)), div_pos one_pos hX, by
      rw [one_div, inv_mul_cancel₀ hX.ne']⟩
  have hε1 : ε ≤ 1 := by nlinarith [mul_nonneg hε0.le hQ0]
  have hev : ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) ^ (-Delta) ≤ ε := by
    have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-Delta)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hDelta).comp tendsto_natCast_atTop_atTop
    exact ht.eventually_le_const hε0
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
  have hQ2 : 0 < 2 + Cc * (3 + B) := by
    have := mul_nonneg hCc.le (by linarith : (0 : ℝ) ≤ 3 + B)
    linarith
  have hCpos : 0 < 4 * ((Cp + Ct) * (2 + Cc * (3 + B))) := by
    have := mul_pos (add_pos hCp hCt) hQ2
    linarith
  refine ⟨4 * ((Cp + Ct) * (2 + Cc * (3 + B))), hCpos, N₀, ?_⟩
  intro n d p a hfix hNp hSD P H s hd hH hs c hc
  unfold fixedStressParams at hfix
  obtain ⟨-, hpd, hpσ, hpB⟩ := hfix
  obtain ⟨-, -, -, -, -, -, -, hlam, -, -, hkl⟩ := hSD.valid
  rw [hpd] at hkl
  have hLk' : p.lam * (p.k : ℝ) ≤ ε := by
    have h1 := hN₀ p.N hNp
    linarith
  have hLk1 : p.lam * (p.k : ℝ) ≤ 1 := le_trans hLk' hε1
  have hκ : (Cp + Ct) * Cc * (p.lam * (p.k : ℝ)) ≤ 1 / 4 := by
    have h1 : (Cp + Ct) * Cc * (p.lam * (p.k : ℝ)) ≤ (Cp + Ct) * Cc * ε :=
      mul_le_mul_of_nonneg_left hLk' hQ0
    have h2 : (Cp + Ct) * Cc * ε ≤ 1 / 4 := by linarith
    linarith
  have hPairP := hPair p a hpσ hpB hSD P H s hH hs c hc
  have hTrP := hTr p a hpσ hpB hSD P H s hd hH hs c hc
  have hChP := (hChord p a hSD P H s hH hs c hc).2
  have hEB := StressRest.budgetE_le p a hSD hs
  rw [hpB] at hEB
  obtain ⟨-, -, -, hnn, -⟩ := StressRest.budgets_continuous_nonneg p a hSD
  obtain ⟨hW, hT, hBb, -⟩ := hnn s hs
  have hA : 0 ≤ (actionFamily p a P H s c).toReal := ENNReal.toReal_nonneg
  have hEbud : 0 ≤ (excursionBudget p a s).toReal := ENNReal.toReal_nonneg
  have hk : (0 : ℝ) ≤ p.k := Nat.cast_nonneg _
  have hL : 0 ≤ p.lam := hlam.le
  have key := action_core hk hL hW hT hBb hEbud hA hB hCp.le hCt.le hCc.le hLk1 hκ hEB hPairP hTrP hChP
  unfold budgetZ
  linarith [key]

end PartC

end RepulsiveChaos.StressRest

namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

/-- D3a: the action supremum is finite and bounded by the budget `budgetZ`, given the transition bound `htrans`
(D6, still open in `Correction.lean`) and the pair bound (proved above).  `stressJ < ⊤` and `k ≤ stressJReal`. -/
theorem stress_action_bound_of
    (htrans : ∀ (sigma B alpha : ℝ), 0 < sigma → sigma < 1 → 0 ≤ B → 0 < alpha →
      ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
        p.sigma = sigma → p.extBound = B → StressData p a →
        ∀ (P : CoordinateProj d) H s, (d = 1 ∨ d = 2) → speedScale p H → s ∈ Icc 0 p.T →
        ∀ c : FrameTests d, c.Valid →
        |transitionIntegral p a P H s c| ≤
          C * (p.lam * (p.k : ℝ) ^ 2 + budgetW p a s + budgetT p a s +
            p.lam * budgetB p a s + chordBudgetU p a P H s c + (excursionBudget p a s).toReal) +
          alpha * (actionFamily p a P H s c).toReal)
    (D Delta sigma B : ℝ) (hDelta : 0 < Delta)
    (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      ∀ s ∈ Icc 0 p.T, stressJ p a s ≤ ENNReal.ofReal (C*budgetZ p a s) ∧
        stressJ p a s < ⊤ ∧ (p.k:ℝ) ≤ stressJReal p a s := by
  obtain ⟨C, hC, N₀, hN⟩ := StressRest.action_le_budgetZ htrans D Delta sigma B hDelta hD hsigma hsigma' hB
  refine ⟨1 + C, by linarith, N₀, ?_⟩
  intro n p a hfix hNp hSD s hs
  have hZ := StressRest.budgetZ_ge p a hSD hs
  have hk : (p.k : ℝ) ≤ budgetZ p a s := hZ.1
  have hZ0 : 0 ≤ budgetZ p a s := hZ.2.1
  have hCZ : 0 ≤ C * budgetZ p a s := mul_nonneg hC.le hZ0
  have hstep : stressJ p a s ≤ (p.k : ENNReal) + ENNReal.ofReal (C * budgetZ p a s) := by
    unfold stressJ
    refine add_le_add le_rfl (sSup_le ?_)
    rintro M ⟨d, hd, P, H, c, hH, hc, rfl⟩
    have hfin := (action_facts p a hSD P H s hH hs c hc).2
    exact (ENNReal.ofReal_toReal hfin.ne).symm.le.trans
      (ENNReal.ofReal_le_ofReal (hN p a hfix hNp hSD P H s hd hH hs c hc))
  have hfinal : stressJ p a s ≤ ENNReal.ofReal ((1 + C) * budgetZ p a s) := by
    refine hstep.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ (p.k : ℝ)) hCZ]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlt : stressJ p a s < ⊤ := lt_of_le_of_lt hfinal ENNReal.ofReal_lt_top
  refine ⟨hfinal, hlt, ?_⟩
  have hle : ((p.k : ℕ) : ENNReal) ≤ stressJ p a s := by
    unfold stressJ
    exact le_self_add
  have h3 := ENNReal.toReal_mono hlt.ne hle
  rw [ENNReal.toReal_natCast] at h3
  show (p.k : ℝ) ≤ (stressJ p a s).toReal
  exact h3

end RepulsiveChaos
