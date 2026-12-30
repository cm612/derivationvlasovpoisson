module

public import ChaosF.Final.Proofs.CrwDefs
public import ChaosF.Gen.EnvGood
public import ChaosF.Final.Proofs.TrjTransfer
public import ChaosF.Section4.Proofs.FrameNearInputs
public import ChaosF.Final.Proofs.CrwTests
public import ChaosF.Final.Proofs.CrwMass
public import ChaosF.Final.Proofs.CrwSum
public import ChaosF.Final.Proofs.CrwVir
public import ChaosF.Final.Proofs.CrwRet
public import ChaosF.Final.Proofs.CrwTst

/-! # Part F, `main_core_work`: the skeleton (prefix `crw`).

The lemmas K1 to K8 of the plan: `crw_virial` (K1, `CrwVir.lean`), `crw_step_ret` (K2, `CrwRet.lean`), `crw_mass`
(`CrwMass.lean`), `crw_tests` (`CrwTests.lean`), `crw_tested` (K6, `CrwTst.lean`), `crw_small_N` (K8). `crw_main` is the assembly
of the transfer `trt_transfer` with K6, K7, K8.

Hypotheses of `crw_main`: `hRun` (`FrameRunExistsStatement`), `hOmi` (`FrameOmittedWorkStatement`), `hSmall`
(`TrjSmallStmt` for all parameters), and `hstop` (`fin_stop_prop`, the open input of `trt_transfer`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset
open scoped ENNReal

/-! ## K1 (`crw_virial`, file `CrwVir.lean`) and K2 (`crw_step_ret`, file `CrwRet.lean`) are imported. -/

/-! ## K8: enlarging the constant for the finitely many small `N` (proved) -/

/-- K8: for `c > 0` and `M`, a constant `K > 0` with `1 <= K exp(-c p_N)` for all `N < M`. -/
theorem crw_small_N (c : ℝ) (hc : 0 < c) (M : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, N < M → 1 ≤ K * Real.exp (-c * likelihoodScale N) := by
  refine ⟨Real.exp (c * likelihoodScale M), Real.exp_pos _, fun N hN => ?_⟩
  have hp : likelihoodScale N ≤ likelihoodScale M := by
    unfold likelihoodScale
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0
      have : (0 : ℝ) ≤ (M : ℝ) ^ (100315 * eta) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      simp only [Nat.cast_zero]
      rw [Real.zero_rpow (by unfold eta; norm_num)]
      exact this
    · have hNM : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hN.le
      have hpos' : (0 : ℝ) < N := by exact_mod_cast hpos
      exact Real.rpow_le_rpow hpos'.le hNM (by unfold eta; norm_num)
  rw [← Real.exp_add]
  rw [show c * likelihoodScale M + -c * likelihoodScale N = c * (likelihoodScale M - likelihoodScale N) by ring]
  apply Real.one_le_exp
  have := mul_nonneg hc.le (sub_nonneg.2 hp)
  linarith

/-! ## Monotonicity in the constant -/

/-- The first display is monotone in its constant. -/
theorem crw_first_mono (ζ : ℝ → ℝ) (β : ℝ) {C C' te : ℝ} (hC : C ≤ C') {N : ℕ} (Z : ℝ → Config N)
    (h : CrwFirst ζ β C te Z) : CrwFirst ζ β C' te Z := by
  have hε : 0 ≤ coreRadius β N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC hε))

/-- The second display is monotone in its constant. -/
theorem crw_second_mono (ζ : ℝ → ℝ) (β : ℝ) {C C' te : ℝ} (hC : C ≤ C') {N : ℕ} (Z : ℝ → Config N)
    (h : CrwSecond ζ β C te Z) : CrwSecond ζ β C' te Z := by
  intro A hA hAc t ht
  have hε : 0 ≤ coreRadius β N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact (h A hA hAc t ht).trans (mul_le_mul_of_nonneg_right hC hε)

/-! ## K6: the Tested form of the work bound -/

/- K6 (`crw_tested`) is proved in `CrwTst.lean` and imported above. -/

/-! ## The headline `main_core_work`, assembled -/

/-- `corework:bound` (`main_core_work`), reduced to K6, K7, K8, the mass bound and the transfer `trt_transfer`.
The good event is `CrwGood`: the two displays of `CoreWorkGood`. -/
theorem crw_main (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀)
    (hRun : FrameRunExistsStatement) (hOmi : FrameOmittedWorkStatement)
    (hSmall : ∀ Cf cf a : ℝ, 0 < a → TrjSmallStmt ζ T pad Cf cf a)
    (hstop : fin_stop_prop) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ N : ℕ, 2 ≤ N →
        (productLaw f 0 N) {Z₀ : Config N | ¬ CrwGood ζ β T C Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
  obtain ⟨Cb, -, hCb⟩ := Cutoff.exists_bound hζ
  obtain ⟨Cf, hCf0, hpotC, hCfb⟩ : ∃ Cf : ℝ, C₀ ≤ Cf ∧ envPotC T pad C₀ c₀ ≤ Cf ∧ CutoffBound Cf ζ :=
    ⟨max (envPotC T pad C₀ c₀) Cb, (le_envPotC _ _ _ _).trans (le_max_left _ _), le_max_left _ _,
      fun j hj r hr => (hCb j hj r hr).trans (le_max_right _ _)⟩
  obtain ⟨A, Ct, ct, hA, hCt, hct, htr⟩ := trt_transfer hstop ζ hζ β hβ T pad Cf c₀ hT hpad hCfb
  obtain ⟨C6, hC6, mt, N₀, hK6⟩ := crw_tested ζ hζ β hβ T pad Cf c₀ A hA hT hpad hRun hOmi (fun a' ha' => hSmall Cf c₀ a' ha')
  obtain ⟨N₁, hN₁⟩ := htr mt
  obtain ⟨M, hM0, hM1⟩ : ∃ M : ℕ, N₀ ≤ M ∧ N₁ ≤ M := ⟨max N₀ N₁, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨K, hK, hKs⟩ := crw_small_N ct hct M
  obtain ⟨Cfin, h2, hCt', hK'⟩ : ∃ Cfin : ℝ, 2 * C6 ≤ Cfin ∧ Ct ≤ Cfin ∧ K ≤ Cfin :=
    ⟨max (2 * C6) (max Ct K), le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hCfinpos : 0 < Cfin := lt_of_lt_of_le (by linarith) h2
  refine ⟨Cfin, ct, hCfinpos, hct, fun f hf N hN2 => ?_⟩
  have hfCf : ChaosData T pad Cf c₀ f := trt_chaosData_mono hf hCf0
  by_cases hNM : N < M
  · -- small N: the probability is at most one and `K` absorbs it
    refine (measure_mono (Set.subset_univ _)).trans ((crw_mass hf N).trans ?_)
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    refine (hKs N hNM).trans ?_
    exact mul_le_mul_of_nonneg_right hK' (Real.exp_nonneg _)
  · have hN0 : N₀ ≤ N := hM0.trans (not_lt.1 hNM)
    have hN1 : N₁ ≤ N := hM1.trans (not_lt.1 hNM)
    obtain ⟨φ, hφ, -⟩ := RepulsiveChaos.referenceFlow_exists hfCf.toRepulsive
    let E : Env := { f := f, φ := φ, ζ := ζ, β := β, T := T }
    have hE : E.Good pad Cf c₀ := env_good_of_chaos hf hpotC hφ hζ hβ hCfb
    have hQ := hN₁ f φ hfCf hφ N hN1 hN2 (crwQ (N := N) ζ β C6) (hK6 E hE rfl rfl rfl N hN0 hN2)
    have hsub : {Z₀ : Config N | ¬ CrwGood ζ β T Cfin Z₀} ⊆
        {Z : Config N | ¬ crwQ (N := N) ζ β C6 (fun t => particleFlow ζ β t Z) T} := by
      intro Z hZ hQ'
      have hQ'' : CrwFirst ζ β C6 T (fun t => particleFlow ζ β t Z) := hQ'
      have hC6C : C6 ≤ Cfin := by linarith
      exact hZ ⟨crw_first_mono ζ β hC6C _ hQ'',
        crw_second_mono ζ β h2 _ (crw_tests ζ β C6 T hC6.le (N := N) (by omega) _ hQ'')⟩
    calc (productLaw f 0 N) {Z₀ : Config N | ¬ CrwGood ζ β T Cfin Z₀}
        ≤ (productLaw f 0 N) {Z : Config N | ¬ crwQ (N := N) ζ β C6 (fun t => particleFlow ζ β t Z) T} :=
          measure_mono hsub
      _ ≤ ENNReal.ofReal (Ct * Real.exp (-ct * likelihoodScale N)) := hQ.2
      _ ≤ ENNReal.ofReal (Cfin * Real.exp (-ct * likelihoodScale N)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCt' (Real.exp_nonneg _))

end ChaosF.Proofs
