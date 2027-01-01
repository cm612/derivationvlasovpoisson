module

public import VPFPChaos.Tracking.Interface.H3
public import VPFPChaos.Tracking.Interface.H4
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Support library for H2--H4: time scale `λ` and spatial weights `𝒲_k`

This file collects neutral facts about the time scale `λ` satisfying
`trkH4_lamODE`, including monotonicity, positivity at the horizon, and an explicit
positive solution, together with positivity and lower bounds for the spatial weights
`trkH3_Wcal` and `trkH4_Wcal`.  All declarations carry the `trkSupport_` prefix.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Support

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-! ## The time scale `λ` and the weights `𝒲_k`, `w^{⊗j}` -/

/-- A solution of `λ' = -64 λ²`, positive on `[0,T]`, is antitone on `[0,T]`. -/
lemma trkSupport_lamODE_antitone {lam : ℝ → ℝ} {T : ℝ}
    (hlam : Interface.trkH4_lamODE lam T) :
    AntitoneOn lam (Icc (0 : ℝ) T) := by
  have hcont : ContinuousOn lam (Icc (0 : ℝ) T) := by
    intro x hx
    exact (hlam.2 x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ lam (interior (Icc (0 : ℝ) T)) := by
    intro x hx
    exact (hlam.2 x (interior_subset hx)).differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) T) hcont hdiff ?_
  intro x hx
  have hxI : x ∈ Icc (0 : ℝ) T := interior_subset hx
  rw [(hlam.2 x hxI).deriv]
  have hsq : 0 ≤ (lam x) ^ 2 := sq_nonneg _
  linarith

/-- For a solution of `λ' = -64 λ²` on `[0,T]`, `λ(T) ≤ λ(s)` for every `s ∈ [0,T]`. -/
lemma trkSupport_lamODE_T_le {lam : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hlam : Interface.trkH4_lamODE lam T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    lam T ≤ lam s := by
  have hanti := trkSupport_lamODE_antitone hlam
  exact hanti hs ⟨hT.le, le_rfl⟩ hs.2

/-- For a solution of `λ' = -64 λ²` on `[0,T]`, `λ(T) > 0`. -/
lemma trkSupport_lamODE_T_pos {lam : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hlam : Interface.trkH4_lamODE lam T) : 0 < lam T :=
  hlam.1 T ⟨hT.le, le_rfl⟩

/-- An explicit positive solution of `λ' = -64 λ²` with any prescribed positive
initial value. -/
noncomputable def trkSupport_lamSol (lam0 : ℝ) (s : ℝ) : ℝ :=
  lam0 * (1 + 64 * lam0 * s)⁻¹

/-- The explicit solution has the prescribed derivative `-64 λ²` on `[0,T]`. -/
lemma trkSupport_lamSol_hasDerivAt (lam0 s : ℝ)
    (hden : 1 + 64 * lam0 * s ≠ 0) :
    HasDerivAt (trkSupport_lamSol lam0) (-64 * (trkSupport_lamSol lam0 s) ^ 2) s := by
  have hlin : HasDerivAt (fun r : ℝ => 1 + 64 * lam0 * r) (64 * lam0) s := by
    have h1 : HasDerivAt (fun r : ℝ => 64 * lam0 * r) (64 * lam0 * 1) s :=
      (hasDerivAt_id' s).const_mul (64 * lam0)
    have h2 : HasDerivAt (fun r : ℝ => 1 + 64 * lam0 * r) (0 + 64 * lam0 * 1) s :=
      (hasDerivAt_const s (1 : ℝ)).add h1
    simpa using h2
  have hinv0 := hlin.inv hden
  have hinv_fun : (fun r : ℝ => 1 + 64 * lam0 * r)⁻¹ =
      (fun r : ℝ => (1 + 64 * lam0 * r)⁻¹) := by
    funext r
    simp
  rw [hinv_fun] at hinv0
  have hinv : HasDerivAt (fun r : ℝ => (1 + 64 * lam0 * r)⁻¹)
      (-(64 * lam0) / (1 + 64 * lam0 * s) ^ 2) s := hinv0
  have hmul0 : HasDerivAt (fun r : ℝ => lam0 * (1 + 64 * lam0 * r)⁻¹)
      (lam0 * (-(64 * lam0) / (1 + 64 * lam0 * s) ^ 2)) s :=
    hinv.const_mul lam0
  have hfun : (fun r : ℝ => lam0 * (1 + 64 * lam0 * r)⁻¹) = trkSupport_lamSol lam0 := rfl
  rw [hfun] at hmul0
  convert hmul0 using 1
  have hval : trkSupport_lamSol lam0 s = lam0 * (1 + 64 * lam0 * s)⁻¹ := rfl
  rw [hval]
  field_simp [hden]

/-- There exists a positive solution of `λ' = -64 λ²` on `[0,T]` with initial value
strictly below `min (κ/2) (1/2)`. -/
lemma trkSupport_exists_lamODE {T κ : ℝ} (_hT : 0 < T) (hκ : 0 < κ) :
    ∃ lam : ℝ → ℝ, Interface.trkH4_lamODE lam T ∧
      lam 0 < min (κ / 2) (1 / 2) := by
  set m : ℝ := min (κ / 2) (1 / 2) with hmdef
  have hm_pos : 0 < m := lt_min (by linarith) (by norm_num)
  set lam0 : ℝ := m / 2 with hlam0def
  have hlam0_pos : 0 < lam0 := by positivity
  have hlam0_lt : lam0 < m := by
    rw [hlam0def]
    nlinarith [hm_pos]
  refine ⟨trkSupport_lamSol lam0, ?_, ?_⟩
  · constructor
    · intro s hs
      unfold trkSupport_lamSol
      have hden : 0 < 1 + 64 * lam0 * s := by
        have hs0 : 0 ≤ s := hs.1
        have : 0 ≤ 64 * lam0 * s := mul_nonneg (mul_nonneg (by norm_num) hlam0_pos.le) hs0
        linarith
      exact mul_pos hlam0_pos (inv_pos.mpr hden)
    · intro s hs
      have hs0 : 0 ≤ s := hs.1
      have hden : 1 + 64 * lam0 * s ≠ 0 := by
        have : 0 ≤ 64 * lam0 * s := mul_nonneg (mul_nonneg (by norm_num) hlam0_pos.le) hs0
        linarith
      exact trkSupport_lamSol_hasDerivAt lam0 s hden
  · unfold trkSupport_lamSol
    simpa using hlam0_lt

/-- The H3 spatial weight `𝒲_k` is strictly positive. -/
lemma trkSupport_trkH3_Wcal_pos (m : ℝ) (q k : ℕ) (z : Fin k → Phase) :
    0 < Interface.trkH3_Wcal m q k z := by
  unfold Interface.trkH3_Wcal
  refine Finset.prod_pos fun i _ => ?_
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The H4 spatial weight `𝒲_k` is strictly positive. -/
lemma trkSupport_trkH4_Wcal_pos (m : ℝ) (q k : ℕ) (z : Fin k → Phase) :
    0 < Interface.trkH4_Wcal m q k z := by
  unfold Interface.trkH4_Wcal
  refine Finset.prod_pos fun i _ => ?_
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The H3 spatial weight is at least one when `m ≥ 0` and `q ≥ 1`. -/
lemma trkSupport_trkH3_Wcal_ge_one {m : ℝ} (hm : 0 ≤ m) {q : ℕ} (hq : 1 ≤ q)
    (k : ℕ) (z : Fin k → Phase) :
    1 ≤ Interface.trkH3_Wcal m q k z := by
  unfold Interface.trkH3_Wcal
  have hq' : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hexp : 0 ≤ m * ((q : ℝ) - 1) / 2 := by positivity
  have hterm : ∀ i : Fin k, 1 ≤ (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2) := by
    intro i
    refine Real.one_le_rpow ?_ hexp
    have : 0 ≤ ‖(z i).1‖ ^ 2 := sq_nonneg _
    linarith
  refine Finset.induction_on (Finset.univ : Finset (Fin k)) ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha]
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (1 + ‖(z a).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2) *
            ∏ i ∈ s, (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2) :=
          mul_le_mul (hterm a) ih (by norm_num) (by linarith [hterm a])


/-- The H4 spatial weight is at least one when `m ≥ 0` and `q ≥ 1`. -/
lemma trkSupport_trkH4_Wcal_ge_one {m : ℝ} (hm : 0 ≤ m) {q : ℕ} (hq : 1 ≤ q)
    (k : ℕ) (z : Fin k → Phase) :
    1 ≤ Interface.trkH4_Wcal m q k z := by
  unfold Interface.trkH4_Wcal
  have hq' : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hexp : 0 ≤ m * ((q : ℝ) - 1) / 2 := by positivity
  have hterm : ∀ i : Fin k, 1 ≤ (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2) := by
    intro i
    refine Real.one_le_rpow ?_ hexp
    have : 0 ≤ ‖(z i).1‖ ^ 2 := sq_nonneg _
    linarith
  refine Finset.induction_on (Finset.univ : Finset (Fin k)) ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha]
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (1 + ‖(z a).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2) *
            ∏ i ∈ s, (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2) :=
          mul_le_mul (hterm a) ih (by norm_num) (by linarith [hterm a])


end VPFPChaos.Tracking.Support
