module

public import RieszChaos.ProofsB.S10.Corrected.Defs
public import RieszChaos.ProofsB.S5.Normalization.NormalizedDefs
public import RieszChaos.ProofsB.S5.Counterexample.NormalizedBackgroundStep
public import RieszChaos.ProofsB.S11Migrate.M7.M7VariationCore

/-!
# m7: the `N = 2` obstruction to the coefficient-`1` tested recurrence

At `N = 2`, `i = 0`, `j = 1`, the index set `predictionIndexSet i j` is
empty, so the first tested iterate is the free flow
`(x + u v, v)`.  Its space-time variation is `(u • a, a)` with
`a = newtonAccel α 2 Z 0 = ½ K(x_0 - x_1)`, hence

`variationSize (testedVariation _ 1) u = 2 * ‖a‖ = 2 * predictionSource`.

Therefore any recurrence of the form
`tau (t+1) ≤ c * predictionSource + ...` with `c < 2` cannot bound the
actual tested variation.  In particular:

* the legacy `S10.S5VariationInput` (coefficient `1`, no `c`) is refuted;
* `S5AdditiveNorm.S5VariationInputAddC c` is refuted for every `c`;
* `S10Corrected.S5VariationInputJK c K` is refuted for every `c`;
* `M7VariationInputJK c K` is refuted for every `c < 2`.

The corrected choice `c = 2` in `M7VariationInputJK 2 K` is thus minimal.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected
open RieszChaos.ProofsB.S5AdditiveNorm

noncomputable def eTwo : Pos := sureBasis (0 : Fin 3)

lemma eTwo_ne_zero : eTwo ≠ 0 := by
  intro h
  have h1 : (eTwo : Fin 3 → ℝ) 0 = 1 := by
    simp [eTwo, sureBasis]
  rw [h] at h1
  simp at h1

lemma norm_rieszKernel_eTwo_pos (α : ℝ) : 0 < ‖rieszKernel α eTwo‖ := by
  rw [norm_rieszKernel α eTwo_ne_zero]
  exact Real.rpow_pos_of_pos (norm_pos_iff.mpr eTwo_ne_zero) _

noncomputable def Ztwo : Config 2 := fun l =>
  if l = 0 then ((eTwo : Pos), (0 : Pos)) else ((0 : Pos), (0 : Pos))

lemma predictionIndexSet_two_empty : predictionIndexSet (0 : Fin 2) 1 = ∅ := by
  decide

lemma testedPath_one_eq_free_Ntwo {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) {n : ℕ} {s : ℝ} (Z : Config 2) (u : ℝ) :
    testedPath α χ row Φ n s 2 0 1 0 1 u Z =
      (position (Z 0) + u • velocity (Z 0), velocity (Z 0)) := by
  simp only [testedPath, predictionIndexSet_two_empty, Finset.sum_empty,
    smul_zero, integralUpdate_zero_rhs]

/-- The legacy tested variation of the first iterate at `N = 2`. -/
lemma testedVariation_one_Ntwo {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) {n : ℕ} {s : ℝ} (Z : Config 2) (u : ℝ) :
    testedVariation α χ row Φ n s 2 0 1 0 1 u Z =
      (u • newtonAccel α 2 Z 0, newtonAccel α 2 Z 0) := by
  unfold testedVariation mathcalT
  have hF : (fun Z' : Config 2 => testedPath α χ row Φ n s 2 0 1 0 1 u Z') =
      fun Z' => (fun z : Phase => (position z + u • velocity z, velocity z)) (Z' 0) := by
    funext Z'
    exact testedPath_one_eq_free_Ntwo χ row Φ Z' u
  rw [hF, phaseNewtonGenerator_single_local α Z
    (fun z : Phase => (position z + u • velocity z, velocity z)) 0]
  rw [(hasFDerivAt_freeFlow u (Z 0)).fderiv]
  rw [freeFlowCLM_apply_pair u (velocity (Z 0)) (newtonAccel α 2 Z 0)]
  have hpath : (fun r : ℝ => testedPath α χ row Φ n s 2 0 1 0 1 r Z) =
      fun r : ℝ => (position (Z 0) + r • velocity (Z 0), velocity (Z 0)) := by
    funext r
    exact testedPath_one_eq_free_Ntwo χ row Φ Z r
  rw [hpath, (hasDerivAt_freeFlow u (Z 0)).deriv]
  ext <;> simp

/-- The corrected space-time tested variation of the first iterate at
`N = 2` (equal to the legacy one because the free path is independent of the
base time). -/
lemma testedVariationTs_one_Ntwo {α T : ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) {n : ℕ} {s : ℝ} (Z : Config 2) (u : ℝ) :
    testedVariationTs α T χ row Φ n s 2 0 1 0 1 u Z =
      (u • newtonAccel α 2 Z 0, newtonAccel α 2 Z 0) := by
  have hfun : (fun (σ r : ℝ) (Z' : Config 2) =>
        testedPath α χ row Φ n σ 2 0 1 0 1 r Z') =
      fun (_ : ℝ) (r : ℝ) (Z' : Config 2) =>
        (position (Z' 0) + r • velocity (Z' 0), velocity (Z' 0)) := by
    funext σ r Z'
    exact testedPath_one_eq_free_Ntwo χ row Φ Z' r
  have hfun2 : (fun (r : ℝ) (Z' : Config 2) =>
        (position (Z' 0) + r • velocity (Z' 0), velocity (Z' 0))) =
      fun r Z' => testedPath α χ row Φ n s 2 0 1 0 1 r Z' := by
    funext r Z'
    exact (testedPath_one_eq_free_Ntwo χ row Φ Z' r).symm
  unfold testedVariationTs
  rw [hfun, mathcalTs_of_indep_time]
  rw [hfun2]
  exact testedVariation_one_Ntwo χ row Φ Z u

lemma variationSize_testedVariation_one_Ntwo {α : ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase) {n : ℕ} {s : ℝ}
    (Z : Config 2) {u : ℝ} (hu : 0 < u) :
    variationSize (testedVariation α χ row Φ n s 2 0 1 0 1 u Z) u =
      2 * ‖newtonAccel α 2 Z 0‖ := by
  rw [testedVariation_one_Ntwo]
  exact variationSize_smul_accel hu _

lemma variationSize_testedVariationTs_one_Ntwo {α T : ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase) {n : ℕ} {s : ℝ}
    (Z : Config 2) {u : ℝ} (hu : 0 < u) :
    variationSize (testedVariationTs α T χ row Φ n s 2 0 1 0 1 u Z) u =
      2 * ‖newtonAccel α 2 Z 0‖ := by
  rw [testedVariationTs_one_Ntwo]
  exact variationSize_smul_accel hu _

lemma newtonAccel_Ztwo_zero (α : ℝ) :
    newtonAccel α 2 Ztwo 0 = (1 / 2 : ℝ) • rieszKernel α eTwo := by
  unfold newtonAccel
  rw [show Finset.univ.erase (0 : Fin 2) = ({1} : Finset (Fin 2)) by decide]
  simp [Ztwo, eTwo, position]

lemma norm_newtonAccel_Ztwo_zero (α : ℝ) :
    ‖newtonAccel α 2 Ztwo 0‖ = (1 / 2 : ℝ) * ‖rieszKernel α eTwo‖ := by
  rw [newtonAccel_Ztwo_zero, norm_smul, Real.norm_eq_abs]
  norm_num [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]

lemma predictionSource_Ztwo (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) :
    predictionSource α χ row 2 0 1 Ztwo =
      (1 / 2 : ℝ) * ‖rieszKernel α eTwo‖ := by
  unfold predictionSource
  rw [predictionIndexSet_two_empty]
  simp [Ztwo, eTwo, position]

/-- Core contradiction: at `N = 2` the actual tested variation is twice
`predictionSource`, while the step recurrence allows only `c * predictionSource`. -/
lemma m7_nontwo_core {c : ℝ} (hc2 : c < 2) (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (S : ℝ) (tau : ℕ → ℝ) (hS : S = (1 / 2 : ℝ) * ‖rieszKernel α eTwo‖)
    (hbd : 2 * ‖newtonAccel α 2 Ztwo 0‖ ≤ tau 1)
    (hst : tau 1 ≤ c * S) : False := by
  rw [norm_newtonAccel_Ztwo_zero] at hbd
  rw [hS] at hst
  have hpos := norm_rieszKernel_eTwo_pos α
  nlinarith

theorem not_nonempty_M7VariationInputJK_of_lt_two
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} (hn : 2 ≤ n) (s : ℝ)
    {c K C0 C0' : ℝ} (hc2 : c < 2) :
    ¬ Nonempty (M7VariationInputJK c K α T f χ row flow n s 2 0 1 Ztwo C0 C0') := by
  rintro ⟨h⟩
  have hu_pos : 0 < signH row 2 := signH_pos'' row (by norm_num)
  have hbd := h.tau_bounds 1 (signH row 2) ⟨hu_pos.le, le_rfl⟩
  rw [variationSize_testedVariationTs_one_Ntwo (χ := χ) (row := row)
    (Φ := flow.Φ) (Z := Ztwo) hu_pos] at hbd
  have hst : h.tau 1 ≤ c * predictionSource α χ row 2 0 1 Ztwo := by
    have h0 := h.tau_step 0 (by omega : 0 < n)
    simpa [predictionRowSum, predictionIndexSet_two_empty] using h0
  have hsrc : predictionSource α χ row 2 0 1 Ztwo =
      (1 / 2 : ℝ) * ‖rieszKernel α eTwo‖ := predictionSource_Ztwo α χ row
  exact m7_nontwo_core hc2 α χ row (predictionSource α χ row 2 0 1 Ztwo)
    h.tau hsrc hbd (by simpa using hst)

theorem not_nonempty_S5VariationInputJK_Ntwo
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} (hn : 2 ≤ n) (s : ℝ)
    (c K C0 C0' : ℝ) :
    ¬ Nonempty (S5VariationInputJK c K α T f χ row flow n s 2 0 1 Ztwo C0 C0') := by
  rintro ⟨h⟩
  have hu_pos : 0 < signH row 2 := signH_pos'' row (by norm_num)
  have hbd := h.tau_bounds 1 (signH row 2) ⟨hu_pos.le, le_rfl⟩
  rw [variationSize_testedVariationTs_one_Ntwo (χ := χ) (row := row)
    (Φ := flow.Φ) (Z := Ztwo) hu_pos] at hbd
  have hst : h.tau 1 ≤ predictionSource α χ row 2 0 1 Ztwo := by
    have h0 := h.tau_step 0 (by omega : 0 < n)
    simpa [predictionRowSum, predictionIndexSet_two_empty] using h0
  have hsrc : predictionSource α χ row 2 0 1 Ztwo =
      (1 / 2 : ℝ) * ‖rieszKernel α eTwo‖ := predictionSource_Ztwo α χ row
  exact m7_nontwo_core (by norm_num : (1 : ℝ) < 2) α χ row
    (predictionSource α χ row 2 0 1 Ztwo) h.tau hsrc hbd
    (by simpa using hst)

theorem not_nonempty_S5VariationInput_Ntwo
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} (hn : 2 ≤ n) (s : ℝ)
    (C0 C0' : ℝ) :
    ¬ Nonempty (S5VariationInput α T f χ row flow n s 2 0 1 Ztwo C0 C0') := by
  rintro ⟨h⟩
  have hu_pos : 0 < signH row 2 := signH_pos'' row (by norm_num)
  have hbd := h.tau_bounds 1 (signH row 2) ⟨hu_pos.le, le_rfl⟩
  rw [variationSize_testedVariation_one_Ntwo (χ := χ) (row := row)
    (Φ := flow.Φ) (Z := Ztwo) hu_pos] at hbd
  have hst : h.tau 1 ≤ predictionSource α χ row 2 0 1 Ztwo := by
    have h0 := h.tau_step 0 (by omega : 0 < n)
    simpa [predictionRowSum, predictionIndexSet_two_empty] using h0
  have hsrc : predictionSource α χ row 2 0 1 Ztwo =
      (1 / 2 : ℝ) * ‖rieszKernel α eTwo‖ := predictionSource_Ztwo α χ row
  exact m7_nontwo_core (by norm_num : (1 : ℝ) < 2) α χ row
    (predictionSource α χ row 2 0 1 Ztwo) h.tau hsrc hbd
    (by simpa using hst)

theorem not_nonempty_S5VariationInputAddC_Ntwo
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} (hn : 2 ≤ n) (s : ℝ)
    (c C0 C0' : ℝ) :
    ¬ Nonempty (S5VariationInputAddC c α T f χ row flow n s 2 0 1 Ztwo C0 C0') := by
  rintro ⟨h⟩
  have hu_pos : 0 < signH row 2 := signH_pos'' row (by norm_num)
  have hbd := h.tau_bounds 1 (signH row 2) ⟨hu_pos.le, le_rfl⟩
  rw [variationSize_testedVariation_one_Ntwo (χ := χ) (row := row)
    (Φ := flow.Φ) (Z := Ztwo) hu_pos] at hbd
  have hst : h.tau 1 ≤ predictionSource α χ row 2 0 1 Ztwo := by
    have h0 := h.tau_step 0 (by omega : 0 < n)
    simpa [predictionRowSum, predictionIndexSet_two_empty] using h0
  have hsrc : predictionSource α χ row 2 0 1 Ztwo =
      (1 / 2 : ℝ) * ‖rieszKernel α eTwo‖ := predictionSource_Ztwo α χ row
  exact m7_nontwo_core (by norm_num : (1 : ℝ) < 2) α χ row
    (predictionSource α χ row 2 0 1 Ztwo) h.tau hsrc hbd
    (by simpa using hst)

end RieszChaos.ProofsB.S11Migrate.M7
