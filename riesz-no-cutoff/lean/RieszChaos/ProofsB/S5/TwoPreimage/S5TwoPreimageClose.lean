module

public import RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageFiber
public import RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageLipschitz
public import RieszChaos.ProofsB.S5.S5TestedHu
public import RieszChaos.ProofsB.S5.Local.S5LocalSmallness

/-!
# Local good-event closeness of `fiberX` to the independent characteristic

This file rewrites `fiberX` as the position of the `n`-th tested iterate of
particle `j` and transfers the local good-event `h/u` tested-path bound
`testedPath_close_hu` (driven by the good-row smallness conditions, not the
global `predMbar` majorant) to the fibre position.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S5TwoPreimage

open RieszChaos
open RieszChaos.ProofsB.S7

/-! ## The `fiberX` identity and local-good closeness -/

/-- On the fibre of particle `j` (with `i ≠ j`), `fiberX` is the position of
the `n`-th tested iterate of particle `j`. -/
lemma fiberX_eq_position_testedPath
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) (u : ℝ) (Z : Config N) (z : Phase) :
    fiberX α χ row flow n s N i j u Z z =
      position (testedPath α χ row flow.Φ n s N i j j n u (Function.update Z j z)) := by
  unfold fiberX predictedPos
  have hji : ¬ (j = i) := fun h => hij h.symm
  simp [predictedPath, hij, hji]

/-- The `h/u`-weighted local good-event closeness at a good fibre point. -/
lemma scalePhaseHu_testedPath_sub_independent_fiber
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1)
    (hsmall : LocalSmallnessCore row N 1 (hQ0.C 1) (hQ1.C 1))
    (n : ℕ) {u : ℝ} (hu0 : 0 < u) (huh : u ≤ signH row N) {Z : Config N}
    {z : Phase} (hz : fiberGood α T f χ row flow n s N i j Z z) :
    ‖scalePhaseHu (signBPrime row N) (signH row N) u
      (testedPath α χ row flow.Φ n s N i j j n u (Function.update Z j z) -
        independentPath flow.Φ s u z)‖ ≤
      2 * (signB row N / signBPrime row N) * predictionTarget row N 0 := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let ε : ℝ := 2 * (signB row N / signBPrime row N) * predictionTarget row N 0
  have hε0 : 0 ≤ ε := by
    have hb0 : 0 < signB row N := signB_pos' row hN
    have hbp : 0 < signBPrime row N := signBPrime_pos' row hN
    have ht0 : 0 < predictionTarget row N 0 := predictionTarget_pos row hrow hN 0
    dsimp [ε]
    positivity
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have hzero : testedPath α χ row flow.Φ 0 s N i j j 0 u (Function.update Z j z) -
        independentPath flow.Φ s u z = 0 := by
      simp [testedPath, Function.update_self]
    have hz0 : scalePhaseHu (signBPrime row N) (signH row N) u (0 : Phase) = 0 := by
      apply Prod.ext
      · simp [scalePhaseHu, position]
      · simp [scalePhaseHu, position, velocity]
    rw [hzero, hz0, norm_zero]
    exact hε0
  · have hhle : signH row N ≤ 1 := signH_le_one'' row hrow hN
    have hEcontAll : ∀ k : Fin N, ContinuousOn
        (fun r : ℝ => rieszField α f (s + r)
          (position (independentPath flow.Φ s r (Function.update Z j z k))))
        (Set.Icc (0 : ℝ) (signH row N)) := fun k =>
      continuousOn_rieszField_independent hα hf flow.characteristic hs hT hhle
        (Function.update Z j z k)
    have hgood : PredictionGood 1 α T f χ flow s N (Function.update Z j z) := hz
    rcases hsmall with
      ⟨hsmall0, hεmaj, hsmall_fine, hεmaj_fine, hsmall_test1, hεmaj_test, _, _⟩
    have hclose := (testedPath_close_hu (flow := flow) (s := s) (C := 1) (N := N)
      (Z := Function.update Z j z) hχ hrow hd hN hs hT (by norm_num) hgood hQ0 hQ1
      hEcontAll (i := i) (j := j) (start := j) (other := i)
      (Or.inr rfl) (Or.inl rfl) (Ne.symm hij) hnpos hsmall0 hεmaj hsmall_fine
      hεmaj_fine hsmall_test1 hεmaj_test n le_rfl).2.1 u (Set.mem_Ioc.mpr ⟨hu0, huh⟩)
    have hrew : independentPath flow.Φ s u (Function.update Z j z j) =
        independentPath flow.Φ s u z := by simp
    rw [hrew] at hclose
    simpa [b, h, ε, one_mul] using hclose

/-- Position of `fiberX` is within the `h/u`-weighted local-good bound of
the independent characteristic. -/
lemma fiberX_independent_position_close_of_good
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1)
    (hsmall : LocalSmallnessCore row N 1 (hQ0.C 1) (hQ1.C 1))
    (n : ℕ) {u : ℝ} (hu0 : 0 < u) (huh : u ≤ signH row N) {Z : Config N}
    {z : Phase} (hz : fiberGood α T f χ row flow n s N i j Z z) :
    ‖fiberX α χ row flow n s N i j u Z z -
        position (independentPath flow.Φ s u z)‖ ≤
      2 * u * (signB row N / signH row N) * predictionTarget row N 0 := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hb : 0 < b := signBPrime_pos' row hN
  have hh : 0 < h := signH_pos'' row hN
  have hclose := scalePhaseHu_testedPath_sub_independent_fiber (flow := flow)
    (s := s) (N := N) (i := i) (j := j) hij hα hχ hf hrow hd hN hs hT hQ0 hQ1
    hsmall n hu0 huh hz
  have hcomp := position_factor_le_of_norm_scalePhaseHu_le (b := b) (h := h)
    (u := u) hb hh hu0 hclose
  have hfd := fiberX_eq_position_testedPath (χ := χ) (row := row) (flow := flow)
    (n := n) (s := s) (N := N) (i := i) (j := j) hij u Z z
  have hpos_sub : position (testedPath α χ row flow.Φ n s N i j j n u (Function.update Z j z) -
      independentPath flow.Φ s u z) =
      fiberX α χ row flow n s N i j u Z z - position (independentPath flow.Φ s u z) := by
    rw [hfd]
    rfl
  rw [hpos_sub] at hcomp
  have hmul := mul_le_mul_of_nonneg_left hcomp
    (show 0 ≤ b * (u / h) by positivity)
  have hleft : b * (u / h) * ((h / u) *
      (‖fiberX α χ row flow n s N i j u Z z -
        position (independentPath flow.Φ s u z)‖ / b)) =
      ‖fiberX α χ row flow n s N i j u Z z -
        position (independentPath flow.Φ s u z)‖ := by
    field_simp [hb.ne', hh.ne', hu0.ne']
  have hright : b * (u / h) *
      (2 * (signB row N / signBPrime row N) * predictionTarget row N 0) =
      2 * u * (signB row N / signH row N) * predictionTarget row N 0 := by
    have hbpne : signBPrime row N ≠ 0 := hb.ne'
    have hhne : signH row N ≠ 0 := hh.ne'
    dsimp [b, h]
    field_simp [hbpne, hhne]
  calc ‖fiberX α χ row flow n s N i j u Z z -
        position (independentPath flow.Φ s u z)‖
      = b * (u / h) * ((h / u) *
          (‖fiberX α χ row flow n s N i j u Z z -
            position (independentPath flow.Φ s u z)‖ / b)) := hleft.symm
    _ ≤ b * (u / h) *
        (2 * (signB row N / signBPrime row N) * predictionTarget row N 0) := hmul
    _ = 2 * u * (signB row N / signH row N) * predictionTarget row N 0 := hright

