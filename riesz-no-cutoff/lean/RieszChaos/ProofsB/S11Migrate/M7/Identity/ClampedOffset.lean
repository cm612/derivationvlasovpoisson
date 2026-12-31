module

public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundDefs
public import RieszChaos.ProofsB.S11Migrate.M7.M7VariationCore
public import RieszChaos.ProofsB.S11Migrate.M7.M7TestedPointwise

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-! ## Global offset regularity under the clamped-flow hypothesis -/

/-- Global continuity of the interval primitive of a continuous integrand. -/
lemma continuous_intervalIntegral_zero_of_continuous
    {rhs : ℝ → Pos} (hrhs : Continuous rhs) :
    Continuous (fun v : ℝ => ∫ r in (0 : ℝ)..v, rhs r) :=
  intervalIntegral.continuous_primitive
    (fun a b => hrhs.intervalIntegrable a b) 0

/-- Global `HasDerivAt` for an integral update with continuous forcing,
valid at every real offset, including both sides of `0`. -/
lemma hasDerivAt_integralUpdate_of_continuous
    {rhs : ℝ → Pos} {z0 : Phase} (hrhs : Continuous rhs) (u : ℝ) :
    HasDerivAt (fun v : ℝ => integralUpdate rhs z0 v)
      (velocity (integralUpdate rhs z0 u), rhs u) u := by
  have hprim : Continuous (fun v : ℝ => ∫ r in (0 : ℝ)..v, rhs r) :=
    continuous_intervalIntegral_zero_of_continuous hrhs
  have hG : Continuous (fun r : ℝ => velocity z0 + ∫ q in (0 : ℝ)..r, rhs q) :=
    continuous_const.add hprim
  have hvel : HasDerivAt (fun v : ℝ => velocity z0 + ∫ r in (0 : ℝ)..v, rhs r)
      (rhs u) u := by
    have h := intervalIntegral.integral_hasDerivAt_right
      (hrhs.intervalIntegrable 0 u)
      (hrhs.stronglyMeasurableAtFilter volume (𝓝 u)) hrhs.continuousAt
    exact h.const_add (velocity z0)
  have hpos : HasDerivAt
      (fun v : ℝ => position z0 + ∫ r in (0 : ℝ)..v,
        (velocity z0 + ∫ q in (0 : ℝ)..r, rhs q))
      (velocity z0 + ∫ r in (0 : ℝ)..u, rhs r) u := by
    have h := intervalIntegral.integral_hasDerivAt_right
      (hG.intervalIntegrable 0 u)
      (hG.stronglyMeasurableAtFilter volume (𝓝 u)) hG.continuousAt
    exact h.const_add (position z0)
  have hpair := hpos.prodMk hvel
  simpa [integralUpdate, position, velocity] using hpair

/-- Global continuity of an integral update with continuous forcing. -/
lemma continuous_integralUpdate_of_continuous
    {rhs : ℝ → Pos} {z0 : Phase} (hrhs : Continuous rhs) :
    Continuous (fun v : ℝ => integralUpdate rhs z0 v) := by
  have hprim : Continuous (fun v : ℝ => ∫ r in (0 : ℝ)..v, rhs r) :=
    continuous_intervalIntegral_zero_of_continuous hrhs
  have hG : Continuous (fun r : ℝ => velocity z0 + ∫ q in (0 : ℝ)..r, rhs q) :=
    continuous_const.add hprim
  have hGprim := continuous_intervalIntegral_zero_of_continuous hG
  have hpos : Continuous
      (fun v : ℝ => position z0 + ∫ r in (0 : ℝ)..v,
        (velocity z0 + ∫ q in (0 : ℝ)..r, rhs q)) :=
    continuous_const.add hGprim
  have hvel : Continuous (fun v : ℝ => velocity z0 + ∫ r in (0 : ℝ)..v, rhs r) :=
    continuous_const.add hprim
  simpa [integralUpdate, position, velocity] using hpos.prodMk hvel

/-- Under the clamped-flow hypothesis the independent path has a genuine
two-sided offset derivative at every real offset (with the clamped field
as derivative). -/
lemma clamped_independentPath_hasDerivAt_clampedField
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ)
    (s r : ℝ) (z : Phase) :
    HasDerivAt (fun q : ℝ => independentPath Φ s q z)
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)
        (s + r) (independentPath Φ s r z)) r := by
  have hbase := hclamped.deriv s z (s + r)
  have hshift : HasDerivAt (fun q : ℝ => s + q) 1 r := by
    simpa using (hasDerivAt_id r).const_add s
  have hcomp := HasDerivAt.scomp r hbase hshift
  simpa [Function.comp_def, independentPath] using hcomp

/-- Global continuity in the offset of the independent path of a clamped flow. -/
lemma clamped_independentPath_continuous
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ)
    (s : ℝ) (z : Phase) :
    Continuous (fun r : ℝ => independentPath Φ s r z) :=
  continuous_iff_continuousAt.mpr fun r =>
    (clamped_independentPath_hasDerivAt_clampedField hclamped s r z).continuousAt


/-- Forcing of one background update, with the base time kept as a
parameter (needed for the space-time operator). -/
noncomputable def m7BackgroundSuccRhs (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N)
    (t : ℕ) (k : Fin N) (r : ℝ) (Z : Config N) : Pos :=
  ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
    predictionQ α χ row N (m7BackgroundStepLval row n t N)
      (position (backgroundPath α χ row Φ n s N i j t k r Z -
        backgroundPath α χ row Φ n s N i j t p' r Z))
      (velocity (backgroundPath α χ row Φ n s N i j t k r Z -
        backgroundPath α χ row Φ n s N i j t p' r Z))

/-- Forcing of one tested update, with the base time kept as a parameter. -/
noncomputable def m7TestedSuccRhs (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j start : Fin N)
    (t : ℕ) (r : ℝ) (Z : Config N) : Pos :=
  ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
    predictionQ α χ row N (signB row N)
      (position (testedPath α χ row Φ n s N i j start t r Z -
        backgroundPath α χ row Φ n s N i j n k r Z))
      (velocity (testedPath α χ row Φ n s N i j start t r Z -
        backgroundPath α χ row Φ n s N i j n k r Z))

lemma m7BackgroundSucc_eq
    (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N)
    (t : ℕ) {k : Fin N} (hk : k ∈ predictionIndexSet i j) (u : ℝ) (Z : Config N) :
    backgroundPath α χ row Φ n s N i j (t + 1) k u Z =
      integralUpdate (fun r => m7BackgroundSuccRhs α χ row Φ n s N i j t k r Z) (Z k) u := by
  have hki : k ≠ i := (mem_predictionIndexSet.mp hk).1
  have hkj : k ≠ j := (mem_predictionIndexSet.mp hk).2
  rw [backgroundPath]
  simp only [dite_eq_right (by tauto : ¬ (k = i ∨ k = j))]
  simp [m7BackgroundSuccRhs, m7BackgroundStepLval]

lemma m7TestedSucc_eq
    (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j start : Fin N)
    (t : ℕ) (u : ℝ) (Z : Config N) :
    testedPath α χ row Φ n s N i j start (t + 1) u Z =
      integralUpdate (fun r => m7TestedSuccRhs α χ row Φ n s N i j start t r Z) (Z start) u := by
  rw [testedPath]
  rfl

/-- If the previous background iterate is continuous in the offset for all
marks, then the background forcing at the next step is continuous globally. -/
lemma continuous_m7BackgroundSuccRhs
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    {t : ℕ} {k : Fin N} {Z : Config N}
    (hcont : ∀ p' : Fin N,
      Continuous (fun r : ℝ => backgroundPath α χ row Φ n s N i j t p' r Z)) :
    Continuous (fun r : ℝ => m7BackgroundSuccRhs α χ row Φ n s N i j t k r Z) := by
  have hsum : Continuous (fun r : ℝ =>
      ∑ p' ∈ (predictionIndexSet i j).erase k,
        predictionQ α χ row N (m7BackgroundStepLval row n t N)
          (position (backgroundPath α χ row Φ n s N i j t k r Z -
            backgroundPath α χ row Φ n s N i j t p' r Z))
          (velocity (backgroundPath α χ row Φ n s N i j t k r Z -
            backgroundPath α χ row Φ n s N i j t p' r Z))) := by
    refine continuous_finsetSum _ (fun p' _ => ?_)
    have hdiff : Continuous (fun r : ℝ =>
        backgroundPath α χ row Φ n s N i j t k r Z -
          backgroundPath α χ row Φ n s N i j t p' r Z) :=
      (hcont k).sub (hcont p')
    have hQ := continuous_predictionQ (α := α) hχ row N (m7BackgroundStepLval row n t N)
    have hpos : Continuous (fun r : ℝ =>
        position (backgroundPath α χ row Φ n s N i j t k r Z -
          backgroundPath α χ row Φ n s N i j t p' r Z)) :=
      continuous_fst.comp hdiff
    have hvel : Continuous (fun r : ℝ =>
        velocity (backgroundPath α χ row Φ n s N i j t k r Z -
          backgroundPath α χ row Φ n s N i j t p' r Z)) :=
      continuous_snd.comp hdiff
    exact hQ.comp (hpos.prodMk hvel)
  have hsm : Continuous
      (((fun _ : ℝ => ((N : ℝ)⁻¹)) • (fun r : ℝ =>
        ∑ p' ∈ (predictionIndexSet i j).erase k,
          predictionQ α χ row N (m7BackgroundStepLval row n t N)
            (position (backgroundPath α χ row Φ n s N i j t k r Z -
              backgroundPath α χ row Φ n s N i j t p' r Z))
            (velocity (backgroundPath α χ row Φ n s N i j t k r Z -
              backgroundPath α χ row Φ n s N i j t p' r Z)))) : ℝ → Pos) :=
    (continuous_const (y := ((N : ℝ)⁻¹))).smul hsum
  refine hsm.congr ?_
  intro r
  simp [m7BackgroundSuccRhs]

/-- If the previous tested and background iterates are continuous in the
offset, then the tested forcing at the next step is continuous globally. -/
lemma continuous_m7TestedSuccRhs
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j start : Fin N}
    {t : ℕ} {Z : Config N}
    (htd : Continuous (fun r : ℝ => testedPath α χ row Φ n s N i j start t r Z))
    (hbg : ∀ k : Fin N,
      Continuous (fun r : ℝ => backgroundPath α χ row Φ n s N i j n k r Z)) :
    Continuous (fun r : ℝ => m7TestedSuccRhs α χ row Φ n s N i j start t r Z) := by
  have hsum : Continuous (fun r : ℝ =>
      ∑ k ∈ predictionIndexSet i j,
        predictionQ α χ row N (signB row N)
          (position (testedPath α χ row Φ n s N i j start t r Z -
            backgroundPath α χ row Φ n s N i j n k r Z))
          (velocity (testedPath α χ row Φ n s N i j start t r Z -
            backgroundPath α χ row Φ n s N i j n k r Z))) := by
    refine continuous_finsetSum _ (fun k _ => ?_)
    have hdiff : Continuous (fun r : ℝ =>
        testedPath α χ row Φ n s N i j start t r Z -
          backgroundPath α χ row Φ n s N i j n k r Z) :=
      htd.sub (hbg k)
    have hQ := continuous_predictionQ (α := α) hχ row N (signB row N)
    have hpos : Continuous (fun r : ℝ =>
        position (testedPath α χ row Φ n s N i j start t r Z -
          backgroundPath α χ row Φ n s N i j n k r Z)) :=
      continuous_fst.comp hdiff
    have hvel : Continuous (fun r : ℝ =>
        velocity (testedPath α χ row Φ n s N i j start t r Z -
          backgroundPath α χ row Φ n s N i j n k r Z)) :=
      continuous_snd.comp hdiff
    exact hQ.comp (hpos.prodMk hvel)
  have hsm : Continuous
      (((fun _ : ℝ => ((N : ℝ)⁻¹)) • (fun r : ℝ =>
        ∑ k ∈ predictionIndexSet i j,
          predictionQ α χ row N (signB row N)
            (position (testedPath α χ row Φ n s N i j start t r Z -
              backgroundPath α χ row Φ n s N i j n k r Z))
            (velocity (testedPath α χ row Φ n s N i j start t r Z -
              backgroundPath α χ row Φ n s N i j n k r Z)))) : ℝ → Pos) :=
    (continuous_const (y := ((N : ℝ)⁻¹))).smul hsum
  refine hsm.congr ?_
  intro r
  simp [m7TestedSuccRhs]

/-- Under the clamped-flow hypothesis all background iterates are continuous
in the offset on all of `ℝ`, including negative offsets. -/
lemma clamped_continuous_backgroundPath_all
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ)
    (hχ : SmoothCutoff χ) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N) :
    ∀ t (k : Fin N) (Z : Config N),
      Continuous (fun r : ℝ => backgroundPath α χ row Φ n s N i j t k r Z) := by
  intro t
  induction t with
  | zero =>
      intro k Z
      simpa [backgroundPath] using clamped_independentPath_continuous hclamped s (Z k)
  | succ t ih =>
      intro k Z
      by_cases hkij : k = i ∨ k = j
      · have hpath : (fun r : ℝ => backgroundPath α χ row Φ n s N i j (t + 1) k r Z) =
            fun r : ℝ => independentPath Φ s r (Z k) := by
          funext r
          simp [backgroundPath, hkij]
        rw [hpath]
        exact clamped_independentPath_continuous hclamped s (Z k)
      · have hk : k ∈ predictionIndexSet i j := by
          rw [mem_predictionIndexSet]
          tauto
        have hrhs := continuous_m7BackgroundSuccRhs (Φ := Φ) (n := n) (s := s)
          (N := N) (i := i) (j := j) (t := t) (k := k) (Z := Z) hχ row
          (fun p' => ih p' Z)
        have hcont := continuous_integralUpdate_of_continuous
          (rhs := fun r => m7BackgroundSuccRhs α χ row Φ n s N i j t k r Z)
          (z0 := Z k) hrhs
        refine hcont.congr ?_
        intro r
        exact (m7BackgroundSucc_eq α χ row Φ n s N i j t hk r Z).symm

/-- Under the clamped-flow hypothesis all tested iterates are continuous in
the offset on all of `ℝ`. -/
lemma clamped_continuous_testedPath_all
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ)
    (hχ : SmoothCutoff χ) (n : ℕ) (s : ℝ) (N : ℕ) (i j start : Fin N) :
    ∀ t (Z : Config N),
      Continuous (fun r : ℝ => testedPath α χ row Φ n s N i j start t r Z) := by
  intro t
  induction t with
  | zero =>
      intro Z
      simpa [testedPath] using clamped_independentPath_continuous hclamped s (Z start)
  | succ t ih =>
      intro Z
      have hbg := clamped_continuous_backgroundPath_all (row := row) hclamped hχ n s N i j n
      have hrhs := continuous_m7TestedSuccRhs (Φ := Φ) (n := n) (s := s)
        (N := N) (i := i) (j := j) (start := start) (t := t) (Z := Z) hχ row
        (ih Z) (fun k => hbg k Z)
      have hcont := continuous_integralUpdate_of_continuous
        (rhs := fun r => m7TestedSuccRhs α χ row Φ n s N i j start t r Z)
        (z0 := Z start) hrhs
      refine hcont.congr ?_
      intro r
      exact (m7TestedSucc_eq α χ row Φ n s N i j start t r Z).symm

/-- Derivative of a background successor in the offset at every real offset
(including negative offsets), under the clamped-flow hypothesis. -/
lemma clamped_hasDerivAt_backgroundPath_succ
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ)
    (hχ : SmoothCutoff χ) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N)
    (t : ℕ) {k : Fin N} (hk : k ∈ predictionIndexSet i j) (u : ℝ) (Z : Config N) :
    HasDerivAt (fun r : ℝ => backgroundPath α χ row Φ n s N i j (t + 1) k r Z)
      (velocity (backgroundPath α χ row Φ n s N i j (t + 1) k u Z),
        m7BackgroundSuccRhs α χ row Φ n s N i j t k u Z) u := by
  have hprev := clamped_continuous_backgroundPath_all (row := row) hclamped hχ n s N i j t
  have hrhs : Continuous (fun r : ℝ => m7BackgroundSuccRhs α χ row Φ n s N i j t k r Z) :=
    continuous_m7BackgroundSuccRhs hχ row (fun p' => hprev p' Z)
  have heq : (fun r : ℝ => backgroundPath α χ row Φ n s N i j (t + 1) k r Z) =
      fun r : ℝ => integralUpdate (fun q => m7BackgroundSuccRhs α χ row Φ n s N i j t k q Z)
        (Z k) r := by
    funext r
    exact m7BackgroundSucc_eq α χ row Φ n s N i j t hk r Z
  rw [heq]
  rw [m7BackgroundSucc_eq α χ row Φ n s N i j t hk u Z]
  exact hasDerivAt_integralUpdate_of_continuous (z0 := Z k) hrhs u

/-- Derivative of a tested successor in the offset at every real offset. -/
lemma clamped_hasDerivAt_testedPath_succ
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ)
    (hχ : SmoothCutoff χ) (n : ℕ) (s : ℝ) (N : ℕ) (i j start : Fin N)
    (t : ℕ) (u : ℝ) (Z : Config N) :
    HasDerivAt (fun r : ℝ => testedPath α χ row Φ n s N i j start (t + 1) r Z)
      (velocity (testedPath α χ row Φ n s N i j start (t + 1) u Z),
        m7TestedSuccRhs α χ row Φ n s N i j start t u Z) u := by
  have hprev := clamped_continuous_testedPath_all (row := row) hclamped hχ n s N i j start t Z
  have hbg := clamped_continuous_backgroundPath_all (row := row) hclamped hχ n s N i j n
  have hrhs : Continuous
      (fun r : ℝ => m7TestedSuccRhs α χ row Φ n s N i j start t r Z) :=
    continuous_m7TestedSuccRhs hχ row hprev (fun k => hbg k Z)
  have heq : (fun r : ℝ => testedPath α χ row Φ n s N i j start (t + 1) r Z) =
      fun r : ℝ => integralUpdate
        (fun q => m7TestedSuccRhs α χ row Φ n s N i j start t q Z) (Z start) r := by
    funext r
    exact m7TestedSucc_eq α χ row Φ n s N i j start t r Z
  rw [heq]
  rw [m7TestedSucc_eq α χ row Φ n s N i j start t u Z]
  exact hasDerivAt_integralUpdate_of_continuous (z0 := Z start) hrhs u


end RieszChaos.ProofsB.S11Migrate.M7
