module

public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M3EndpointCore
public import RieszChaos.ProofsB.S5.Tested.TestedStep

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected
open RieszChaos.ProofsB.S5Additive

/-- Value of `mathcalTs` at offset zero for a family whose offset-zero slice is
the identity in one mark and whose offset derivative at zero is a prescribed
phase vector. -/
lemma m3_mathcalTs_zero_of_values
    {α T : ℝ} {N : ℕ} {s : ℝ} {Z : Config N} {k : Fin N}
    {A : ℝ → ℝ → Config N → Phase} {w : Phase}
    (hσ : derivWithin (fun σ : ℝ => A σ 0 Z)
      (profileTimeInterval T) s = 0)
    (hr : deriv (fun r : ℝ => A s r Z) 0 = w)
    (hzero : ∀ Z' : Config N, A s 0 Z' = Z' k) :
    mathcalTs α T N s 0 Z A =
      (velocity (Z k), newtonAccel α N Z k) - w := by
  unfold mathcalTs
  have hgen : phaseNewtonGenerator α N Z (A s 0) =
      (velocity (Z k), newtonAccel α N Z k) := by
    have hfun : A s 0 = fun Z' : Config N => Z' k := funext hzero
    rw [hfun]
    have h := RieszChaos.ProofsB.S10.phaseNewtonGenerator_single α Z
      (fun z : Phase => z) k
    have hfid : fderiv ℝ (fun z : Phase => z) (Z k) =
        ContinuousLinearMap.id ℝ Phase := by simp
    rw [hfid] at h
    simpa using h
  rw [hgen, hσ, hr]
  simp

lemma m3_backgroundVariation_zero_deriv
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) {N : ℕ}
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) (i j : Fin N) (t : ℕ) (k : Fin N)
    (hk : k ∈ predictionIndexSet i j) (Z : Config N) :
    deriv (fun r : ℝ => backgroundPath α χ row flow.Φ n s N i j (t + 1) k r Z) 0 =
      (velocity (Z k), bgRhs α χ row flow.Φ n s N i j t Z k 0) := by
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hder := m3_clamped_backgroundPath_succ_hasDerivAt (f := f) (row := row)
    hf flow hclamped hχ n s N i j t k hk Z 0
  rw [hder.deriv]
  have hv0 : velocity (backgroundPath α χ row flow.Φ n s N i j (t + 1) k 0 Z) =
      velocity (Z k) := by
    rw [RieszChaos.backgroundPath_zero flow.characteristic hsP χ row n N i j
      (t + 1) k Z]
  rw [hv0]

lemma m3_testedVariation_zero_deriv
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) {N : ℕ}
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) (i j : Fin N) (t : ℕ) (Z : Config N) :
    deriv (fun r : ℝ => testedPath α χ row flow.Φ n s N i j i (t + 1) r Z) 0 =
      (velocity (Z i), testedRhs α χ row flow.Φ n s N i j i t Z 0) := by
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hder := m3_clamped_testedPath_succ_hasDerivAt (f := f) (row := row)
    hf flow hclamped hχ n s N i j i t Z 0
  rw [hder.deriv]
  have hv0 : velocity (testedPath α χ row flow.Φ n s N i j i (t + 1) 0 Z) =
      velocity (Z i) := by
    rw [RieszChaos.testedPath_zero flow.characteristic hsP χ row n N i j i
      (t + 1) Z]
  rw [hv0]

lemma m3_bgRhs_zero_eq
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (n : ℕ) (N : ℕ) (i j : Fin N) (t : ℕ) (Z : Config N) (k : Fin N) :
    bgRhs α χ row Φ n s N i j t Z k 0 =
      ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
        predictionQ α χ row N
          (if t + 1 = n then signBPrime row N else signB row N)
          (position (Z k - Z p')) (velocity (Z k - Z p')) := by
  classical
  unfold bgRhs
  congr 1
  refine Finset.sum_congr rfl ?_
  intro p' hp'
  have hk : backgroundPath α χ row Φ n s N i j t k 0 Z = Z k :=
    RieszChaos.backgroundPath_zero hΦ hs χ row n N i j t k Z
  have hp : backgroundPath α χ row Φ n s N i j t p' 0 Z = Z p' :=
    RieszChaos.backgroundPath_zero hΦ hs χ row n N i j t p' Z
  rw [hk, hp]

lemma m3_testedRhs_zero_eq
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (n : ℕ) (N : ℕ) (i j start : Fin N) (t : ℕ) (Z : Config N) :
    testedRhs α χ row Φ n s N i j start t Z 0 =
      ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
        predictionQ α χ row N (signB row N)
          (position (Z start - Z k)) (velocity (Z start - Z k)) := by
  classical
  unfold testedRhs
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hstart : testedPath α χ row Φ n s N i j start t 0 Z = Z start :=
    RieszChaos.testedPath_zero hΦ hs χ row n N i j start t Z
  have hbk : backgroundPath α χ row Φ n s N i j n k 0 Z = Z k :=
    RieszChaos.backgroundPath_zero hΦ hs χ row n N i j n k Z
  rw [hstart, hbk]

/-- Endpoint value of a background successor variation at offset zero. -/
theorem m3_clamped_backgroundVariation_zero_value
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) {N : ℕ}
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) (i j : Fin N) (t : ℕ) (k : Fin N)
    (hk : k ∈ predictionIndexSet i j) (Z : Config N) :
    backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k 0 Z =
      ((0 : Pos), newtonAccel α N Z k - bgRhs α χ row flow.Φ n s N i j t Z k 0) := by
  have hT : 0 < T := hf.hT
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
    (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1)) s hsP
  let A : ℝ → ℝ → Config N → Phase :=
    fun σ r Z' => backgroundPath α χ row flow.Φ n σ N i j (t + 1) k r Z'
  have hσ : derivWithin (fun σ : ℝ => A σ 0 Z) (profileTimeInterval T) s = 0 := by
    have hconst : HasDerivWithinAt (fun σ : ℝ => A σ 0 Z) 0
        (profileTimeInterval T) s := by
      refine (hasDerivWithinAt_const s (profileTimeInterval T) (Z k)).congr ?_ ?_
      · intro σ hσ
        simp only [A]
        exact RieszChaos.backgroundPath_zero flow.characteristic hσ χ row n N i j
          (t + 1) k Z
      · simp only [A]
        exact RieszChaos.backgroundPath_zero flow.characteristic hsP χ row n N i j
          (t + 1) k Z
    exact hconst.derivWithin huniq
  have hr := m3_backgroundVariation_zero_deriv (f := f) (row := row)
    hf flow hclamped hχ hs n i j t k hk Z
  have hzero : ∀ Z' : Config N, A s 0 Z' = Z' k := fun Z' =>
    RieszChaos.backgroundPath_zero flow.characteristic hsP χ row n N i j
      (t + 1) k Z'
  have hval := m3_mathcalTs_zero_of_values (α := α) (T := T) (s := s)
    (Z := Z) (k := k) (A := A) (w := (velocity (Z k),
      bgRhs α χ row flow.Φ n s N i j t Z k 0)) hσ hr hzero
  change mathcalTs α T N s 0 Z A =
    ((0 : Pos), newtonAccel α N Z k - bgRhs α χ row flow.Φ n s N i j t Z k 0)
  rw [hval]
  ext <;> simp [velocity]

/-- Endpoint check for the background step identity: under the clamped-flow
hypothesis, the `u = 0` velocity identity holds for every `t` and every
`k ∈ predictionIndexSet i j`, with no good-event hypothesis. -/
theorem m3_clamped_backgroundStep_velocity_eq_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) {N : ℕ}
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) (i j : Fin N) (t : ℕ) (k : Fin N)
    (hk : k ∈ predictionIndexSet i j) (Z : Config N) :
    velocity (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k 0 Z) =
      m7BackgroundStepBoundary α χ row N i j k (m7BackgroundStepLval row n t N) Z := by
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  rw [m3_clamped_backgroundVariation_zero_value (f := f) (row := row)
    hf flow hclamped hχ hs n i j t k hk Z,
    m3_bgRhs_zero_eq flow.characteristic hsP n N i j t Z k]
  unfold m7BackgroundStepBoundary m7BackgroundStepLval
  simp only [velocity]
  rw [one_div]

/-- Endpoint check for the background step identity: the `u = 0` position
identity is the zero integral identity. -/
theorem m3_clamped_backgroundStep_position_eq_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) {N : ℕ}
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) (i j : Fin N) (t : ℕ) (k : Fin N)
    (hk : k ∈ predictionIndexSet i j) (Z : Config N) :
    position (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k 0 Z) =
      ∫ r in (0 : ℝ)..0,
        velocity (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k r Z) := by
  rw [m3_clamped_backgroundVariation_zero_value (f := f) (row := row)
    hf flow hclamped hχ hs n i j t k hk Z, intervalIntegral.integral_same]
  rfl

/-- Endpoint value of a tested successor variation at offset zero. -/
theorem m3_clamped_testedVariation_zero_value
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) {N : ℕ}
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) (i j : Fin N) (t : ℕ) (Z : Config N) :
    testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) 0 Z =
      ((0 : Pos), newtonAccel α N Z i -
        testedRhs α χ row flow.Φ n s N i j i t Z 0) := by
  have hT : 0 < T := hf.hT
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
    (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1)) s hsP
  let A : ℝ → ℝ → Config N → Phase :=
    fun σ r Z' => testedPath α χ row flow.Φ n σ N i j i (t + 1) r Z'
  have hσ : derivWithin (fun σ : ℝ => A σ 0 Z) (profileTimeInterval T) s = 0 := by
    have hconst : HasDerivWithinAt (fun σ : ℝ => A σ 0 Z) 0
        (profileTimeInterval T) s := by
      refine (hasDerivWithinAt_const s (profileTimeInterval T) (Z i)).congr ?_ ?_
      · intro σ hσ
        simp only [A]
        exact RieszChaos.testedPath_zero flow.characteristic hσ χ row n N i j i
          (t + 1) Z
      · simp only [A]
        exact RieszChaos.testedPath_zero flow.characteristic hsP χ row n N i j i
          (t + 1) Z
    exact hconst.derivWithin huniq
  have hr := m3_testedVariation_zero_deriv (f := f) (row := row)
    hf flow hclamped hχ hs n i j t Z
  have hzero : ∀ Z' : Config N, A s 0 Z' = Z' i := fun Z' =>
    RieszChaos.testedPath_zero flow.characteristic hsP χ row n N i j i
      (t + 1) Z'
  have hval := m3_mathcalTs_zero_of_values (α := α) (T := T) (s := s)
    (Z := Z) (k := i) (A := A) (w := (velocity (Z i),
      testedRhs α χ row flow.Φ n s N i j i t Z 0)) hσ hr hzero
  change mathcalTs α T N s 0 Z A =
    ((0 : Pos), newtonAccel α N Z i -
      testedRhs α χ row flow.Φ n s N i j i t Z 0)
  rw [hval]
  ext <;> simp [velocity]

/-- Endpoint check for the tested step identity at `u = 0`. -/
theorem m3_clamped_testedStep_velocity_eq_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) {N : ℕ}
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) (i j : Fin N) (t : ℕ) (Z : Config N) :
    velocity (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) 0 Z) =
      testedStepBoundary α χ row N i j Z := by
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  rw [m3_clamped_testedVariation_zero_value (f := f) (row := row)
    hf flow hclamped hχ hs n i j t Z,
    m3_testedRhs_zero_eq flow.characteristic hsP n N i j i t Z]
  unfold testedStepBoundary
  simp only [velocity]
  rw [one_div]

/-- Endpoint check for the tested step identity: the `u = 0` position identity
is the zero integral identity. -/
theorem m3_clamped_testedStep_position_eq_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) {N : ℕ}
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) (i j : Fin N) (t : ℕ) (Z : Config N) :
    position (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) 0 Z) =
      ∫ r in (0 : ℝ)..0,
        velocity (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) r Z) := by
  rw [m3_clamped_testedVariation_zero_value (f := f) (row := row)
    hf flow hclamped hχ hs n i j t Z, intervalIntegral.integral_same]
  rfl

end RieszChaos.ProofsB.S11Migrate.M7
