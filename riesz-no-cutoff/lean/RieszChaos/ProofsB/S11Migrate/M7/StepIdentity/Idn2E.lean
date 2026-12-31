module

public import RieszChaos.ProofsB.S11Migrate.M7.StepIdentity.Idn2D
public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundStep
public import RieszChaos.ProofsB.S11Migrate.M7.M7TestedPointwise
public import RieszChaos.ProofsB.S5.Tested.TestedVariationDefs
public import RieszChaos.ProofsB.S5.Tested.TestedStep
public import RieszChaos.ProofsB.S3.GoodAux

/-! # Tested step identities (IDN part B, file E)

For a tested update `t + 1` started at mark `i`: the forcing identity, the velocity and
position identities (boundary value at offset zero), the continuity of the forcing and of the
velocity variation, and the integrability of the two coefficient families. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected
open RieszChaos.ProofsB.S5Additive

/-- Relative tested-minus-background path. -/
noncomputable def idnb_tDiff {N : ℕ} (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (i j start : Fin N) (t : ℕ) (k : Fin N)
    (σ q : ℝ) (Z : Config N) : Phase :=
  testedPath α χ row Φ n σ N i j start t q Z - backgroundPath α χ row Φ n σ N i j n k q Z

/-- One summand of the tested update integrand. -/
noncomputable def idnb_tTerm {N : ℕ} (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (i j start : Fin N) (t : ℕ) (k : Fin N)
    (σ q : ℝ) (Z : Config N) : Pos :=
  predictionQ α χ row N (signB row N)
    (position (idnb_tDiff α χ row Φ n i j start t k σ q Z))
    (velocity (idnb_tDiff α χ row Φ n i j start t k σ q Z))

lemma idnb_tDiff_contDiff {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath Φ p.1 p.2.1 p.2.2))
    (n : ℕ) (i j start : Fin N) (t : ℕ) (k : Fin N) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      idnb_tDiff α χ row Φ n i j start t k p.1 p.2.1 p.2.2) :=
  (idnb_testedPath_contDiff hχ hrow hN hΦ n i j start t).sub
    (idnb_background_contDiff hχ hrow hN hΦ n i j n k)

lemma idnb_tTerm_contDiff {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath Φ p.1 p.2.1 p.2.2))
    (n : ℕ) (i j start : Fin N) (t : ℕ) (k : Fin N) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      idnb_tTerm α χ row Φ n i j start t k p.1 p.2.1 p.2.2) :=
  (idnb_predictionQ_contDiff (α := α) hχ row hN (signB_pos' row hN)).comp
    (idnb_tDiff_contDiff hχ hrow hN hΦ n i j start t k)

lemma idnb_rhsT_contDiff' {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath Φ p.1 p.2.1 p.2.2))
    (n : ℕ) (i j start : Fin N) (t : ℕ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      idnb_rhsT α χ row Φ n N i j start t p.1 p.2.1 p.2.2) := by
  unfold idnb_rhsT
  refine ContDiff.const_smul _ ?_
  exact ContDiff.sum (fun k _ => idnb_tTerm_contDiff (α := α) hχ hrow hN hΦ n i j start t k)

/-- The forcing of one tested update is the chain-rule derivative `m7TestedStepDerivVariationTs`. -/
theorem idnb_tested_forcing {α T : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath flow.Φ p.1 p.2.1 p.2.2))
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (i j : Fin N) (t : ℕ)
    {Z : Config N} (r : ℝ) :
    mathcalTsGen α T N s r Z (fun σ q Z' => idnb_rhsT α χ row flow.Φ n N i j i t σ q Z') =
      m7TestedStepDerivVariationTs α T χ row flow.Φ n s N i j t Z r := by
  have hC : ∀ k : Fin N, ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      idnb_tTerm α χ row flow.Φ n i j i t k p.1 p.2.1 p.2.2) := fun k =>
    idnb_tTerm_contDiff (α := α) hχ hrow hN hΦ n i j i t k
  have hS : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      ∑ k ∈ predictionIndexSet i j, idnb_tTerm α χ row flow.Φ n i j i t k p.1 p.2.1 p.2.2) :=
    ContDiff.sum (fun k _ => hC k)
  have hrw : (fun σ q Z' => idnb_rhsT α χ row flow.Φ n N i j i t σ q Z') =
      fun σ q Z' => ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
        idnb_tTerm α χ row flow.Φ n i j i t k σ q Z' := rfl
  have hQ := idnb_predictionQ_contDiff (α := α) hχ row hN (signB_pos' row hN)
  rw [hrw, idnb_tsGen_smul (G := fun σ q Z' => ∑ k ∈ predictionIndexSet i j,
      idnb_tTerm α χ row flow.Φ n i j i t k σ q Z') ((N : ℝ)⁻¹) hs hS]
  rw [idnb_tsGen_sum (predictionIndexSet i j)
    (G := fun k σ q Z' => idnb_tTerm α χ row flow.Φ n i j i t k σ q Z') hs
    (fun k _ => hC k)]
  unfold m7TestedStepDerivVariationTs
  rw [one_div]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hX := idnb_tDiff_contDiff (α := α) hχ hrow hN hΦ n i j i t k
  have h1 := idnb_tsGen_comp (α := α) (T := T) (N := N) (s := s) (u := r) (Z := Z)
    (G := idnb_tDiff α χ row flow.Φ n i j i t k)
    (Ψ := fun q : Pos × Pos => predictionQ α χ row N (signB row N) q.1 q.2)
    hQ hs hX
  have h2 : mathcalTsGen α T N s r Z (idnb_tDiff α χ row flow.Φ n i j i t k) =
      testedVariationTs α T χ row flow.Φ n s N i j i t r Z -
        backgroundVariationTs α T χ row flow.Φ n s N i j n k r Z :=
    idnb_tsGen_sub (G₁ := fun σ q Z' => testedPath α χ row flow.Φ n σ N i j i t q Z')
      (G₂ := fun σ q Z' => backgroundPath α χ row flow.Φ n σ N i j n k q Z') hs
      (idnb_testedPath_contDiff hχ hrow hN hΦ n i j i t)
      (idnb_background_contDiff hχ hrow hN hΦ n i j n k)
  exact h1.trans (by rw [h2]; rfl)

/-- Continuity of the tested forcing in the offset. -/
theorem idnb_tested_deriv_cont {α T : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath flow.Φ p.1 p.2.1 p.2.2))
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (i j : Fin N) (t : ℕ) {Z : Config N} :
    Continuous (fun r : ℝ => m7TestedStepDerivVariationTs α T χ row flow.Φ n s N i j t Z r) := by
  have h : (fun r : ℝ => m7TestedStepDerivVariationTs α T χ row flow.Φ n s N i j t Z r) =
      fun r : ℝ => mathcalTsGen α T N s r Z
        (fun σ q Z' => idnb_rhsT α χ row flow.Φ n N i j i t σ q Z') :=
    funext (fun r => (idnb_tested_forcing flow hχ hrow hN hΦ n hs i j t r).symm)
  rw [h]
  exact idnb_tsGen_continuous (G := fun σ q Z' => idnb_rhsT α χ row flow.Φ n N i j i t σ q Z') hs
    (idnb_rhsT_contDiff' (α := α) hχ hrow hN hΦ n i j i t)

/-- Velocity identity of one tested update, at any offset. -/
theorem idnb_tested_velocity_eq {α T : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath flow.Φ p.1 p.2.1 p.2.2))
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hid : ∀ z : Phase, flow.Φ s s z = z) (i j : Fin N) (t : ℕ) (u : ℝ) {Z : Config N} :
    velocity (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) u Z) =
      m7TestedStepVelocityVariationTs α T χ row flow.Φ n s N i j t Z u := by
  have hG : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      testedPath α χ row flow.Φ n p.1 N i j i (t + 1) p.2.1 p.2.2) :=
    idnb_testedPath_contDiff hχ hrow hN hΦ n i j i (t + 1)
  have hrT := idnb_rhsT_contDiff' (α := α) hχ hrow hN hΦ n i j i t
  have hvel : velocity (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) u Z) =
      mathcalTsGen α T N s u Z (fun σ q Z' =>
        velocity (testedPath α χ row flow.Φ n σ N i j i (t + 1) q Z')) :=
    (idnb_tsGen_vel (G := fun σ q Z' => testedPath α χ row flow.Φ n σ N i j i (t + 1) q Z')
      hs hG).symm
  have hfun : (fun σ q Z' => velocity (testedPath α χ row flow.Φ n σ N i j i (t + 1) q Z')) =
      fun σ q Z' => velocity (Z' i) + ∫ r in (0 : ℝ)..q,
        idnb_rhsT α χ row flow.Φ n N i j i t σ r Z' := rfl
  rw [hvel, hfun]
  have hsplit : mathcalTsGen α T N s u Z (fun σ r Z' =>
      velocity (Z' i) + ∫ q in (0 : ℝ)..r, idnb_rhsT α χ row flow.Φ n N i j i t σ q Z') =
      mathcalTsGen α T N s u Z (fun _ _ Z' => velocity (Z' i)) +
        mathcalTsGen α T N s u Z (fun σ r Z' =>
          ∫ q in (0 : ℝ)..r, idnb_rhsT α χ row flow.Φ n N i j i t σ q Z') :=
    idnb_tsGen_add (G₁ := fun _ _ Z' => velocity (Z' i))
      (G₂ := fun σ r Z' => ∫ q in (0 : ℝ)..r, idnb_rhsT α χ row flow.Φ n N i j i t σ q Z')
      hs (idnb_vel_mark_contDiff i)
      (idnb_primitive_contDiff (g := fun σ r Z' => idnb_rhsT α χ row flow.Φ n N i j i t σ r Z') hrT)
  rw [hsplit, idnb_tsGen_velocity i hs,
    idnb_tsGen_primitive (g := fun σ q Z' => idnb_rhsT α χ row flow.Φ n N i j i t σ q Z') hs hrT]
  have hint : ∫ r in (0 : ℝ)..u, mathcalTsGen α T N s r Z
      (fun σ q Z' => idnb_rhsT α χ row flow.Φ n N i j i t σ q Z') =
      ∫ r in (0 : ℝ)..u, m7TestedStepDerivVariationTs α T χ row flow.Φ n s N i j t Z r :=
    intervalIntegral.integral_congr (fun r _ => idnb_tested_forcing flow hχ hrow hN hΦ n hs i j t r)
  rw [hint]
  have hz1 : ∀ t' Z', testedPath α χ row flow.Φ n s N i j i t' 0 Z' = Z' i :=
    fun t' Z' => idnb_tp_zero s hid t' Z'
  have hz2 : ∀ k Z', backgroundPath α χ row flow.Φ n s N i j n k 0 Z' = Z' k :=
    fun k Z' => idnb_bg_zero s hid n k Z'
  have hr0 : idnb_rhsT α χ row flow.Φ n N i j i t s 0 Z =
      ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
        predictionQ α χ row N (signB row N) (position (Z i - Z k)) (velocity (Z i - Z k)) := by
    unfold idnb_rhsT
    simp only [hz1, hz2]
  unfold m7TestedStepVelocityVariationTs testedStepBoundary
  rw [hr0, one_div]
  abel

/-- Position identity of one tested update. -/
theorem idnb_tested_position_eq {α T : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath flow.Φ p.1 p.2.1 p.2.2))
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hid : ∀ z : Phase, flow.Φ s s z = z) (i j : Fin N) (t : ℕ) (u : ℝ) {Z : Config N} :
    position (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) u Z) =
      ∫ r in (0 : ℝ)..u, m7TestedStepVelocityVariationTs α T χ row flow.Φ n s N i j t Z r := by
  have hG : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      testedPath α χ row flow.Φ n p.1 N i j i (t + 1) p.2.1 p.2.2) :=
    idnb_testedPath_contDiff hχ hrow hN hΦ n i j i (t + 1)
  have hrT := idnb_rhsT_contDiff' (α := α) hχ hrow hN hΦ n i j i t
  have hHC : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      velocity (p.2.2 i) + ∫ q in (0 : ℝ)..p.2.1, idnb_rhsT α χ row flow.Φ n N i j i t p.1 q p.2.2) :=
    (idnb_vel_mark_contDiff i).add
      (idnb_primitive_contDiff (g := fun σ r Z' => idnb_rhsT α χ row flow.Φ n N i j i t σ r Z') hrT)
  have hpos : position (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) u Z) =
      mathcalTsGen α T N s u Z (fun σ q Z' =>
        position (testedPath α χ row flow.Φ n σ N i j i (t + 1) q Z')) :=
    (idnb_tsGen_pos (G := fun σ q Z' => testedPath α χ row flow.Φ n σ N i j i (t + 1) q Z')
      hs hG).symm
  have hfunp : (fun σ q Z' => position (testedPath α χ row flow.Φ n σ N i j i (t + 1) q Z')) =
      fun σ q Z' => position (Z' i) + ∫ r' in (0 : ℝ)..q,
        (velocity (Z' i) + ∫ r'' in (0 : ℝ)..r', idnb_rhsT α χ row flow.Φ n N i j i t σ r'' Z') := rfl
  rw [hpos, hfunp]
  have hsplit : mathcalTsGen α T N s u Z (fun σ r Z' =>
      position (Z' i) + ∫ r' in (0 : ℝ)..r,
        (velocity (Z' i) + ∫ q in (0 : ℝ)..r', idnb_rhsT α χ row flow.Φ n N i j i t σ q Z')) =
      mathcalTsGen α T N s u Z (fun _ _ Z' => position (Z' i)) +
        mathcalTsGen α T N s u Z (fun σ r Z' => ∫ r' in (0 : ℝ)..r,
          (velocity (Z' i) + ∫ q in (0 : ℝ)..r', idnb_rhsT α χ row flow.Φ n N i j i t σ q Z')) :=
    idnb_tsGen_add (G₁ := fun _ _ Z' => position (Z' i))
      (G₂ := fun σ r Z' => ∫ r' in (0 : ℝ)..r,
        (velocity (Z' i) + ∫ q in (0 : ℝ)..r', idnb_rhsT α χ row flow.Φ n N i j i t σ q Z'))
      hs (idnb_pos_mark_contDiff i)
      (idnb_primitive_contDiff (g := fun σ r Z' => velocity (Z' i) +
        ∫ q in (0 : ℝ)..r, idnb_rhsT α χ row flow.Φ n N i j i t σ q Z') hHC)
  rw [hsplit, idnb_tsGen_pos_mark i hs,
    idnb_tsGen_primitive (g := fun σ q Z' => velocity (Z' i) +
      ∫ q' in (0 : ℝ)..q, idnb_rhsT α χ row flow.Φ n N i j i t σ q' Z') hs hHC]
  have hHpt : ∀ r : ℝ, mathcalTsGen α T N s r Z (fun σ q Z' => velocity (Z' i) +
      ∫ q' in (0 : ℝ)..q, idnb_rhsT α χ row flow.Φ n N i j i t σ q' Z') =
      m7TestedStepVelocityVariationTs α T χ row flow.Φ n s N i j t Z r := by
    intro r
    rw [← idnb_tested_velocity_eq flow hχ hrow hN hΦ n hs hid i j t r (Z := Z)]
    show _ = velocity (mathcalTsGen α T N s r Z
      (fun σ q Z' => testedPath α χ row flow.Φ n σ N i j i (t + 1) q Z'))
    rw [← idnb_tsGen_vel (G := fun σ q Z' => testedPath α χ row flow.Φ n σ N i j i (t + 1) q Z')
      hs hG]
    rfl
  rw [intervalIntegral.integral_congr (fun r _ => hHpt r)]
  simp only [intervalIntegral.integral_same, add_zero]
  abel

end RieszChaos.ProofsB.S11Migrate.M7
