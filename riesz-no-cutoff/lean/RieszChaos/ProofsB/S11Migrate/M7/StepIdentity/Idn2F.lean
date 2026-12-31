module

public import RieszChaos.ProofsB.S11Migrate.M7.StepIdentity.Idn2E
public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundFinal
public import RieszChaos.ProofsB.S11Migrate.M7.M7TestedStep
public import RieszChaos.ProofsB.Zero.ZflFlow
public import RieszChaos.ProofsB.SignCore.SglPath
public import RieszChaos.ProofsB.IndependentFlowSupport

/-! # Integrability and the two final step identities (IDN part B, file F)

Coefficient integrability (from the library lemma `m7Coeff_intervalIntegrable`, which needs
`d < 1`; this follows from `d ≤ 2 - α` and `1 < α`), then the structures
`M7BackgroundStepIdentity` and `M7TestedStepIdentity`, then the final theorems. -/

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

/-- Continuity of a jointly `C¹` family along a slice in the offset variable. -/
lemma idnb_slice_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {F : ℝ → ℝ → Config N → E}
    (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => F p.1 p.2.1 p.2.2))
    (s : ℝ) (Z : Config N) : Continuous (fun r : ℝ => F s r Z) :=
  hF.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))

lemma idnb_hd_lt_one {α : ℝ} {row : ScalesRow} (hα : IsRieszExponent α)
    (hd : (row.d : ℝ) ≤ 2 - α) : (row.d : ℝ) < 1 := by
  have := IsRieszExponent.one_lt hα
  linarith

lemma idnb_not_of_mem {N : ℕ} {i j k : Fin N} (h : k ∈ predictionIndexSet i j) :
    ¬ (k = i ∨ k = j) := by
  rintro (h' | h')
  · exact (mem_predictionIndexSet.1 h).1 h'
  · exact (mem_predictionIndexSet.1 h).2 h'

/-- Integrability of the tested `A` coefficient. -/
theorem idnb_coeffA_int {α T : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (hd1 : (row.d : ℝ) < 1)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath flow.Φ p.1 p.2.1 p.2.2))
    (n : ℕ) {s : ℝ} (i j : Fin N) (t : ℕ) (Z : Config N) (k : Fin N) :
    IntervalIntegrable (fun r => testedStepCoeffA α χ row flow.Φ n s N i j t Z k r)
      volume (0 : ℝ) (signH row N) := by
  have hT := idnb_tDiff_contDiff (α := α) (χ := χ) (row := row) (Φ := flow.Φ) hχ hrow hN hΦ
    n i j i t k
  have hY : ContinuousOn (fun r : ℝ => testedStepRelPos α χ row flow.Φ n s N i j t Z k r)
      (Set.Icc (0 : ℝ) (signH row N)) :=
    (continuous_fst.comp (idnb_slice_cont (F := fun σ q Z' => idnb_tDiff α χ row flow.Φ n i j i t k σ q Z')
      hT s Z)).continuousOn
  have hW : ContinuousOn (fun r : ℝ => testedStepRelVel α χ row flow.Φ n s N i j t Z k r)
      (Set.Icc (0 : ℝ) (signH row N)) :=
    (continuous_snd.comp (idnb_slice_cont (F := fun σ q Z' => idnb_tDiff α χ row flow.Φ n i j i t k σ q Z')
      hT s Z)).continuousOn
  have hl : 0 < signB row N := signB_pos' row hN
  have hlh : signB row N ≤ signH row N := signB_le_signH row hrow hN
  exact m7Coeff_intervalIntegrable hrow hd1 hN hl hlh hY hW 2

/-- Integrability of the tested independent coefficient. -/
theorem idnb_coeffI_int {T α : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (hd1 : (row.d : ℝ) < 1)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath flow.Φ p.1 p.2.1 p.2.2))
    {s : ℝ} (i k : Fin N) (Z : Config N) :
    IntervalIntegrable (testedStepCoeffI row N flow.Φ s i k Z) volume (0 : ℝ) (signH row N) := by
  have hA : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => independentPath flow.Φ p.1 p.2.1 (Z i)) :=
    hΦ.comp (by fun_prop : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      ((p.1, p.2.1, Z i) : ℝ × ℝ × Phase)))
  have hB : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => independentPath flow.Φ p.1 p.2.1 (Z k)) :=
    hΦ.comp (by fun_prop : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      ((p.1, p.2.1, Z k) : ℝ × ℝ × Phase)))
  have hI : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      independentPath flow.Φ p.1 p.2.1 (Z i) - independentPath flow.Φ p.1 p.2.1 (Z k)) :=
    hA.sub hB
  have hY : ContinuousOn (fun r : ℝ => testedStepIndPos flow.Φ s N i k Z r)
      (Set.Icc (0 : ℝ) (signH row N)) :=
    (continuous_fst.comp (idnb_slice_cont (E := Phase) (F := fun σ q _ => independentPath flow.Φ σ q (Z i) -
      independentPath flow.Φ σ q (Z k)) hI s Z)).continuousOn
  have hW : ContinuousOn (fun r : ℝ => testedStepIndVel flow.Φ s N i k Z r)
      (Set.Icc (0 : ℝ) (signH row N)) :=
    (continuous_snd.comp (idnb_slice_cont (E := Phase) (F := fun σ q _ => independentPath flow.Φ σ q (Z i) -
      independentPath flow.Φ σ q (Z k)) hI s Z)).continuousOn
  have hl : 0 < signB row N := signB_pos' row hN
  have hlh : signB row N ≤ signH row N := signB_le_signH row hrow hN
  exact m7Coeff_intervalIntegrable hrow hd1 hN hl hlh hY hW 3

/-- Continuity of the tested velocity variation in its offset. -/
theorem idnb_tested_vel_cont {α T : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath flow.Φ p.1 p.2.1 p.2.2))
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (i j : Fin N) (t : ℕ) {Z : Config N} :
    Continuous (fun v : ℝ => m7TestedStepVelocityVariationTs α T χ row flow.Φ n s N i j t Z v) := by
  unfold m7TestedStepVelocityVariationTs
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun a b => (idnb_tested_deriv_cont flow hχ hrow hN hΦ n hs i j t (Z := Z)).intervalIntegrable a b) 0)

/-- **Background step identity.** -/
theorem idnb_background_identity {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hp : RieszChaos.ProofsB.SgcPath α T f) (flow : IndependentVlasovFlow α T f)
    (hcl : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath flow.Φ p.1 p.2.1 p.2.2))
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (i j : Fin N) (hij : i ≠ j) (Z : Config N) :
    M7BackgroundStepIdentity α T f χ row flow n s N i j Z := by
  have hid : ∀ z : Phase, flow.Φ s s z = z := fun z =>
    flow.characteristic.identity s (show s ∈ Set.Icc (0 : ℝ) (T + 1) from ⟨hs.1, by linarith [hs.2]⟩) z
  exact {
    continuous_variation := fun t k _ =>
      idnb_bg_cont flow hχ hrow hN hΦ n hs i j t k (Z := Z)
    velocity_eq := fun t k hk u _ =>
      idnb_bg_velocity_eq flow hχ hrow hN hΦ n hs hid i j t k (idnb_not_of_mem hk) (Z := Z) u
    position_eq := fun t k hk u _ =>
      idnb_bg_position_eq flow hχ hrow hN hΦ n hs hid i j t k (idnb_not_of_mem hk) (Z := Z) u }

/-- **Tested step identity.** -/
theorem idnb_tested_identity {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hp : RieszChaos.ProofsB.SgcPath α T f) (flow : IndependentVlasovFlow α T f)
    (hcl : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath flow.Φ p.1 p.2.1 p.2.2))
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (i j : Fin N) (hij : i ≠ j) (Z : Config N) :
    M7TestedStepIdentity α T f χ row flow n s N i j Z := by
  have hid : ∀ z : Phase, flow.Φ s s z = z := fun z =>
    flow.characteristic.identity s (show s ∈ Set.Icc (0 : ℝ) (T + 1) from ⟨hs.1, by linarith [hs.2]⟩) z
  have hd1 : (row.d : ℝ) < 1 := idnb_hd_lt_one hα hd
  exact {
    vel_eq := fun t u _ =>
      idnb_tested_velocity_eq flow hχ hrow hN hΦ n hs hid i j t u (Z := Z)
    pos_eq := fun t u _ =>
      idnb_tested_position_eq flow hχ hrow hN hΦ n hs hid i j t u (Z := Z)
    deriv_int := fun t =>
      (idnb_tested_deriv_cont flow hχ hrow hN hΦ n hs i j t (Z := Z)).intervalIntegrable _ _
    vel_int := fun t =>
      (idnb_tested_vel_cont flow hχ hrow hN hΦ n hs i j t (Z := Z)).intervalIntegrable _ _
    coeff_int := fun t k _ => idnb_coeffA_int flow hχ hrow hN hd1 hΦ n i j t Z k
    ind_coeff_int := fun k _ => idnb_coeffI_int flow hrow hN hd1 hΦ i k Z }

end RieszChaos.ProofsB.S11Migrate.M7

