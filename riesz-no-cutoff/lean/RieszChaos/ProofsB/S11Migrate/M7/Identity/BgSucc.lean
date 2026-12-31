module

public import RieszChaos.ProofsB.S11Migrate.M7.Identity.BgGeneric

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace ContDiff

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-- Joint `C¹` regularity of the background step forcing with the base time
kept as a parameter. -/
lemma m7BackgroundSuccRhs_contDiff
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) (t : ℕ) (k : Fin N) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      m7BackgroundSuccRhs α χ row flow.Φ n p.2.1 N i j t k p.1 p.2.2) := by
  classical
  let lval : ℝ := m7BackgroundStepLval row n t N
  have hlpos : 0 < lval := by
    dsimp [lval, m7BackgroundStepLval]
    split_ifs
    · exact signBPrime_pos' row hN
    · exact signB_pos' row hN
  have hQ : ContDiff ℝ 1 (fun p : Phase => predictionQ α χ row N lval p.1 p.2) :=
    (RieszChaos.contDiff_predictionQ_fun hχ row N lval).of_le
      (by norm_cast : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hP : ∀ p' : Fin N, ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      backgroundPath α χ row flow.Φ n p.2.1 N i j t p' p.1 p.2.2) :=
    fun p' => m6_moving_background_sgc hα hf flow hclamped hχ hrow n hN i j t p'
  have hsum : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      ∑ p' ∈ (predictionIndexSet i j).erase k,
        predictionQ α χ row N lval
          (position (backgroundPath α χ row flow.Φ n p.2.1 N i j t k p.1 p.2.2 -
            backgroundPath α χ row flow.Φ n p.2.1 N i j t p' p.1 p.2.2))
          (velocity (backgroundPath α χ row flow.Φ n p.2.1 N i j t k p.1 p.2.2 -
            backgroundPath α χ row flow.Φ n p.2.1 N i j t p' p.1 p.2.2))) := by
    refine ContDiff.sum (fun p' _hp' => ?_)
    have hdiff := (hP k).sub (hP p')
    have hcomp := hQ.comp hdiff
    simpa [Function.comp_def, position, velocity] using hcomp
  have hsm : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
        predictionQ α χ row N lval
          (position (backgroundPath α χ row flow.Φ n p.2.1 N i j t k p.1 p.2.2 -
            backgroundPath α χ row flow.Φ n p.2.1 N i j t p' p.1 p.2.2))
          (velocity (backgroundPath α χ row flow.Φ n p.2.1 N i j t k p.1 p.2.2 -
            backgroundPath α χ row flow.Φ n p.2.1 N i j t p' p.1 p.2.2))) :=
    (contDiff_const (c := ((N : ℝ)⁻¹))).smul hsum
  simpa [m7BackgroundSuccRhs, lval] using hsm

/-- The forcing family evaluated at offset zero is the unscaled sum at the
original marks. -/
lemma m7BackgroundSuccRhs_zero_eq
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f}
    {n : ℕ} {s : ℝ} (hsP : s ∈ profileTimeInterval T)
    {N : ℕ} (i j : Fin N) (t : ℕ) (k : Fin N) (Z : Config N) :
    m7BackgroundSuccRhs α χ row flow.Φ n s N i j t k 0 Z =
      ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
        predictionQ α χ row N (m7BackgroundStepLval row n t N)
          (position (Z k - Z p')) (velocity (Z k - Z p')) := by
  classical
  unfold m7BackgroundSuccRhs
  congr 1
  refine Finset.sum_congr rfl (fun p' _hp' => ?_)
  rw [RieszChaos.backgroundPath_zero flow.characteristic hsP χ row n N i j t k Z,
    RieszChaos.backgroundPath_zero flow.characteristic hsP χ row n N i j t p' Z]

/-- The background boundary value equals `newtonAccel - rhs(s,0)`. -/
lemma m7BackgroundStepBoundary_eq_newton_sub_rhs
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f}
    {n : ℕ} {s : ℝ} (hsP : s ∈ profileTimeInterval T)
    {N : ℕ} (i j : Fin N) (t : ℕ) (k : Fin N) (Z : Config N) :
    m7BackgroundStepBoundary α χ row N i j k (m7BackgroundStepLval row n t N) Z =
      newtonAccel α N Z k -
        m7BackgroundSuccRhs α χ row flow.Φ n s N i j t k 0 Z := by
  rw [m7BackgroundSuccRhs_zero_eq (row := row) (flow := flow) hsP i j t k Z]
  unfold m7BackgroundStepBoundary
  simp only [one_div]

/-- Pointwise value of the successor background path as an `integralUpdate` of
`m7BackgroundSuccRhs` for `k ∈ predictionIndexSet i j`. -/
lemma m7BackgroundSucc_path_eq
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase}
    {n : ℕ} {N : ℕ} {i j : Fin N} {t : ℕ} {k : Fin N}
    (hk : k ∈ predictionIndexSet i j) (σ r : ℝ) (Z' : Config N) :
    backgroundPath α χ row Φ n σ N i j (t + 1) k r Z' =
      integralUpdate (fun q => m7BackgroundSuccRhs α χ row Φ n σ N i j t k q Z') (Z' k) r :=
  m7BackgroundSucc_eq α χ row Φ n σ N i j t hk r Z'

end RieszChaos.ProofsB.S11Migrate.M7
