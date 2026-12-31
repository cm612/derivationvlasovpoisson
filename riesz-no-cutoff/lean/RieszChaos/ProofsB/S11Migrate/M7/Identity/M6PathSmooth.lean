module

public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M6FlowSmooth
public import RieszChaos.ProofsB.Cut.MovingPaths

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal ContDiff InnerProductSpace
open RieszChaos

namespace RieszChaos.ProofsB.S11Migrate.M7

/-- Generic `C¹` regularity of the independent characteristic path as a function
of `(r, s, Z)`, from joint `C¹` regularity of the flow. -/
theorem m6_moving_base {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => Φ p.1 p.2.1 p.2.2))
    {N : ℕ} (k : Fin N) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      independentPath Φ p.2.1 p.1 (p.2.2 k)) := by
  have hz : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => p.2.2 k) :=
    (contDiff_apply ℝ (fun _ : Fin N => Phase) k).comp contDiff_snd.snd
  exact hΦ.comp ((contDiff_snd.fst.add contDiff_fst).prodMk
    (contDiff_snd.fst.prodMk hz))

/-- Generic `C¹` regularity of the `predictionQ` force applied to path
differences. -/
theorem m6_moving_force {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {N : ℕ} (hχ : SmoothCutoff χ) (hN : 1 ≤ N) {l : ℝ} (hl : 0 < l)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → Phase}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun p =>
      predictionQ α χ row N l
        (position (f p - g p)) (velocity (f p - g p))) := by
  have h := contDiff_predictionQ' (α := α) hχ row hN hl
  exact (h.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp (hf.sub hg)

/-- Joint `C¹` regularity of every background iterate in `(r, s, Z)`, under
joint `C¹` regularity of the flow. -/
theorem m6_moving_background {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => Φ p.1 p.2.1 p.2.2))
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) (t : ℕ) (k : Fin N) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      backgroundPath α χ row Φ n p.2.1 N i j t k p.1 p.2.2) := by
  induction t generalizing k with
  | zero => exact m6_moving_base hΦ k
  | succ t ih =>
    by_cases hk : k = i ∨ k = j
    · simp only [backgroundPath, dite_eq_left hk]
      exact m6_moving_base hΦ k
    simp only [backgroundPath, dite_eq_right hk]
    let l := if t + 1 = n then signBPrime row N else signB row N
    have hl : 0 < l := by
      unfold l
      split
      · exact signBPrime_pos' row hN
      · exact signB_pos' row hN
    refine cut_moving_update (fun r (x : ℝ × Config N) => ((N : ℝ)⁻¹) •
      ∑ a ∈ (predictionIndexSet i j).erase k, predictionQ α χ row N l
        (position (backgroundPath α χ row Φ n x.1 N i j t k r x.2 -
          backgroundPath α χ row Φ n x.1 N i j t a r x.2))
        (velocity (backgroundPath α χ row Φ n x.1 N i j t k r x.2 -
          backgroundPath α χ row Φ n x.1 N i j t a r x.2)))
      (fun x => x.2 k) ?_ ((contDiff_apply ℝ (fun _ : Fin N => Phase) k).comp contDiff_snd)
    simp only [Function.uncurry_def]
    refine (contDiff_const (c := (N : ℝ)⁻¹)).smul (ContDiff.sum fun a _ =>
      m6_moving_force hχ hN hl (ih k) (ih a))

/-- Joint `C¹` regularity of every tested iterate in `(r, s, Z)`, under joint
`C¹` regularity of the flow. -/
theorem m6_moving_tested {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => Φ p.1 p.2.1 p.2.2))
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (i j k : Fin N) (t : ℕ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      testedPath α χ row Φ n p.2.1 N i j k t p.1 p.2.2) := by
  induction t with
  | zero => exact m6_moving_base hΦ k
  | succ t ih =>
    simp only [testedPath]
    refine cut_moving_update (fun r (x : ℝ × Config N) => ((N : ℝ)⁻¹) •
      ∑ a ∈ predictionIndexSet i j, predictionQ α χ row N (signB row N)
        (position (testedPath α χ row Φ n x.1 N i j k t r x.2 -
          backgroundPath α χ row Φ n x.1 N i j n a r x.2))
        (velocity (testedPath α χ row Φ n x.1 N i j k t r x.2 -
          backgroundPath α χ row Φ n x.1 N i j n a r x.2)))
      (fun x => x.2 k) ?_ ((contDiff_apply ℝ (fun _ : Fin N => Phase) k).comp contDiff_snd)
    simp only [Function.uncurry_def]
    refine (contDiff_const (c := (N : ℝ)⁻¹)).smul (ContDiff.sum fun a _ =>
      m6_moving_force hχ hN (signB_pos' row hN) ih
        (m6_moving_background hΦ hχ hrow n hN i j n a))

/-- Joint `C¹` regularity of every background iterate from `SgcPath` and the
clamped-flow hypothesis. -/
theorem m6_moving_background_sgc
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) (t : ℕ) (k : Fin N) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      backgroundPath α χ row flow.Φ n p.2.1 N i j t k p.1 p.2.2) :=
  m6_moving_background
    (m6_flow_contDiff hα (M6Smooth.of_sgcPath hf) flow hclamped)
    hχ hrow n hN i j t k

/-- Joint `C¹` regularity of every tested iterate from `SgcPath` and the
clamped-flow hypothesis. -/
theorem m6_moving_tested_sgc
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (i j k : Fin N) (t : ℕ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      testedPath α χ row flow.Φ n p.2.1 N i j k t p.1 p.2.2) :=
  m6_moving_tested
    (m6_flow_contDiff hα (M6Smooth.of_sgcPath hf) flow hclamped)
    hχ hrow n hN i j k t

end RieszChaos.ProofsB.S11Migrate.M7
