module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S3.GoodAux
public import RieszChaos.ProofsB.TwoLaw.RieszFlowPotential

/-! Version for two laws of
`RieszChaos.ProofsB.S3.GoodAux`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

lemma measurable_profileRieszField_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : GPath α T f) :
    Measurable (profileRieszField α T f) := by
  classical
  have hset : MeasurableSet (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := by
    rw [profileTimeInterval]
    exact measurableSet_Icc.prod MeasurableSet.univ
  have hpiece := ContinuousOn.measurable_piecewise
    (f := fun p : ℝ × Pos => rieszField α f p.1 p.2)
    (g := fun _ : ℝ × Pos => (0 : Pos))
    (RieszChaos.ProofsB.rieszField_continuousOn_gen hα hf)
    continuousOn_const hset
  have heq : profileRieszField α T f =
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)).piecewise
        (fun p : ℝ × Pos => rieszField α f p.1 p.2) (fun _ => 0) := by
    funext p
    by_cases hp : p.1 ∈ profileTimeInterval T
    · simp [profileRieszField, hp, Set.piecewise]
    · have hp' : p ∉ profileTimeInterval T ×ˢ (Set.univ : Set Pos) := by
        intro h; exact hp h.1
      simp [profileRieszField, hp, hp', Set.piecewise]
  rw [heq]
  exact hpiece

lemma measurable_predictionForceIntegrand_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : GPath α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (N : ℕ) (lval : ℝ) (i j k : Fin N) :
    Measurable (fun p : ℝ × Config N =>
      predictionForceIntegrand α T χ f row flow s N lval i j k p.1 p.2) := by
  classical
  have hsum := measurable_predictionForceSum α hχ row N lval flow s i j k
  have hpath := measurable_independentPath_joint (flow := flow) (s := s) (i := i)
  have hpos : Measurable (fun p : ℝ × Config N =>
      (s + p.1, position (independentPath flow.Φ s p.1 (p.2 i)))) :=
    (measurable_const.add measurable_fst).prodMk
      (continuous_fst.measurable.comp hpath)
  have hfield : Measurable (fun p : ℝ × Config N =>
      profileRieszField α T f
        (s + p.1, position (independentPath flow.Φ s p.1 (p.2 i)))) :=
    (measurable_profileRieszField_gen hα hf).comp hpos
  have hbranch : Measurable (fun p : ℝ × Config N =>
      predictionForceSum α χ row N lval flow.Φ s i j k p.1 p.2 -
        profileRieszField α T f
          (s + p.1, position (independentPath flow.Φ s p.1 (p.2 i)))) :=
    hsum.sub hfield
  have hset : MeasurableSet {p : ℝ × Config N | s + p.1 ∈ profileTimeInterval T} := by
    have h1 : Measurable (fun p : ℝ × Config N => s + p.1) :=
      measurable_const.add measurable_fst
    exact (show MeasurableSet (profileTimeInterval T) by
      rw [profileTimeInterval]; exact measurableSet_Icc).preimage h1
  have hite : Measurable (fun p : ℝ × Config N =>
      if s + p.1 ∈ profileTimeInterval T then
        predictionForceSum α χ row N lval flow.Φ s i j k p.1 p.2 -
          profileRieszField α T f
            (s + p.1, position (independentPath flow.Φ s p.1 (p.2 i)))
      else 0) :=
    Measurable.ite hset hbranch measurable_const
  simpa [predictionForceIntegrand] using hite

lemma measurable_predictionForceProcess_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : GPath α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (N : ℕ) (lval : ℝ) (i j k : Fin N) :
    Measurable (fun p : ℝ × Config N =>
      predictionForceProcess α T χ f row flow s N lval i j k p.1 p.2) := by
  have hjoint := measurable_predictionForceIntegrand_gen hα hf hχ row flow s N lval i j k
  exact measurable_intervalIntegral_zero
    (f := fun (r : ℝ) (Z : Config N) =>
      predictionForceIntegrand α T χ f row flow s N lval i j k r Z) hjoint

end RieszChaos
