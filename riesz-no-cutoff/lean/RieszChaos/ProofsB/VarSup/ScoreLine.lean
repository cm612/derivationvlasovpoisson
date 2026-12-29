module

public import RieszChaos.ProofsB.VarSup.ScoreSlope
public import RieszChaos.ProofsB.VarSup.FieldRow

/-! # A coordinate line through a family of nonlinear profiles -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

/-- The coordinate parameter is centred at zero. Its open interval may
depend on the base point. No spatial derivative of a parameter score is
required to identify the linearised solution. -/
structure VarSupScoreLine (α κ H S Q r : ℝ)
    (g u : ℝ → ℝ → Phase → ℝ) : Prop where
  hr : 0 < r
  hH : 0 ≤ H
  hS : 0 ≤ S
  hQ : 0 ≤ Q
  classical : ∀ a ∈ Ioo (-r) r, IsClassicalVlasovOnInterval α κ (g a)
  pos : ∀ a ∈ Ioo (-r) r, ∀ s ∈ profileTimeInterval κ, ∀ z, 0 < g a s z
  mass : ∀ a ∈ Ioo (-r) r, ∀ s ∈ profileTimeInterval κ, (∫ z, g a s z) = 1
  decay : ∀ a ∈ Ioo (-r) r, ∀ s ∈ profileTimeInterval κ, ∀ z,
    japaneseBracket z ^ 8 * ‖g a s z‖ ≤ H
  score : ∀ a ∈ Ioo (-r) r, ∀ s ∈ profileTimeInterval κ, ∀ z, ‖velocityScore (g a) s z‖ ≤ S
  scorec : ∀ a ∈ Ioo (-r) r, ContinuousOn
    (fun p : ℝ × Phase => velocityScore (g a) p.1 p.2) (profileTimeInterval κ ×ˢ Set.univ)
  fieldc : ∀ a ∈ Ioo (-r) r, ContinuousOn
    (fun p : ℝ × Pos => rieszField α (g a) p.1 p.2) (profileTimeInterval κ ×ˢ Set.univ)
  vel : ∀ s ∈ profileTimeInterval κ, ∀ z, ContinuousAt (fun a => velocityScore (g a) s z) 0
  deriv : ∀ a ∈ Ioo (-r) r, ∀ s ∈ profileTimeInterval κ, ∀ z,
    HasDerivAt (fun b => Real.log (g b s z)) (u a s z) a
  bound : ∀ a ∈ Ioo (-r) r, ∀ s ∈ profileTimeInterval κ, ∀ z, |u a s z| ≤ Q
  cont : ∀ a ∈ Ioo (-r) r,
    ContinuousOn (Function.uncurry (u a)) (profileTimeInterval κ ×ˢ Set.univ)

variable {α κ H S Q r : ℝ} {g u : ℝ → ℝ → Phase → ℝ}

theorem VarSupScoreLine.zero (h : VarSupScoreLine α κ H S Q r g u) :
    (0:ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr h.hr,h.hr⟩

theorem VarSupScoreLine.meas (h : VarSupScoreLine α κ H S Q r g u)
    {a s : ℝ} (ha : a ∈ Ioo (-r) r) (hs : s ∈ profileTimeInterval κ) :
    Measurable (g a s) ∧ Measurable (u a s) := by
  have hm : ∀ z : Phase, (s,z) ∈ profileTimeInterval κ ×ˢ (univ : Set Phase) :=
    fun _ => ⟨hs,mem_univ _⟩
  exact ⟨((h.classical a ha).contDiffOn.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id') hm).measurable,
    ((h.cont a ha).comp_continuous (continuous_const.prodMk continuous_id') hm).measurable⟩

theorem VarSupScoreLine.density_deriv (h : VarSupScoreLine α κ H S Q r g u)
    {a s : ℝ} (ha : a ∈ Ioo (-r) r) (hs : s ∈ profileTimeInterval κ) (z : Phase) :
    HasDerivAt (fun b => g b s z) (g a s z * u a s z) a := by
  have he := (h.deriv a ha s hs z).exp
  rw [Real.exp_log (h.pos a ha s hs z)] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
  exact (Real.exp_log (h.pos b hb s hs z)).symm

end RieszChaos.ProofsB
