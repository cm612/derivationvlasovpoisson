module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.OneRow.M1MomentBounds
public import RieszChaos.ProofsB.TwoLaw.ProofsBeKernel
public import RieszChaos.ProofsB.TwoLaw.S10R1R1Wrappers
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbpAux

/-! Version for two laws of
`RieszChaos.ProofsB.S10.OneRow.M1MomentBounds`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.Proofs
open RieszChaos.ProofsB.S10.R1

lemma Kforce_rpow43_lintegral_le_of_le_two_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    ∃ Kr43 : ℝ, 0 ≤ Kr43 ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ∫⁻ z' : Phase, ENNReal.ofReal ((Kforce α z z') ^ (4 / 3 : ℝ))
          ∂(vlasovMeasure lawD s) ≤ ENNReal.ofReal Kr43 := by
  have hβ : IsRieszExponent ((4 / 3 : ℝ) * α) :=
    isRieszExponent_four_thirds_of_le_two hα hα2
  obtain ⟨M, hMtop, hM⟩ := bkA_conv_rpow_uniform hβ
  obtain ⟨c, hctop, hc⟩ := bk_weight_gen hbase
  have hcM : c * M ≠ ⊤ := ENNReal.mul_ne_top hctop.ne hMtop
  refine ⟨(c * M).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro s hs z
  let g : Pos → ℝ≥0∞ := fun u => ENNReal.ofReal (‖u‖ ^ (-((4 / 3 : ℝ) * α)))
  have hg : Measurable g := measurable_ofReal_rpow_norm _
  have hEqfun : (fun z' : Phase => ENNReal.ofReal ((Kforce α z z') ^ (4 / 3 : ℝ))) =
      fun z' : Phase => g (position z - position z') := by
    funext z'
    rw [Kforce_rpow43_eq_kernel hα]
    unfold g
    by_cases h : position z' - position z = 0
    · have hx : position z - position z' = 0 := by
        rw [← neg_sub, h, neg_zero]
      rw [h, hx, rieszKernel_zero, norm_zero, Real.zero_rpow (by linarith [hβ.pos])]
    · rw [norm_rieszKernel _ h]
      congr 2
      rw [norm_sub_rev]
  rw [hEqfun]
  have h1 := hc s hs g hg (position z)
  have h2 : c * ∫⁻ y : Pos, g (position z - y) * ENNReal.ofReal (bkA y)
        ∂(volume : Measure Pos) ≤ c * M :=
    mul_le_mul_of_nonneg_left (hM (position z)) zero_le
  have hle : ∫⁻ w : Phase, g (position z - w.1) ∂(vlasovMeasure lawD s) ≤ c * M :=
    h1.trans h2
  calc ∫⁻ z' : Phase, g (position z - position z') ∂(vlasovMeasure lawD s)
      = ∫⁻ w : Phase, g (position z - w.1) ∂(vlasovMeasure lawD s) := rfl
    _ ≤ c * M := hle
    _ = ENNReal.ofReal (c * M).toReal := (ENNReal.ofReal_toReal hcM).symm

lemma Kforce_rpow43_pair_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    ∃ Kr : ℝ, 0 ≤ Kr ∧ ∀ s ∈ profileTimeInterval T, ∀ (N : ℕ) (a b : Fin N),
      a ≠ b →
      ∫⁻ Z : Config N, ENNReal.ofReal ((Kforce α (Z a) (Z b)) ^ (4 / 3 : ℝ))
          ∂(productLaw (lawN N) s N) ≤ ENNReal.ofReal Kr := by
  obtain ⟨Kr, hKr0, hKr⟩ := Kforce_rpow43_lintegral_le_of_le_two_gen hbase hα hα2
  refine ⟨Kr, hKr0, ?_⟩
  intro s hs N a b hab
  have hprob : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    isProbabilityMeasure_vlasovMeasure_of_base_gen hbase hs
  let F : Phase → Phase → ℝ≥0∞ := fun z c =>
    ENNReal.ofReal ((Kforce α c z) ^ (4 / 3 : ℝ))
  have hFmeas : Measurable (Function.uncurry F) := by
    have hβ := isRieszExponent_four_thirds_of_le_two hα hα2
    have hpos : Measurable (fun p : Phase × Phase =>
        position p.1 - position p.2) := by
      have hposproj : Measurable (fun z : Phase => position z) := measurable_fst
      exact (hposproj.comp measurable_fst).sub (hposproj.comp measurable_snd)
    have hnorm : Measurable (fun p : Phase × Phase =>
        ENNReal.ofReal ‖rieszKernel ((4 / 3 : ℝ) * α) (position p.1 - position p.2)‖) :=
      (((RieszChaos.Proofs.pr_rieszKernel_measurable _).comp hpos).norm).ennreal_ofReal
    have hEq : Function.uncurry F =
        fun p : Phase × Phase =>
          ENNReal.ofReal ‖rieszKernel ((4 / 3 : ℝ) * α) (position p.1 - position p.2)‖ := by
      funext p
      simp only [Function.uncurry, F]
      rw [Kforce_rpow43_eq_kernel hα (p.2) (p.1)]
    rw [hEq]
    exact hnorm
  have hFA : ∀ c : Phase, ∫⁻ z : Phase, F z c ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal Kr := by
    intro c
    have hL := hbase.lintegral_lawN_le N hs (fun z : Phase => F z c)
    exact hL.trans (hKr s hs c)
  have hmain := productLaw_left_le_gen (lawN := lawN) (s := s) (N := N) hab F hFmeas hFA
  exact hmain

end RieszChaos.ProofsB.S10.M1
