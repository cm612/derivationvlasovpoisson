module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S4.S4GoodMeas
public import RieszChaos.ProofsB.TwoLaw.RieszFlowPotential
public import RieszChaos.ProofsB.TwoLaw.S3GoodAux

/-! Version for two laws of
`RieszChaos.ProofsB.S4.S4GoodMeas`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB

open RieszChaos

lemma continuousOn_predictionForceIntegrand_fixed_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : GPath α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (flow : IndependentVlasovFlow α T f)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (lval : ℝ) (i j k : Fin N) (Z : Config N) :
    ContinuousOn (fun u : ℝ =>
      predictionForceIntegrand α T χ f row flow s N lval i j k u Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  have hhle : signH row N ≤ 1 := signH_le_one hrow hN
  have hsub : Set.Icc (0 : ℝ) (signH row N) ⊆
      (fun u : ℝ => s + u) ⁻¹' profileTimeInterval T := by
    intro r hr
    exact s_add_mem_profileTimeInterval hs ⟨hr.1, hr.2.trans hhle⟩
  have hsum : ContinuousOn (fun u : ℝ =>
      predictionForceSum α χ row N lval flow.Φ s i j k u Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
    have hterm : ∀ l ∈ predictionOmitIndex (N := N) i j k,
        ContinuousOn (fun u : ℝ =>
          predictionQ α χ row N lval
            (position (independentRel flow.Φ s u (Z i) (Z l)))
            (velocity (independentRel flow.Φ s u (Z i) (Z l))))
          (Set.Icc (0 : ℝ) (signH row N)) := by
      intro l _
      have hrel := (continuousOn_independentRel_u flow.characteristic hf.hT
        (profileTimeInterval_subset hs) (Z i) (Z l)).mono hsub
      have hpair : ContinuousOn (fun u : ℝ =>
          (position (independentRel flow.Φ s u (Z i) (Z l)),
           velocity (independentRel flow.Φ s u (Z i) (Z l))))
          (Set.Icc (0 : ℝ) (signH row N)) :=
        (continuous_fst.comp_continuousOn hrel).prodMk
          (continuous_snd.comp_continuousOn hrel)
      exact (continuous_predictionQ (α := α) hχ row N lval).comp_continuousOn hpair
    have hsum0 : ContinuousOn (fun u : ℝ =>
        ∑ l ∈ predictionOmitIndex (N := N) i j k,
          predictionQ α χ row N lval
            (position (independentRel flow.Φ s u (Z i) (Z l)))
            (velocity (independentRel flow.Φ s u (Z i) (Z l))))
        (Set.Icc (0 : ℝ) (signH row N)) :=
      continuousOn_finsetSum (predictionOmitIndex (N := N) i j k) hterm
    have hsm : ContinuousOn (fun u : ℝ => (1 / (N : ℝ)) •
        ∑ l ∈ predictionOmitIndex (N := N) i j k,
          predictionQ α χ row N lval
            (position (independentRel flow.Φ s u (Z i) (Z l)))
            (velocity (independentRel flow.Φ s u (Z i) (Z l))))
        (Set.Icc (0 : ℝ) (signH row N)) :=
      hsum0.const_smul (1 / (N : ℝ))
    simpa only [predictionForceSum] using hsm
  have hfield : ContinuousOn (fun u : ℝ =>
      profileRieszField α T f
        (s + u, position (independentPath flow.Φ s u (Z i))))
      (Set.Icc (0 : ℝ) (signH row N)) := by
    have hpath := (continuousOn_independentPath_u flow.characteristic hf.hT
      (profileTimeInterval_subset hs) (Z i)).mono hsub
    have hpos : ContinuousOn (fun u : ℝ =>
        (s + u, position (independentPath flow.Φ s u (Z i))))
        (Set.Icc (0 : ℝ) (signH row N)) :=
      ((continuous_const.add continuous_id).continuousOn).prodMk
        (continuous_fst.comp_continuousOn hpath)
    have hfield0 : ContinuousOn (fun u : ℝ =>
        rieszField α f (s + u)
          (position (independentPath flow.Φ s u (Z i))))
        (Set.Icc (0 : ℝ) (signH row N)) :=
      (rieszField_continuousOn_gen hα hf).comp hpos
        (fun u hu => ⟨hsub hu, Set.mem_univ _⟩)
    refine hfield0.congr ?_
    intro u hu
    classical
    have hmem : s + u ∈ profileTimeInterval T := hsub hu
    simp only [profileRieszField]
    exact ite_eq_left hmem
  have hsubf := hsum.sub hfield
  refine hsubf.congr ?_
  intro u hu
  have hmem : s + u ∈ profileTimeInterval T := hsub hu
  simp [predictionForceIntegrand, hmem]

lemma continuousOn_predictionForceProcess_fixed_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : GPath α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (flow : IndependentVlasovFlow α T f)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (lval : ℝ) (i j k : Fin N) (Z : Config N) :
    ContinuousOn (fun u : ℝ =>
      predictionForceProcess α T χ f row flow s N lval i j k u Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  have hcont := continuousOn_predictionForceIntegrand_fixed_gen hα hf hχ row hrow
    flow hN hs lval i j k Z
  have hInt : IntegrableOn (fun r : ℝ =>
      predictionForceIntegrand α T χ f row flow s N lval i j k r Z)
      (Set.Icc (0 : ℝ) (signH row N)) volume :=
    hcont.integrableOn_Icc
  have huIcc : Set.uIcc (0 : ℝ) (signH row N) =
      Set.Icc (0 : ℝ) (signH row N) :=
    Set.uIcc_of_le (signH_pos row hN).le
  have hIntU : IntegrableOn (fun r : ℝ =>
      predictionForceIntegrand α T χ f row flow s N lval i j k r Z)
      (Set.uIcc (0 : ℝ) (signH row N)) volume := by
    rwa [huIcc]
  have hprim := intervalIntegral.continuousOn_primitive_interval hIntU
  rw [huIcc] at hprim
  simpa [predictionForceProcess] using hprim

lemma measurableSet_predictionRowGoodAt_gen
    (C : ℝ) {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hf : GPath α T f) (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (j : Fin 2) (i j₁ j₂ : Fin N) :
    MeasurableSet {Z : Config N |
      PredictionRowGoodAt C α T f χ row flow s N j i j₁ j₂ Z} := by
  let lval : ℝ := predictionRadii row N j
  let target : ℝ := C * predictionTarget row N j
  let F : ℝ → Config N → ℝ := fun u Z =>
    predictionHSum row N lval flow.Φ s i j₁ j₂ Z +
      (signH row N / lval) *
        ‖predictionForceProcess α T χ f row flow s N lval i j₁ j₂ u Z‖
  have hpos : 0 < signH row N := signH_pos row hN
  have hcont : ∀ Z : Config N, ContinuousOn (fun u : ℝ => F u Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
    intro Z
    have hproc := continuousOn_predictionForceProcess_fixed_gen
      (α := α) (T := T) (f := f) hα hf hχ row hrow flow hN hs lval i j₁ j₂ Z
    have hnorm : ContinuousOn (fun u : ℝ =>
        ‖predictionForceProcess α T χ f row flow s N lval i j₁ j₂ u Z‖)
        (Set.Icc (0 : ℝ) (signH row N)) :=
      hproc.norm
    have hmul : ContinuousOn (fun u : ℝ =>
        (signH row N / lval) *
          ‖predictionForceProcess α T χ f row flow s N lval i j₁ j₂ u Z‖)
        (Set.Icc (0 : ℝ) (signH row N)) :=
      continuousOn_const.mul hnorm
    exact continuousOn_const.add hmul
  have hmeas : ∀ q : ℚ, MeasurableSet {Z : Config N | F (q : ℝ) Z ≤ target} := by
    intro q
    have hH : Measurable (fun Z : Config N =>
        predictionHSum row N lval flow.Φ s i j₁ j₂ Z) :=
      measurable_predictionHSum row N lval flow s i j₁ j₂
    have hPjoint : Measurable (fun p : ℝ × Config N =>
        predictionForceProcess α T χ f row flow s N lval i j₁ j₂ p.1 p.2) :=
      measurable_predictionForceProcess_gen hα hf hχ row flow s N lval i j₁ j₂
    let G : ℝ × Config N → Pos := fun p =>
      predictionForceProcess α T χ f row flow s N lval i j₁ j₂ p.1 p.2
    have hG : Measurable G := hPjoint
    have hPq : Measurable (fun Z : Config N =>
        predictionForceProcess α T χ f row flow s N lval i j₁ j₂ (q : ℝ) Z) := by
      have hconst : Measurable (fun _ : Config N => (q : ℝ)) := measurable_const
      have hmap : Measurable (fun Z : Config N => ((q : ℝ), Z)) :=
        hconst.prodMk measurable_id
      have hGq : Measurable (G ∘ fun Z : Config N => ((q : ℝ), Z)) :=
        hG.comp hmap
      simpa only [Function.comp_def, G] using hGq
    have hFq : Measurable (fun Z : Config N => F (q : ℝ) Z) := by
      change Measurable (fun Z : Config N =>
        predictionHSum row N lval flow.Φ s i j₁ j₂ Z +
          (signH row N / lval) *
            ‖predictionForceProcess α T χ f row flow s N lval i j₁ j₂ (q : ℝ) Z‖)
      have hscale : Measurable (fun _ : Config N => signH row N / lval) :=
        measurable_const
      exact hH.add (hscale.mul hPq.norm)
    have htarget : Measurable (fun _ : Config N => target) := measurable_const
    exact measurableSet_le hFq htarget
  have hset := measurableSet_forall_Icc_of_continuousOn
    (a := (0 : ℝ)) (b := signH row N) (c := target) (F := F)
    hpos hcont hmeas
  have hEq : {Z : Config N |
        PredictionRowGoodAt C α T f χ row flow s N j i j₁ j₂ Z} =
      {Z : Config N | ∀ u ∈ Set.Icc (0 : ℝ) (signH row N), F u Z ≤ target} := by
    ext Z
    simp [PredictionRowGoodAt, F, lval, target]
  rw [hEq]
  exact hset

end RieszChaos.ProofsB
