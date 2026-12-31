module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.S3.GoodRowDefs
public import RieszChaos.ProofsB.S4.S4GoodMeas
public import RieszChaos.ProofsB.FlatRieszFlowPotential

/-!
# One-row good-event measurability for an arbitrary `CutTrial`

The measurability proof of `S4GoodMeas` uses only the continuity of the
Riesz field of the generating profile.  In the mixture regime the profile
`satisfies `FlatProfile` but need not be positive, so `C2Profile` is not
available.  We replay the same rational-density reduction with the field
continuity of `RieszFlowPotential` (base) or `FlatRieszFlowPotential`
(mixture).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.CutBIII.PB

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10

/-- Riesz-field continuity on the profile strip for an arbitrary trial. -/
lemma m1_rieszField_continuousOn (D : CutTrial) :
    ContinuousOn (fun p : ℝ × Pos => rieszField D.α D.g p.1 p.2)
      (profileTimeInterval D.T ×ˢ (Set.univ : Set Pos)) := by
  rcases D.regime with ⟨_, hb, _⟩ | ⟨hm, _⟩
  · exact RieszChaos.ProofsB.rieszField_continuousOn D.hα hb.toC2
  · let hF : FlatProfile D.α D.T D.g :=
      { hT := D.hT
        nonnegative := hm.nonnegative
        classical := hm.classical
        schwartz := hm.schwartz
        initial_mass_one := hm.mass
        flat := hm.flat }
    exact RieszChaos.FlatM4.rieszField_continuousOn D.hα hF

/-- Measurability of the profile Riesz field (extended by zero off the strip). -/
lemma m1_measurable_profileRieszField (D : CutTrial) :
    Measurable (profileRieszField D.α D.T D.g) := by
  classical
  have hset : MeasurableSet (profileTimeInterval D.T ×ˢ (Set.univ : Set Pos)) := by
    rw [profileTimeInterval]
    exact measurableSet_Icc.prod MeasurableSet.univ
  have hpiece := ContinuousOn.measurable_piecewise
    (f := fun p : ℝ × Pos => rieszField D.α D.g p.1 p.2)
    (g := fun _ : ℝ × Pos => (0 : Pos))
    (m1_rieszField_continuousOn D)
    continuousOn_const hset
  have heq : profileRieszField D.α D.T D.g =
      (profileTimeInterval D.T ×ˢ (Set.univ : Set Pos)).piecewise
        (fun p : ℝ × Pos => rieszField D.α D.g p.1 p.2) (fun _ => 0) := by
    funext p
    by_cases hp : p.1 ∈ profileTimeInterval D.T
    · simp [profileRieszField, hp, Set.piecewise]
    · have hp' : p ∉ profileTimeInterval D.T ×ˢ (Set.univ : Set Pos) := by
        intro h; exact hp h.1
      simp [profileRieszField, hp, hp', Set.piecewise]
  rw [heq]
  exact hpiece

/-- Continuity in the offset of the force integrand for a fixed configuration. -/
lemma m1_continuousOn_predictionForceIntegrand_fixed
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hT : 0 < T)
    (hfield : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)))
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
      have hrel := (continuousOn_independentRel_u flow.characteristic hT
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
  have hfieldc : ContinuousOn (fun u : ℝ =>
      profileRieszField α T f
        (s + u, position (independentPath flow.Φ s u (Z i))))
      (Set.Icc (0 : ℝ) (signH row N)) := by
    have hpath := (continuousOn_independentPath_u flow.characteristic hT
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
      hfield.comp hpos
        (fun u hu => ⟨hsub hu, Set.mem_univ _⟩)
    refine hfield0.congr ?_
    intro u hu
    classical
    have hmem : s + u ∈ profileTimeInterval T := hsub hu
    simp only [profileRieszField]
    exact ite_eq_left hmem
  have hsubf := hsum.sub hfieldc
  refine hsubf.congr ?_
  intro u hu
  have hmem : s + u ∈ profileTimeInterval T := hsub hu
  simp [predictionForceIntegrand, hmem]

/-- Continuity in the offset of the integrated force process. -/
lemma m1_continuousOn_predictionForceProcess_fixed
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hT : 0 < T)
    (hfield : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (flow : IndependentVlasovFlow α T f)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (lval : ℝ) (i j k : Fin N) (Z : Config N) :
    ContinuousOn (fun u : ℝ =>
      predictionForceProcess α T χ f row flow s N lval i j k u Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  have hcont := m1_continuousOn_predictionForceIntegrand_fixed hα hT hfield hχ
    row hrow flow hN hs lval i j k Z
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


lemma m1_measurable_predictionForceIntegrand
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hT : 0 < T)
    (hfield : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)))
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
  have hfieldm : Measurable (profileRieszField α T f) := by
    have hset : MeasurableSet (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := by
      rw [profileTimeInterval]
      exact measurableSet_Icc.prod MeasurableSet.univ
    have hpiece := ContinuousOn.measurable_piecewise
      (f := fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (g := fun _ : ℝ × Pos => (0 : Pos))
      hfield continuousOn_const hset
    have heq : profileRieszField α T f =
        (profileTimeInterval T ×ˢ (Set.univ : Set Pos)).piecewise
          (fun p : ℝ × Pos => rieszField α f p.1 p.2) (fun _ => 0) := by
      funext p
      by_cases hp : p.1 ∈ profileTimeInterval T
      · simp [profileRieszField, hp, Set.piecewise]
      · have hp' : p ∉ profileTimeInterval T ×ˢ (Set.univ : Set Pos) := by
          intro h; exact hp h.1
        simp [profileRieszField, hp, hp', Set.piecewise]
    rwa [heq]
  have hfield' : Measurable (fun p : ℝ × Config N =>
      profileRieszField α T f
        (s + p.1, position (independentPath flow.Φ s p.1 (p.2 i)))) :=
    hfieldm.comp hpos
  have hbranch : Measurable (fun p : ℝ × Config N =>
      predictionForceSum α χ row N lval flow.Φ s i j k p.1 p.2 -
        profileRieszField α T f
          (s + p.1, position (independentPath flow.Φ s p.1 (p.2 i)))) :=
    hsum.sub hfield'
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

lemma m1_measurable_predictionForceProcess
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hT : 0 < T)
    (hfield : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (N : ℕ) (lval : ℝ) (i j k : Fin N) :
    Measurable (fun p : ℝ × Config N =>
      predictionForceProcess α T χ f row flow s N lval i j k p.1 p.2) := by
  have hjoint := m1_measurable_predictionForceIntegrand hα hT hfield hχ row flow
    s N lval i j k
  exact measurable_intervalIntegral_zero
    (f := fun (r : ℝ) (Z : Config N) =>
      predictionForceIntegrand α T χ f row flow s N lval i j k r Z) hjoint

lemma m1_measurableSet_predictionRowGoodAt
    (C : ℝ) {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hT : 0 < T)
    (hfield : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)))
    (hχ : SmoothCutoff χ)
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
    have hproc := m1_continuousOn_predictionForceProcess_fixed (α := α) (T := T)
      (f := f) hα hT hfield hχ row hrow flow hN hs lval i j₁ j₂ Z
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
      m1_measurable_predictionForceProcess hα hT hfield hχ row flow s N lval i j₁ j₂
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

/-- One-row good-event measurability for an arbitrary trial, for every
`s ∈ [0,T]` and every `N`. -/
theorem m1_good_meas_of_trial (D : CutTrial) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      MeasurableSet {Z : Config N |
        PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z} := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  intro s hs
  have heq : {Z : Config N |
        PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z} =
      ⋂ (j : Fin 2), ⋂ (i : Fin N), ⋂ (j₁ : Fin N), ⋂ (j₂ : Fin N),
        {Z : Config N | PredictionRowGoodAt 1 D.α D.T D.g D.χ D.row D.flow
          s N j i j₁ j₂ Z} := by
    ext Z
    simp [PredictionGoodRow]
  rw [heq]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j₁ => MeasurableSet.iInter fun j₂ =>
      m1_measurableSet_predictionRowGoodAt 1 D.hα D.hT
        (m1_rieszField_continuousOn D) D.hχ D.row D.hrow D.flow hs hN j i j₁ j₂

end RieszChaos.ProofsB.CutBIII.PB
