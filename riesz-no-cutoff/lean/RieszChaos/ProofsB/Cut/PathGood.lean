module

public import RieszChaos.ProofsB.S3.GoodRowDefs
public import RieszChaos.ProofsB.S4.S4GoodMeas
public import RieszChaos.ProofsB.Cut.PathField
@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set Topology
open scoped Topology InnerProductSpace BigOperators
lemma cut_path_meas_field {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (flow : IndependentVlasovFlow α T f) :
    Measurable (profileRieszField α T f) := by
  classical
  have hset : MeasurableSet (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := by
    rw [profileTimeInterval]
    exact measurableSet_Icc.prod MeasurableSet.univ
  have hpiece := ContinuousOn.measurable_piecewise
    (f := fun p : ℝ × Pos => rieszField α f p.1 p.2)
    (g := fun _ : ℝ × Pos => (0 : Pos))
    (cut_path_field_continuous hf flow)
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

lemma cut_path_meas_integrand {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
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
    (cut_path_meas_field hα hf flow).comp hpos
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

lemma cut_path_meas_process {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (N : ℕ) (lval : ℝ) (i j k : Fin N) :
    Measurable (fun p : ℝ × Config N =>
      predictionForceProcess α T χ f row flow s N lval i j k p.1 p.2) := by
  have hjoint := cut_path_meas_integrand hα hf hχ row flow s N lval i j k
  exact measurable_intervalIntegral_zero
    (f := fun (r : ℝ) (Z : Config N) =>
      predictionForceIntegrand α T χ f row flow s N lval i j k r Z) hjoint

/-- For fixed configuration, the force integrand is continuous in the offset
on `[0, signH row N]`, provided `s ∈ [0,T]`. -/
lemma cut_path_cont_integrand
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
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
      (cut_path_field_continuous hf flow).comp hpos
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

/-- For fixed configuration and `s ∈ [0,T]`, the integrated force process is
continuous in the offset `u` on `[0, signH row N]`. -/
lemma cut_path_cont_process
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (flow : IndependentVlasovFlow α T f)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (lval : ℝ) (i j k : Fin N) (Z : Config N) :
    ContinuousOn (fun u : ℝ =>
      predictionForceProcess α T χ f row flow s N lval i j k u Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  have hcont := cut_path_cont_integrand hα hf hχ row hrow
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

/-! ## Measurability of the one-row good event -/

/-- `PredictionRowGoodAt` is a measurable event for every fixed row, radius,
centre and omitted pair.  The universal bound over `u ∈ [0, signH]` is reduced
to rational `u` using `cut_path_cont_process`. -/
lemma cut_path_row_meas
    (C : ℝ) {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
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
    have hproc := cut_path_cont_process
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
      cut_path_meas_process hα hf hχ row flow s N lval i j₁ j₂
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

theorem cut_path_good_meas {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (flow : IndependentVlasovFlow α T f)
    {s : ℝ} (hs : s ∈ Icc 0 T) (N : ℕ) :
    MeasurableSet {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [PredictionGoodRow]
  · have heq : {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} =
        ⋂ (j : Fin 2), ⋂ (i : Fin N), ⋂ (j₁ : Fin N), ⋂ (j₂ : Fin N),
          {Z : Config N | PredictionRowGoodAt 1 α T f χ row flow s N j i j₁ j₂ Z} := by
      ext Z
      simp [PredictionGoodRow]
    rw [heq]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun j₁ => MeasurableSet.iInter fun j₂ =>
        cut_path_row_meas 1 hα hf hχ row hrow flow hs hN j i j₁ j₂

end RieszChaos.ProofsB
