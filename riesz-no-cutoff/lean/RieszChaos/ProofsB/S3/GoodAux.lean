module

public import RieszChaos.ProofsB.S3.GoodDefs
public import RieszChaos.ProofsB.Sign.SignBasic
public import RieszChaos.ProofsB.Sign.SignSwitchGeom
public import RieszChaos.ProofsB.RieszFlowPotential
public import RieszChaos.Proofs.BeApplyCent

/-!
# Auxiliary facts for the good event

Scale arithmetic for the two rows of `eq:scales`, continuity in the offset
variable, measurability of the row quantities, and the deterministic
consequences of `eq:caps`/the pointwise force bound.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators

namespace RieszChaos

/-! ## Scale arithmetic -/

lemma signBPrime_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) : 0 < signBPrime row N :=
  lengthScale_pos row.bPrime hN

lemma predictionRadii_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (j : Fin 2) :
    0 < predictionRadii row N j := by
  fin_cases j
  · simpa [predictionRadii] using signB_pos row hN
  · simpa [predictionRadii] using signBPrime_pos row hN

lemma signB_le_signH (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    signB row N ≤ signH row N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases hrow with rfl | rfl <;>
  · unfold signB signH lengthScale
    apply Real.rpow_le_rpow_of_exponent_le hN1
    norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma signBPrime_le_signH (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    signBPrime row N ≤ signH row N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases hrow with rfl | rfl <;>
  · unfold signBPrime signH lengthScale
    apply Real.rpow_le_rpow_of_exponent_le hN1
    norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma predictionRadii_le_signH (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ}
    (hN : 1 ≤ N) (j : Fin 2) : predictionRadii row N j ≤ signH row N := by
  fin_cases j
  · simpa [predictionRadii] using signB_le_signH row hrow hN
  · simpa [predictionRadii] using signBPrime_le_signH row hrow hN

lemma s_add_mem_profileTimeInterval {T s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    s + u ∈ profileTimeInterval T := by
  rcases hs with ⟨hs0, hsT⟩
  rcases hu with ⟨hu0, hu1⟩
  unfold profileTimeInterval
  exact ⟨by linarith, by linarith⟩

lemma profileTimeInterval_subset {T : ℝ} : Set.Icc (0 : ℝ) T ⊆ profileTimeInterval T := by
  intro x hx
  exact ⟨hx.1, by linarith [hx.2]⟩

/-! ## Continuity and measurability of the basic quantities -/

lemma continuous_predictionM (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) :
    Continuous (fun p : Pos × Pos => predictionM row N lval p.1 p.2) := by
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hB : Continuous (fun p : Pos × Pos => predictionRadius row N lval p.2) :=
    (contDiff_predictionRadius row N lval hθ).continuous.comp continuous_snd
  have hpos : Continuous (fun p : Pos × Pos => predictionRadius row N lval p.2 + ‖p.1‖) :=
    hB.add (continuous_norm.comp continuous_fst)
  have hne : ∀ p : Pos × Pos, predictionRadius row N lval p.2 + ‖p.1‖ ≠ 0 := by
    intro p
    have := predictionRadius_pos row hN hl p.2
    positivity
  exact continuous_const.add (hpos.rpow_const (fun p => Or.inl (hne p)))

lemma measurable_predictionM (row : ScalesRow) (N : ℕ) (lval : ℝ) :
    Measurable (fun p : Pos × Pos => predictionM row N lval p.1 p.2) := by
  unfold predictionM predictionRadius predictionRho predictionTheta
  fun_prop

lemma measurable_profileRieszField {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : C2Profile α T f) :
    Measurable (profileRieszField α T f) := by
  classical
  have hset : MeasurableSet (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := by
    rw [profileTimeInterval]
    exact measurableSet_Icc.prod MeasurableSet.univ
  have hpiece := ContinuousOn.measurable_piecewise
    (f := fun p : ℝ × Pos => rieszField α f p.1 p.2)
    (g := fun _ : ℝ × Pos => (0 : Pos))
    (RieszChaos.ProofsB.rieszField_continuousOn hα hf)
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

lemma measurable_independentPath_joint {α T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (i : Fin N) :
    Measurable (fun p : ℝ × Config N => independentPath flow.Φ s p.1 (p.2 i)) := by
  have hts : Measurable (fun p : ℝ × Config N => (s + p.1, s)) :=
    (measurable_const.add measurable_fst).prodMk measurable_const
  have hz : Measurable (fun p : ℝ × Config N => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact flow.measurable.comp (hts.prodMk hz)

lemma measurable_independentRel_joint {α T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (i k : Fin N) :
    Measurable (fun p : ℝ × Config N =>
      independentRel flow.Φ s p.1 (p.2 i) (p.2 k)) := by
  have h1 := measurable_independentPath_joint (flow := flow) (s := s) (i := i)
  have h2 := measurable_independentPath_joint (flow := flow) (s := s) (i := k)
  exact h1.sub h2

lemma measurable_predictionMAt_joint (row : ScalesRow) (N : ℕ) (lval : ℝ)
    {α T : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (i k : Fin N) :
    Measurable (fun p : ℝ × Config N =>
      predictionMAt row N lval flow.Φ s p.1 (p.2 i) (p.2 k)) := by
  have hrel := measurable_independentRel_joint (flow := flow) (s := s) (i := i) (k := k)
  have hpair : Measurable (fun p : ℝ × Config N =>
      (position (independentRel flow.Φ s p.1 (p.2 i) (p.2 k)),
       velocity (independentRel flow.Φ s p.1 (p.2 i) (p.2 k)))) :=
    (measurable_fst.comp hrel).prodMk (measurable_snd.comp hrel)
  have hcomp := (measurable_predictionM row N lval).comp hpair
  simpa [predictionMAt, position, velocity, Function.comp_def] using hcomp

lemma measurable_predictionQ_relative {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ)
    {T : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (i k : Fin N) :
    Measurable (fun p : ℝ × Config N =>
      predictionQ α χ row N lval
        (position (independentRel flow.Φ s p.1 (p.2 i) (p.2 k)))
        (velocity (independentRel flow.Φ s p.1 (p.2 i) (p.2 k)))) := by
  have hrel := measurable_independentRel_joint (flow := flow) (s := s) (i := i) (k := k)
  have hpair : Measurable (fun p : ℝ × Config N =>
      (position (independentRel flow.Φ s p.1 (p.2 i) (p.2 k)),
       velocity (independentRel flow.Φ s p.1 (p.2 i) (p.2 k)))) :=
    (measurable_fst.comp hrel).prodMk (measurable_snd.comp hrel)
  exact (measurable_predictionQ hχ row N lval).comp hpair

lemma measurable_predictionH (row : ScalesRow) (N : ℕ) (lval : ℝ)
    {α T : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (i k : Fin N) :
    Measurable (fun Z : Config N => predictionH row N lval flow.Φ s i k Z) := by
  have hjoint := measurable_predictionMAt_joint (row := row) (N := N) (lval := lval)
    (flow := flow) (s := s) (i := i) (k := k)
  have hint := measurable_intervalIntegral_zero
    (f := fun (r : ℝ) (Z : Config N) =>
      predictionMAt row N lval flow.Φ s r (Z i) (Z k)) hjoint
  have hmap : Measurable (fun Z : Config N => (signH row N, Z)) :=
    measurable_const.prodMk measurable_id
  have hcomp := hint.comp hmap
  have hmul := hcomp.const_mul (signH row N / (N : ℝ))
  simpa [predictionH] using hmul

lemma measurable_predictionHSum (row : ScalesRow) (N : ℕ) (lval : ℝ)
    {α T : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (i j k : Fin N) :
    Measurable (fun Z : Config N => predictionHSum row N lval flow.Φ s i j k Z) := by
  let g : Fin N → Config N → ℝ := fun l Z => predictionH row N lval flow.Φ s i l Z
  have hg : ∀ l, Measurable (g l) := fun l =>
    measurable_predictionH row N lval flow s i l
  have h : Measurable (fun Z : Config N => ∑ l ∈ predictionOmitIndex (N := N) i j k, g l Z) :=
    Finset.measurable_sum _ (fun l _ => hg l)
  simpa [predictionHSum, g] using h

lemma measurable_predictionForceSum (α : ℝ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ)
    {T : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (i j k : Fin N) :
    Measurable (fun p : ℝ × Config N =>
      predictionForceSum α χ row N lval flow.Φ s i j k p.1 p.2) := by
  let g : Fin N → ℝ × Config N → Pos := fun l p =>
    predictionQ α χ row N lval
      (position (independentRel flow.Φ s p.1 (p.2 i) (p.2 l)))
      (velocity (independentRel flow.Φ s p.1 (p.2 i) (p.2 l)))
  have hg : ∀ l, Measurable (g l) := fun l =>
    measurable_predictionQ_relative hχ row N lval flow s i l
  have hsum : Measurable (fun p : ℝ × Config N =>
      ∑ l ∈ predictionOmitIndex (N := N) i j k, g l p) :=
    Finset.measurable_sum _ (fun l _ => hg l)
  have hsm : Measurable (fun p : ℝ × Config N =>
      (1 / (N : ℝ)) • ∑ l ∈ predictionOmitIndex (N := N) i j k, g l p) :=
    hsum.const_smul (1 / (N : ℝ))
  simpa [predictionForceSum, g] using hsm

lemma measurable_predictionForceIntegrand {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : C2Profile α T f)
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
    (measurable_profileRieszField hα hf).comp hpos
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

lemma measurable_predictionForceProcess {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : C2Profile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (N : ℕ) (lval : ℝ) (i j k : Fin N) :
    Measurable (fun p : ℝ × Config N =>
      predictionForceProcess α T χ f row flow s N lval i j k p.1 p.2) := by
  have hjoint := measurable_predictionForceIntegrand hα hf hχ row flow s N lval i j k
  exact measurable_intervalIntegral_zero
    (f := fun (r : ℝ) (Z : Config N) =>
      predictionForceIntegrand α T χ f row flow s N lval i j k r Z) hjoint

/-- The inputs S1 and S2 needed for `eq:good`, with their exact statements.

Fields:
* `q_norm` (S1): `‖Q_l‖ ≤ C (B_l + |Y|)^{-α}`;
* `q_close`, `M_mean`, `Q_time_sq`, `caps_force`, `caps_M` (S2): the three
  conditional means and the two deterministic bounds of `eq:caps`. -/
structure PredictionInputs (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (flow : IndependentVlasovFlow α T f) : Prop where
  q_norm : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ row : ScalesRow, IsSignScaleRow row → ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ Y W : Pos,
        ‖predictionQ α χ row N lval Y W‖ ≤
          C * (predictionRadius row N lval W + ‖Y‖) ^ (-α)
  q_close : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ row : ScalesRow, IsSignScaleRow row → ∀ lval : ℝ, IsS2Radius row N lval →
    ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
      ∫ z : Phase, ‖predictionQ α χ row N lval (position (ξ - z)) (velocity (ξ - z)) -
          rieszKernel α (position (ξ - z))‖ ∂(vlasovMeasure f t) ≤
        C * lval ^ (1 + (row.d : ℝ))
  M_mean : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ row : ScalesRow, IsSignScaleRow row → ∀ lval : ℝ, IsS2Radius row N lval →
    ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
      ∫ z : Phase, predictionM row N lval (position (ξ - z)) (velocity (ξ - z))
          ∂(vlasovMeasure f t) ≤ C * (N : ℝ) ^ η
  Q_time_sq : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ N : ℕ in atTop,
    ∀ row : ScalesRow, IsSignScaleRow row → ∀ lval : ℝ, IsS2Radius row N lval →
    ∀ s ∈ profileTimeInterval T, s + signH row N ∈ profileTimeInterval T →
    ∀ w' : Phase,
      ∫ w : Phase,
        (∫ u in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N lval
              (position (flow.Φ (s + u) 0 w) - position (flow.Φ (s + u) 0 w'))
              (velocity (flow.Φ (s + u) 0 w) - velocity (flow.Φ (s + u) 0 w'))‖)^2
        ∂(vlasovMeasure f 0)
      ≤ C * (N : ℝ) ^ η * signH row N
  caps_force : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ row : ScalesRow, IsSignScaleRow row → ∀ lval : ℝ, IsS2Radius row N lval →
    ∀ s ∈ profileTimeInterval T, s + signH row N ∈ profileTimeInterval T →
    ∀ zi zk : Phase,
      ∫ u in (0 : ℝ)..(signH row N),
          ‖predictionQ α χ row N lval
            (position (flow.Φ (s + u) s zi) - position (flow.Φ (s + u) s zk))
            (velocity (flow.Φ (s + u) s zi) - velocity (flow.Φ (s + u) s zk))‖
        ≤ C * lval ^ (-1 + (row.d : ℝ))
  caps_M : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ row : ScalesRow, IsSignScaleRow row → ∀ lval : ℝ, IsS2Radius row N lval →
    ∀ s ∈ profileTimeInterval T, s + signH row N ∈ profileTimeInterval T →
    ∀ zi zk : Phase,
      ∫ u in (0 : ℝ)..(signH row N),
          predictionM row N lval
            (position (flow.Φ (s + u) s zi) - position (flow.Φ (s + u) s zk))
            (velocity (flow.Φ (s + u) s zi) - velocity (flow.Φ (s + u) s zk))
        ≤ C * lval ^ (-2 + (row.d : ℝ))


end RieszChaos
