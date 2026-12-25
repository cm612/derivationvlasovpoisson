module

public import RieszChaos.ProofsB.S5.S5Summand

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

lemma mem_profileTimeInterval_of_mem_Icc {T s : ℝ} (hT : 0 ≤ T) (hs : s ∈ Set.Icc (0 : ℝ) T) :
    s ∈ profileTimeInterval T := by
  unfold profileTimeInterval
  exact ⟨hs.1, by linarith [hs.2]⟩

lemma independentPath_hasDerivAt
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s r : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hr0 : 0 < r) (hr1 : r < 1) (z : Phase) :
    HasDerivAt (fun q : ℝ => independentPath Φ s q z)
      (vlasovField α f (s + r) (independentPath Φ s r z)) r := by
  have hsr_mem : s + r ∈ profileTimeInterval T := by
    unfold profileTimeInterval
    constructor <;> linarith [hs.1, hs.2, hr0, hr1]
  have hs_mem : s ∈ profileTimeInterval T := mem_profileTimeInterval_of_mem_Icc hT hs
  have hd : HasDerivWithinAt (fun t : ℝ => Φ t s z)
      (vlasovField α f (s + r) (Φ (s + r) s z)) (profileTimeInterval T) (s + r) :=
    hΦ.deriv (s + r) hsr_mem s hs_mem z
  have hd_at : HasDerivAt (fun t : ℝ => Φ t s z)
      (vlasovField α f (s + r) (Φ (s + r) s z)) (s + r) := by
    refine hd.hasDerivAt ?_
    rw [profileTimeInterval, Icc_mem_nhds_iff]
    exact ⟨by linarith [hs.1, hr0], by linarith [hs.2, hr1]⟩
  have hshift : HasDerivAt (fun q : ℝ => s + q) 1 r := by
    simpa [add_comm] using (hasDerivAt_id r).const_add s
  have hcomp := HasDerivAt.scomp r hd_at hshift
  convert hcomp using 1
  · funext q
    unfold independentPath
    rfl
  · unfold independentPath
    simp

lemma continuousOn_independentPath
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s h : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) (hh : h ≤ 1) (z : Phase) :
    ContinuousOn (fun r : ℝ => independentPath Φ s r z) (Set.Icc (0 : ℝ) h) := by
  have hΦc : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := hΦ.contDiffOn.continuousOn
  have hmap : Continuous (fun r : ℝ => (s + r, Φ 0 s z)) := by fun_prop
  have hmaps : Set.MapsTo (fun r : ℝ => (s + r, Φ 0 s z)) (Set.Icc (0 : ℝ) h)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
    intro r hr
    refine ⟨?_, Set.mem_univ _⟩
    unfold profileTimeInterval
    constructor
    · linarith [hs.1, hr.1]
    · linarith [hs.2, hr.2, hh]
  have hcomp := hΦc.comp hmap.continuousOn hmaps
  refine hcomp.congr ?_
  intro r hr
  unfold independentPath
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
    unfold profileTimeInterval; constructor <;> linarith
  have hsr : s + r ∈ profileTimeInterval T := (hmaps hr).1
  exact (hΦ.composition (s + r) hsr 0 h0 s (mem_profileTimeInterval_of_mem_Icc hT hs) z).symm

/-- The velocity component of the independent characteristic is the integral
of the Riesz field along the path, assuming continuity of the field along it. -/
lemma independentPath_velocity_eq_integral
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (z : Phase)
    (hEcont : ContinuousOn
      (fun r : ℝ => rieszField α f (s + r) (position (independentPath Φ s r z)))
      (Set.Icc (0 : ℝ) u)) :
    velocity (independentPath Φ s u z) =
      velocity z + ∫ r in (0 : ℝ)..u,
        rieszField α f (s + r) (position (independentPath Φ s r z)) := by
  let γ : ℝ → Phase := fun r => independentPath Φ s r z
  let E : ℝ → Pos := fun r => rieszField α f (s + r) (position (γ r))
  have hγcont : ContinuousOn γ (Set.Icc (0 : ℝ) u) :=
    continuousOn_independentPath hΦ hs hT hu1 z
  have hvelcont : ContinuousOn (fun r : ℝ => velocity (γ r)) (Set.Icc (0 : ℝ) u) :=
    (by fun_prop : Continuous (fun p : Phase => p.2)).comp_continuousOn hγcont
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) u,
      HasDerivAt (fun q : ℝ => velocity (γ q)) (E r) r := by
    intro r hr
    have hγd := independentPath_hasDerivAt hΦ hs hT hr.1 (lt_of_lt_of_le hr.2 hu1) z
    have hproj : HasFDerivAt (fun p : Phase => p.2)
        (ContinuousLinearMap.snd ℝ Pos Pos) (γ r) :=
      (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt
    have hcomp := hproj.comp_hasDerivAt r hγd
    convert hcomp using 1
    · funext q
      rfl
    · simp [γ, E, velocity, vlasovField, independentPath]
  have hEint : IntervalIntegrable E volume (0 : ℝ) u := by
    have h' : ContinuousOn E (Set.uIcc (0 : ℝ) u) := by
      rwa [uIcc_of_le hu0]
    exact h'.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu0 hvelcont hderiv hEint
  have hγ0 : γ 0 = z := by
    unfold γ independentPath
    simpa using hΦ.identity s (mem_profileTimeInterval_of_mem_Icc hT hs) z
  have hval := congrArg velocity hγ0
  -- hFTC : ∫ E = velocity (γ u) - velocity (γ 0)
  have hFTC' : ∫ r in (0 : ℝ)..u, E r = velocity (γ u) - velocity z := by
    simpa [hγ0] using hFTC
  have hgoal : velocity (γ u) = velocity z + ∫ r in (0 : ℝ)..u, E r := by
    rw [hFTC']
    abel
  simpa [γ, E, independentPath] using hgoal

/-- The position component of the independent characteristic is the integral
of its velocity component. -/
lemma independentPath_position_eq_integral
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (z : Phase) :
    position (independentPath Φ s u z) =
      position z + ∫ r in (0 : ℝ)..u, velocity (independentPath Φ s r z) := by
  let γ : ℝ → Phase := fun r => independentPath Φ s r z
  have hγcont : ContinuousOn γ (Set.Icc (0 : ℝ) u) :=
    continuousOn_independentPath hΦ hs hT hu1 z
  have hposcont : ContinuousOn (fun r : ℝ => position (γ r)) (Set.Icc (0 : ℝ) u) :=
    (by fun_prop : Continuous (fun p : Phase => p.1)).comp_continuousOn hγcont
  have hvelcont : ContinuousOn (fun r : ℝ => velocity (γ r)) (Set.Icc (0 : ℝ) u) :=
    (by fun_prop : Continuous (fun p : Phase => p.2)).comp_continuousOn hγcont
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) u,
      HasDerivAt (fun q : ℝ => position (γ q)) (velocity (γ r)) r := by
    intro r hr
    have hγd := independentPath_hasDerivAt hΦ hs hT hr.1 (lt_of_lt_of_le hr.2 hu1) z
    have hproj : HasFDerivAt (fun p : Phase => p.1)
        (ContinuousLinearMap.fst ℝ Pos Pos) (γ r) :=
      (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt
    have hcomp := hproj.comp_hasDerivAt r hγd
    convert hcomp using 1
    · funext q
      rfl
    · simp [γ, position, velocity, vlasovField, independentPath]
  have hvelint : IntervalIntegrable (fun r : ℝ => velocity (γ r)) volume (0 : ℝ) u := by
    have h' : ContinuousOn (fun r : ℝ => velocity (γ r)) (Set.uIcc (0 : ℝ) u) := by
      rwa [uIcc_of_le hu0]
    exact h'.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu0 hposcont hderiv hvelint
  have hγ0 : γ 0 = z := by
    unfold γ independentPath
    simpa using hΦ.identity s (mem_profileTimeInterval_of_mem_Icc hT hs) z
  have hFTC' : ∫ r in (0 : ℝ)..u, velocity (γ r) = position (γ u) - position z := by
    simpa [hγ0] using hFTC
  have hgoal : position (γ u) = position z + ∫ r in (0 : ℝ)..u, velocity (γ r) := by
    rw [hFTC']
    abel
  simpa [γ, independentPath] using hgoal

/-- The independent characteristic is the integral update with acceleration
the Riesz field along the independent path (the `eq:update` integral form
with the Vlasov field in place of `Q_l`). -/
lemma independentPath_eq_integralUpdate
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (z : Phase)
    (hEcont : ContinuousOn
      (fun r : ℝ => rieszField α f (s + r) (position (independentPath Φ s r z)))
      (Set.Icc (0 : ℝ) u)) :
    independentPath Φ s u z =
      integralUpdate
        (fun r : ℝ => rieszField α f (s + r) (position (independentPath Φ s r z))) z u := by
  have hV := independentPath_velocity_eq_integral hΦ hs hT hu0 hu1 z hEcont
  have hX := independentPath_position_eq_integral hΦ hs hT hu0 hu1 z
  apply Prod.ext
  · have hX' : (independentPath Φ s u z).1 =
        z.1 + ∫ r in (0 : ℝ)..u, (independentPath Φ s r z).2 := by
      simpa [position, velocity] using hX
    simp only [integralUpdate, position]
    rw [hX']
    congr 1
    refine intervalIntegral.integral_congr ?_
    intro r hr
    rw [uIcc_of_le hu0] at hr
    have hEcont_r : ContinuousOn
        (fun q : ℝ => rieszField α f (s + q) (position (independentPath Φ s q z)))
        (Set.Icc (0 : ℝ) r) := by
      refine hEcont.mono ?_
      intro q hq
      exact ⟨hq.1, le_trans hq.2 hr.2⟩
    have hVr := independentPath_velocity_eq_integral hΦ hs hT hr.1
      (le_trans hr.2 hu1) z hEcont_r
    simpa [velocity, position] using hVr
  · simpa only [integralUpdate, velocity] using hV

/-- Continuity of the majorant `M^l` in the phase variable. -/
lemma continuous_predictionMScaled
    (row : ScalesRow) (N : ℕ) (lval b h : ℝ) (hN : 1 ≤ N) (hl : 0 < lval) :
    Continuous (fun p : Phase => predictionMScaled row N lval b h p) := by
  have hlin : Continuous (fun p : Phase => (b • p.1, (b / h : ℝ) • p.2)) := by fun_prop
  have hc := (continuous_predictionM row (N := N) (lval := lval) hN hl).comp hlin
  simpa [predictionMScaled, predictionM, Function.comp_def] using hc

/-- Continuity in time of the majorant along the independent relative path. -/
lemma continuousOn_predictionMAt_ind
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s h : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) (hh : h ≤ 1)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) (hN : 1 ≤ N) (hl : 0 < lval)
    (z₁ z₂ : Phase) :
    ContinuousOn (fun r : ℝ => predictionMAt row N lval Φ s r z₁ z₂)
      (Set.Icc (0 : ℝ) h) := by
  have h₁ : ContinuousOn (fun r : ℝ => independentPath Φ s r z₁) (Set.Icc (0 : ℝ) h) :=
    continuousOn_independentPath hΦ hs hT hh z₁
  have h₂ : ContinuousOn (fun r : ℝ => independentPath Φ s r z₂) (Set.Icc (0 : ℝ) h) :=
    continuousOn_independentPath hΦ hs hT hh z₂
  have hrel : ContinuousOn (fun r : ℝ => independentRel Φ s r z₁ z₂) (Set.Icc (0 : ℝ) h) :=
    h₁.sub h₂
  have hq : ContinuousOn (fun r : ℝ =>
      (position (independentRel Φ s r z₁ z₂), velocity (independentRel Φ s r z₁ z₂)))
      (Set.Icc (0 : ℝ) h) := by
    refine ContinuousOn.prodMk ?_ ?_
    · simpa [position, Function.comp_def] using
        (continuous_fst : Continuous fun p : Phase => p.1).comp_continuousOn hrel
    · simpa [velocity, Function.comp_def] using
        (continuous_snd : Continuous fun p : Phase => p.2).comp_continuousOn hrel
  exact (continuous_predictionM row (N := N) (lval := lval) hN hl).comp_continuousOn hq

/-- Continuity in time of the scaled independent relative path. -/
lemma continuousOn_independent_scaledRelativePath
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s h b : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) (hh : h ≤ 1)
    (w₀ : Phase × Phase) :
    ContinuousOn
      (fun r : ℝ => scaledRelativePath b h
        (fun r z => independentPath Φ s r z)
        (fun r z => independentPath Φ s r z) r w₀)
      (Set.Icc (0 : ℝ) h) := by
  have hrel : ContinuousOn (fun r : ℝ =>
      independentRel Φ s r (unscalePhase b h w₀.1) (unscalePhase b h w₀.2))
      (Set.Icc (0 : ℝ) h) := by
    exact (continuousOn_independentPath hΦ hs hT hh _).sub
      (continuousOn_independentPath hΦ hs hT hh _)
  have heq : (fun r : ℝ => scaledRelativePath b h
        (fun r z => independentPath Φ s r z)
        (fun r z => independentPath Φ s r z) r w₀) =
      fun r => scalePhase b h
        (independentRel Φ s r (unscalePhase b h w₀.1) (unscalePhase b h w₀.2)) := by
    funext r
    unfold scaledRelativePath scaledPath independentRel independentPath
    rw [← scalePhase_sub]
  rw [heq]
  exact (continuous_scalePhase b h).comp_continuousOn hrel



end RieszChaos
