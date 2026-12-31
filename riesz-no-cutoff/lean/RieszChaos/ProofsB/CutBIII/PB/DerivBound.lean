module

public import RieszChaos.ProofsB.CutBIII.PB.CrudeVarBounds
public import RieszChaos.ProofsB.S10.Corrected.Transport

/-!
# Independent-path facts on the enlarged base-time interval

For the base-time derivative of the recursive paths at `s ∈ [0,T]` we need
differentiation in a convex interval around `[0,T]` still inside
`[0,T+1]`.  The independent characteristic lemmas are repeated on any
`σ ∈ profileTimeInterval T` with `σ + r ≤ T+1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII.PB

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected
open RieszChaos.ProofsB.S11

lemma m1_continuousOn_independentPath_S
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {σ h : ℝ} (hσ : σ ∈ profileTimeInterval T) (hσh : σ + h ≤ T + 1)
    (hT : 0 < T) (z : Phase) :
    ContinuousOn (fun r : ℝ => independentPath Φ σ r z) (Set.Icc (0 : ℝ) h) := by
  have hΦc : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := hΦ.contDiffOn.continuousOn
  have hmap : Continuous (fun r : ℝ => (σ + r, Φ 0 σ z)) := by fun_prop
  have hmaps : Set.MapsTo (fun r : ℝ => (σ + r, Φ 0 σ z)) (Set.Icc (0 : ℝ) h)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
    intro r hr
    refine ⟨?_, Set.mem_univ _⟩
    unfold profileTimeInterval
    exact ⟨by linarith [hσ.1, hr.1], by linarith [hr.2, hσh]⟩
  have hcomp := hΦc.comp hmap.continuousOn hmaps
  refine hcomp.congr ?_
  intro r hr
  unfold independentPath
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hT]⟩
  have hsr : σ + r ∈ profileTimeInterval T := (hmaps hr).1
  exact (hΦ.composition (σ + r) hsr 0 h0 σ hσ z).symm

lemma m1_independentPath_hasDerivAt_S
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {σ r : ℝ} (hσ : σ ∈ profileTimeInterval T)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hσr0 : 0 < σ + r) (hσr1 : σ + r < T + 1) (z : Phase) :
    HasDerivAt (fun q : ℝ => independentPath Φ σ q z)
      (vlasovField α f (σ + r) (independentPath Φ σ r z)) r := by
  have hsr_mem : σ + r ∈ profileTimeInterval T := ⟨le_of_lt hσr0, le_of_lt hσr1⟩
  have hd : HasDerivWithinAt (fun t : ℝ => Φ t σ z)
      (vlasovField α f (σ + r) (Φ (σ + r) σ z)) (profileTimeInterval T) (σ + r) :=
    hΦ.deriv (σ + r) hsr_mem σ hσ z
  have hd_at : HasDerivAt (fun t : ℝ => Φ t σ z)
      (vlasovField α f (σ + r) (Φ (σ + r) σ z)) (σ + r) := by
    refine hd.hasDerivAt ?_
    rw [profileTimeInterval, Icc_mem_nhds_iff]
    exact ⟨hσr0, hσr1⟩
  have hshift : HasDerivAt (fun q : ℝ => σ + q) 1 r := by
    simpa [add_comm] using (hasDerivAt_id r).const_add σ
  have hcomp := HasDerivAt.scomp r hd_at hshift
  convert hcomp using 1
  · funext q
    unfold independentPath
    rfl
  · unfold independentPath
    simp

lemma m1_independentPath_velocity_eq_integral_S
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {σ u : ℝ} (hσ : σ ∈ profileTimeInterval T) (hT : 0 < T)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hσu : σ + u ≤ T + 1) (z : Phase)
    (hEcont : ContinuousOn
      (fun r : ℝ => rieszField α f (σ + r) (position (independentPath Φ σ r z)))
      (Set.Icc (0 : ℝ) u)) :
    velocity (independentPath Φ σ u z) =
      velocity z + ∫ r in (0 : ℝ)..u,
        rieszField α f (σ + r) (position (independentPath Φ σ r z)) := by
  let γ : ℝ → Phase := fun r => independentPath Φ σ r z
  let E : ℝ → Pos := fun r => rieszField α f (σ + r) (position (γ r))
  have hγcont : ContinuousOn γ (Set.Icc (0 : ℝ) u) :=
    m1_continuousOn_independentPath_S hΦ hσ hσu hT z
  have hvelcont : ContinuousOn (fun r : ℝ => velocity (γ r)) (Set.Icc (0 : ℝ) u) :=
    (by fun_prop : Continuous (fun p : Phase => p.2)).comp_continuousOn hγcont
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) u,
      HasDerivAt (fun q : ℝ => velocity (γ q)) (E r) r := by
    intro r hr
    have hσr1 : σ + r < T + 1 := by linarith [hr.2, hσu]
    have hσr0 : 0 < σ + r := by linarith [hσ.1, hr.1]
    have hγd := m1_independentPath_hasDerivAt_S hΦ hσ hr.1 (lt_of_lt_of_le hr.2 hu1)
      hσr0 hσr1 z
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
    simpa using hΦ.identity σ hσ z
  have hval := congrArg velocity hγ0
  have hFTC' : ∫ r in (0 : ℝ)..u, E r = velocity (γ u) - velocity z := by
    simpa [hγ0] using hFTC
  have hgoal : velocity (γ u) = velocity z + ∫ r in (0 : ℝ)..u, E r := by
    rw [hFTC']
    abel
  simpa [γ, E, independentPath] using hgoal

lemma m1_continuousOn_rieszField_independent_S
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hfield : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)))
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {σ h : ℝ} (hσ : σ ∈ profileTimeInterval T) (hσh : σ + h ≤ T + 1)
    (hT : 0 < T) (z : Phase) :
    ContinuousOn (fun r : ℝ => rieszField α f (σ + r)
      (position (independentPath Φ σ r z))) (Set.Icc (0 : ℝ) h) := by
  have hpath : ContinuousOn (fun r : ℝ => independentPath Φ σ r z)
      (Set.Icc (0 : ℝ) h) :=
    m1_continuousOn_independentPath_S hΦ hσ hσh hT z
  have hpos : ContinuousOn (fun r : ℝ => position (independentPath Φ σ r z))
      (Set.Icc (0 : ℝ) h) :=
    ((continuous_fst : Continuous fun q : Phase => q.1).comp_continuousOn hpath)
  have hmap : ContinuousOn (fun r : ℝ => (σ + r, position (independentPath Φ σ r z)))
      (Set.Icc (0 : ℝ) h) :=
    ((continuous_const.add continuous_id).continuousOn).prodMk hpos
  have hmaps : Set.MapsTo (fun r : ℝ => (σ + r, position (independentPath Φ σ r z)))
      (Set.Icc (0 : ℝ) h) (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := by
    intro r hr
    refine ⟨?_, Set.mem_univ _⟩
    unfold profileTimeInterval
    exact ⟨by linarith [hσ.1, hr.1], by linarith [hr.2, hσh]⟩
  simpa [Function.comp_def] using hfield.comp hmap hmaps

lemma m1_norm_velocity_independentPath_S
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hfield : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)))
    (hT : 0 < T) {CE : ℝ} (hCE0 : 0 ≤ CE)
    (hCE : ∀ t ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField α f t x‖ ≤ CE)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {σ u : ℝ} (hσ : σ ∈ profileTimeInterval T)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hσu : σ + u ≤ T + 1) (z : Phase) :
    ‖velocity (independentPath Φ σ u z)‖ ≤ ‖velocity z‖ + CE := by
  have hEcont := m1_continuousOn_rieszField_independent_S hfield hΦ hσ hσu hT z
  have hvel := m1_independentPath_velocity_eq_integral_S hΦ hσ hT hu0 hu1 hσu z hEcont
  rw [hvel]
  have hint : ‖∫ r in (0 : ℝ)..u,
        rieszField α f (σ + r) (position (independentPath Φ σ r z))‖ ≤
      CE * |u - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := u) (C := CE) ?_
    intro r hr
    have hr' : r ∈ Set.Ioc (0 : ℝ) u := by simpa [Set.uIoc_of_le hu0] using hr
    have hmem : σ + r ∈ profileTimeInterval T := by
      unfold profileTimeInterval
      exact ⟨by linarith [hσ.1, hr'.1.le], by linarith [hσu, hr'.2]⟩
    exact hCE (σ + r) hmem _
  have hint' : ‖∫ r in (0 : ℝ)..u,
        rieszField α f (σ + r) (position (independentPath Φ σ r z))‖ ≤ CE := by
    have h := hint
    rw [sub_zero, abs_of_nonneg hu0] at h
    calc _ ≤ CE * u := h
      _ ≤ CE * 1 := by gcongr
      _ = CE := by ring
  calc ‖velocity z + ∫ r in (0 : ℝ)..u,
        rieszField α f (σ + r) (position (independentPath Φ σ r z))‖
      ≤ ‖velocity z‖ + ‖∫ r in (0 : ℝ)..u,
          rieszField α f (σ + r) (position (independentPath Φ σ r z))‖ := norm_add_le _ _
    _ ≤ ‖velocity z‖ + CE := add_le_add le_rfl hint'

lemma m1_independentPath_base_hasDerivWithinAt
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s u : ℝ} (hsP : s ∈ profileTimeInterval T)
    (ht0 : 0 < s + u) (ht1 : s + u < T + 1)
    (z : Phase) :
    HasDerivWithinAt (fun σ => independentPath Φ σ u z)
      (vlasovField α f (s + u) (independentPath Φ s u z) -
        (fderiv ℝ (fun w : Phase => Φ (s + u) s w) z) (vlasovField α f s z))
      (profileTimeInterval T) s := by
  have h0P : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hsP.1, hsP.2]⟩
  set t : ℝ := s + u with ht_def
  have htP : t ∈ profileTimeInterval T := by
    refine ⟨?_, ?_⟩
    · show 0 ≤ s + u
      exact le_of_lt ht0
    · show s + u ≤ T + 1
      exact le_of_lt ht1
  have hnhds_t : profileTimeInterval T ∈ 𝓝 t :=
    Icc_mem_nhds (by show (0 : ℝ) < s + u; exact ht0)
      (by show s + u < T + 1; exact ht1)
  let Bf : ℝ × Phase → Phase := fun p => Φ 0 p.1 p.2
  let Cf : ℝ × Phase → Phase := fun p => Φ p.1 0 p.2
  let Sprod : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (Set.univ : Set Phase)
  have hBdiff : DifferentiableOn ℝ Bf Sprod :=
    hΦ.contDiffOn_backward.differentiableOn (by norm_num)
  have hBpt : (s, z) ∈ Sprod := ⟨hsP, Set.mem_univ _⟩
  set LB : ℝ × Phase →L[ℝ] Phase := fderivWithin ℝ Bf Sprod (s, z) with hLB
  have hBfd : HasFDerivWithinAt Bf LB Sprod (s, z) :=
    (hBdiff (s, z) hBpt).hasFDerivWithinAt
  have hCdiff : DifferentiableOn ℝ Cf Sprod :=
    hΦ.contDiffOn.differentiableOn (by norm_num)
  have hCpt : (t, Bf (s, z)) ∈ Sprod := ⟨htP, Set.mem_univ _⟩
  set LC : ℝ × Phase →L[ℝ] Phase := fderivWithin ℝ Cf Sprod (t, Bf (s, z)) with hLC
  have hCfd : HasFDerivWithinAt Cf LC Sprod (t, Bf (s, z)) :=
    (hCdiff (t, Bf (s, z)) hCpt).hasFDerivWithinAt
  -- Slice derivatives in the phase variable.
  have hSL : ∀ w : Phase, LB ((0 : ℝ), w) =
      (fderiv ℝ (fun y : Phase => Φ 0 s y) z) w := by
    intro w
    have hc : HasFDerivWithinAt (fun y : Phase => ((s, y) : ℝ × Phase))
        ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)) Set.univ z :=
      ((hasFDerivAt_const s z).prodMk (hasFDerivAt_id z)).hasFDerivWithinAt
    have hg : HasFDerivWithinAt (fun y : Phase => Bf (s, y))
        (LB.comp ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)))
        Set.univ z :=
      hBfd.comp z hc (fun y _ => ⟨hsP, Set.mem_univ _⟩)
    have h2 : fderiv ℝ (fun y : Phase => Φ 0 s y) z =
        LB.comp ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)) := by
      rw [← fderivWithin_univ]
      exact hg.fderivWithin uniqueDiffWithinAt_univ
    rw [h2]
    simp
  have hCL : ∀ w : Phase, LC ((0 : ℝ), w) =
      (fderiv ℝ (fun y : Phase => Φ t 0 y) (Bf (s, z))) w := by
    intro w
    have hc : HasFDerivWithinAt (fun y : Phase => ((t, y) : ℝ × Phase))
        ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)) Set.univ (Bf (s, z)) :=
      ((hasFDerivAt_const t (Bf (s, z))).prodMk (hasFDerivAt_id (Bf (s, z)))).hasFDerivWithinAt
    have hg : HasFDerivWithinAt (fun y : Phase => Cf (t, y))
        (LC.comp ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)))
        Set.univ (Bf (s, z)) :=
      hCfd.comp (Bf (s, z)) hc (fun y _ => ⟨htP, Set.mem_univ _⟩)
    have h2 : fderiv ℝ (fun y : Phase => Φ t 0 y) (Bf (s, z)) =
        LC.comp ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)) := by
      rw [← fderivWithin_univ]
      exact hg.fderivWithin uniqueDiffWithinAt_univ
    rw [h2]
    simp
  -- Time-slice derivative of `Cf` at `t` is the forward Vlasov field.
  have hC_time : LC ((1 : ℝ), (0 : Phase)) =
      vlasovField α f t (Φ t s z) := by
    have hcurve : HasDerivWithinAt (fun r : ℝ => ((r, Bf (s, z)) : ℝ × Phase))
        ((1 : ℝ), (0 : Phase)) (profileTimeInterval T) t :=
      (hasDerivWithinAt_id t (profileTimeInterval T)).prodMk
        (hasDerivWithinAt_const t (profileTimeInterval T) (Bf (s, z)))
    have hmap : MapsTo (fun r : ℝ => ((r, Bf (s, z)) : ℝ × Phase))
        (profileTimeInterval T) Sprod := fun r hr => ⟨hr, Set.mem_univ _⟩
    have hc := hCfd.comp_hasDerivWithinAt t hcurve hmap
    have hAt1 : HasDerivAt (fun r : ℝ => Cf (r, Bf (s, z)))
        (LC ((1 : ℝ), (0 : Phase))) t := by
      simpa [Function.comp_def, Cf] using hc.hasDerivAt hnhds_t
    have hFwd := hΦ.deriv t htP 0 h0P (Bf (s, z))
    have hAt2 : HasDerivAt (fun r : ℝ => Cf (r, Bf (s, z)))
        (vlasovField α f t (Φ t 0 (Bf (s, z)))) t := by
      simpa [Cf] using hFwd.hasDerivAt hnhds_t
    have hval := hAt1.unique hAt2
    have h0eq : Φ t 0 (Bf (s, z)) = Φ t s z := by
      simpa [Bf] using hΦ.composition t htP 0 h0P s hsP z
    rw [hval, h0eq]
  -- Derivative of `Bf (·, z)` at `s`.
  let dB : Phase := LB ((1 : ℝ), (0 : Phase))
  have hBs : HasDerivWithinAt (fun σ : ℝ => Bf (σ, z)) dB (profileTimeInterval T) s := by
    have hcurve : HasDerivWithinAt (fun r : ℝ => ((r, z) : ℝ × Phase))
        ((1 : ℝ), (0 : Phase)) (profileTimeInterval T) s :=
      (hasDerivWithinAt_id s (profileTimeInterval T)).prodMk
        (hasDerivWithinAt_const s (profileTimeInterval T) z)
    have hmap : MapsTo (fun r : ℝ => ((r, z) : ℝ × Phase))
        (profileTimeInterval T) Sprod := fun r hr => ⟨hr, Set.mem_univ _⟩
    simpa [dB, Function.comp_def, Bf] using hBfd.comp_hasDerivWithinAt s hcurve hmap
  -- The identity `r ↦ Bf (r, Φ r s z)` is constant, which determines `dB`.
  have hLB1_zero : LB ((1 : ℝ), vlasovField α f s z) = 0 := by
    have hA : HasDerivWithinAt (fun r : ℝ => Φ r s z) (vlasovField α f s z)
        (profileTimeInterval T) s := by
      have h := hΦ.deriv s hsP s hsP z
      simpa [hΦ.identity s hsP z] using h
    have hcurve1 : HasDerivWithinAt (fun r : ℝ => ((r, Φ r s z) : ℝ × Phase))
        ((1 : ℝ), vlasovField α f s z) (profileTimeInterval T) s :=
      (hasDerivWithinAt_id s (profileTimeInterval T)).prodMk hA
    have hcs1 : (fun r : ℝ => ((r, Φ r s z) : ℝ × Phase)) s = (s, z) := by
      simp [hΦ.identity s hsP z]
    have hmap1 : MapsTo (fun r : ℝ => ((r, Φ r s z) : ℝ × Phase))
        (profileTimeInterval T) Sprod := fun r hr => ⟨hr, Set.mem_univ _⟩
    have hcomp1 : HasDerivWithinAt (fun r : ℝ => Bf (r, Φ r s z))
        (LB ((1 : ℝ), vlasovField α f s z)) (profileTimeInterval T) s := by
      have hBfd' : HasFDerivWithinAt Bf LB Sprod
          ((fun r : ℝ => ((r, Φ r s z) : ℝ × Phase)) s) := by
        rw [hcs1]; exact hBfd
      simpa [Function.comp_def, Bf] using hBfd'.comp_hasDerivWithinAt s hcurve1 hmap1
    have hconst1 : HasDerivWithinAt (fun r : ℝ => Bf (r, Φ r s z)) (0 : Phase)
        (profileTimeInterval T) s := by
      refine (hasDerivWithinAt_const s (profileTimeInterval T) (Bf (s, z))).congr ?_ ?_
      · intro r hr
        exact hΦ.composition 0 h0P r hr s hsP z
      · show Bf (s, Φ s s z) = Bf (s, z)
        simp [Bf, hΦ.identity s hsP z]
    have hu : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
      (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1)) s hsP
    exact UniqueDiffWithinAt.eq_deriv (profileTimeInterval T) hu hcomp1 hconst1
  have hdB : dB = - (fderiv ℝ (fun y : Phase => Φ 0 s y) z) (vlasovField α f s z) := by
    have hsplit : ((1 : ℝ), vlasovField α f s z) =
        ((1 : ℝ), (0 : Phase)) + ((0 : ℝ), vlasovField α f s z) := by
      ext <;> simp
    have h := hLB1_zero
    rw [hsplit, map_add, hSL] at h
    exact eq_neg_of_add_eq_zero_left h
  -- Derivative of the composite `Cf (t, Bf (·, z))` at `s`.
  have hCL_eq : LC ((1 : ℝ), dB) =
      vlasovField α f t (Φ t s z) -
        (fderiv ℝ (fun y : Phase => Φ t s y) z) (vlasovField α f s z) := by
    have hfwd_cd : ContDiff ℝ 1 (fun w : Phase => Φ t 0 w) :=
      characteristic_forward_contDiff hΦ htP
    have hbwd_cd : ContDiff ℝ 1 (fun y : Phase => Φ 0 s y) :=
      characteristic_backward_contDiff hΦ hsP
    have hFwd_d : DifferentiableAt ℝ (fun w : Phase => Φ t 0 w) (Φ 0 s z) :=
      (hfwd_cd.differentiable (by simp)) (Φ 0 s z)
    have hBwd_d : DifferentiableAt ℝ (fun y : Phase => Φ 0 s y) z :=
      (hbwd_cd.differentiable (by simp)) z
    have hfderiv_comp : fderiv ℝ (fun y : Phase => Φ t s y) z =
        (fderiv ℝ (fun w : Phase => Φ t 0 w) (Φ 0 s z)).comp
          (fderiv ℝ (fun y : Phase => Φ 0 s y) z) := by
      have hfun : (fun y : Phase => Φ t s y) =
          fun y => (fun w => Φ t 0 w) ((fun y => Φ 0 s y) y) := by
        funext y
        exact (hΦ.composition t htP 0 h0P s hsP y).symm
      rw [hfun]
      exact fderiv_comp z hFwd_d hBwd_d
    have hsplit2 : ((1 : ℝ), dB) =
        ((1 : ℝ), (0 : Phase)) + ((0 : ℝ), dB) := by
      ext <;> simp
    rw [hsplit2, map_add, hCL dB, hdB, map_neg, hC_time]
    have hLv : (fderiv ℝ (fun y : Phase => Φ t s y) z) (vlasovField α f s z) =
        (fderiv ℝ (fun w : Phase => Φ t 0 w) (Φ 0 s z))
          ((fderiv ℝ (fun y : Phase => Φ 0 s y) z) (vlasovField α f s z)) := by
      rw [hfderiv_comp]
      rfl
    rw [hLv]
    abel
  -- Assemble the derivative of `independentPath Φ · u z` on the local set.
  let S' : Set ℝ := profileTimeInterval T ∩ (Set.Ioi (-u) ∩ Set.Iio (T + 1 - u))
  have hs_gt_neg : -u < s := by linarith [ht0]
  have hs_lt : s < T + 1 - u := by linarith [ht1]
  have hsS' : s ∈ S' := ⟨hsP, hs_gt_neg, hs_lt⟩
  have hS'_mem : S' ∈ 𝓝[profileTimeInterval T] s := by
    have hIoi : Set.Ioi (-u) ∈ 𝓝 s := Ioi_mem_nhds hs_gt_neg
    have hIio : Set.Iio (T + 1 - u) ∈ 𝓝 s := Iio_mem_nhds hs_lt
    exact Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Filter.inter_mem hIoi hIio))
  have hB_s' : HasDerivWithinAt (fun σ : ℝ => Bf (σ, z)) dB S' s :=
    hBs.mono (fun σ hσ => hσ.1)
  have hcurveσ : HasDerivWithinAt (fun σ : ℝ => ((σ + u, Bf (σ, z)) : ℝ × Phase))
      ((1 : ℝ), dB) S' s := by
    have h1 : HasDerivWithinAt (fun σ : ℝ => σ + u) (1 : ℝ) S' s := by
      simpa using (hasDerivWithinAt_id s S').add_const u
    exact h1.prodMk hB_s'
  have hmapσ : MapsTo (fun σ : ℝ => ((σ + u, Bf (σ, z)) : ℝ × Phase)) S' Sprod := by
    intro σ hσ
    have hσ_gt : -u < σ := hσ.2.1
    have hσ_lt : σ < T + 1 - u := hσ.2.2
    have hσu_ge : 0 ≤ σ + u := by linarith
    have hσu_le : σ + u ≤ T + 1 := by linarith
    exact ⟨⟨hσu_ge, hσu_le⟩, Set.mem_univ _⟩
  have hCfd' : HasFDerivWithinAt Cf LC Sprod
      ((fun σ : ℝ => ((σ + u, Bf (σ, z)) : ℝ × Phase)) s) := by
    have hcs : ((fun σ : ℝ => ((σ + u, Bf (σ, z)) : ℝ × Phase)) s) = (t, Bf (s, z)) := by
      simp [t]
    rw [hcs]; exact hCfd
  have hcompσ := hCfd'.comp_hasDerivWithinAt s hcurveσ hmapσ
  have hcompσ' : HasDerivWithinAt (fun σ : ℝ => Cf (σ + u, Bf (σ, z)))
      (LC ((1 : ℝ), dB)) S' s := by
    simpa [Function.comp_def, Cf] using hcompσ
  have hcongr : Set.EqOn (fun σ : ℝ => Cf (σ + u, Bf (σ, z)))
      (fun σ : ℝ => independentPath Φ σ u z) S' := by
    intro σ hσ
    have hσP : σ ∈ profileTimeInterval T := hσ.1
    have hσ_gt : -u < σ := hσ.2.1
    have hσ_lt : σ < T + 1 - u := hσ.2.2
    have hσuP : σ + u ∈ profileTimeInterval T := by
      refine ⟨?_, ?_⟩
      · linarith
      · linarith
    exact hΦ.composition (σ + u) hσuP 0 h0P σ hσP z
  have hcomp_ind : HasDerivWithinAt (fun σ : ℝ => independentPath Φ σ u z)
      (LC ((1 : ℝ), dB)) S' s :=
    hcompσ'.congr (fun σ hσ => (hcongr (x := σ) hσ).symm) (hcongr (x := s) hsS').symm
  have hfinal := hcomp_ind.mono_of_mem_nhdsWithin hS'_mem
  rw [hCL_eq] at hfinal
  simpa [t, independentPath] using hfinal


end RieszChaos.ProofsB.CutBIII.PB
