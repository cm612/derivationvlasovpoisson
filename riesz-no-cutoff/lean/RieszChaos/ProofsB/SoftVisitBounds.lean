module

public import RieszChaos.Setting.Linearised
public import RieszChaos.ProofsB.ShellVisitsAux
public import RieszChaos.ProofsB.RieszFlowPotential
public import RieszChaos.ProofsB.SoftVlasovFrameCore
public import RieszChaos.ProofsB.SoftPositivity
public import RieszChaos.ProofsB.SoftBetaContinuity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Visit estimates for two Vlasov characteristics (TeX `eq:visits`)

For a Vlasov frame `Φ` of a `BaseProfile` and a fixed label `z'`, this file
proves the short-time Jacobian/Taylor estimate for `v ↦ position (Φ r' r (x,v))`
and deduces the two-time visit probability bounds used for the shell
estimates (TeX 383--455).

Main results:

* `svb_trajectory_position_taylor`: finite-difference second-order estimate
  `position (Φ r' r (x,v1)) - position (Φ r' r (x,v2)) = (r'-r)(v1-v2) + O(|r'-r|^3)`
  uniformly in `r,r' ∈ softTimeInterval T0`, for `L |r'-r|² ≤ 1`.
* `svb_visit_bound_one_time` / `svb_visit_bound_two_time_cube`: `O(a^3)` visit bound.
* `svb_visit_bound_ratio_of_taylor`: for `r ≠ r'` and `L|r'-r|² ≤ 1`,
  the two-time visit probability is `O(a^6 / |r'-r|^3)`.
* `svb_visit_bound_short_visitBound` and `svb_visit_bound_pair_short_visitBound`:
  the combined short-time bound in `visitBound` form (with constant and
  threshold `u₀ > 0`), and its pair-law version under `μ₀ ⊗ μ₀`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

/-- Under `SoftProfileCoulomb`, the initial measure `f_0 dz` is a probability measure. -/
lemma svb_soft_isProbabilityMeasure_vlasovMeasure_zero {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (h : SoftProfileCoulomb T0 f) (hT0 : 0 ≤ T0) : IsProbabilityMeasure (vlasovMeasure f 0) := by
  constructor
  rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0⟩
  have hint : Integrable (f 0) (volume : Measure Phase) := h.classical.integrable 0 h0
  have hnn : 0 ≤ᵐ[volume] f 0 := by
    filter_upwards with z
    exact le_of_lt (SoftProfileCoulomb.positive_at h h0 z)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, h.initial_mass_one]
  simp

-- include abstract lemma
lemma svb_second_order_approx_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s L : ℝ} (hs : 0 ≤ s) (hL : 0 ≤ L)
    {a b b' : ℝ → E}
    (ha_cont : ContinuousOn a (Icc 0 s))
    (hb_cont : ContinuousOn b (Icc 0 s))
    (ha_deriv : ∀ t ∈ Ico 0 s, HasDerivWithinAt a (b t) (Ici t) t)
    (hb_deriv : ∀ t ∈ Ico 0 s, HasDerivWithinAt b (b' t) (Ici t) t)
    (hb'_bound : ∀ t ∈ Ico 0 s, ‖b' t‖ ≤ L * ‖a t‖)
    (ha0 : a 0 = 0)
    (hLs : L * s ^ 2 ≤ 1) :
    ∀ t ∈ Icc 0 s, ‖a t - t • b 0‖ ≤ (L / 2) * t ^ 3 * ‖b 0‖ := by
  -- (same proof as before, compressed by exact?)
  set w : E := b 0 with hw
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  set lam : ℝ := Real.sqrt L with hlam
  have hlam0 : 0 ≤ lam := Real.sqrt_nonneg _
  have hlam2 : lam * lam = L := Real.mul_self_sqrt hL
  have hls : lam * s ≤ 1 := by
    have hsq : (lam * s) ^ 2 ≤ 1 := by
      have hlam_sq : lam ^ 2 = L := by rw [pow_two, hlam2]
      rw [mul_pow, hlam_sq]; exact hLs
    nlinarith [mul_nonneg hlam0 hs]
  set z : ℝ → E × E := fun t => (lam • a t, b t) with hz
  set z' : ℝ → E × E := fun t => (lam • b t, b' t) with hz'
  have hz_cont : ContinuousOn z (Icc 0 s) :=
    (continuousOn_const.smul ha_cont).prodMk hb_cont
  have hz_deriv : ∀ t ∈ Ico 0 s, HasDerivWithinAt z (z' t) (Ici t) t := by
    intro t ht
    exact (ha_deriv t ht).const_smul lam |>.prodMk (hb_deriv t ht)
  have hz_bound : ∀ t ∈ Ico 0 s, ‖z' t‖ ≤ lam * ‖z t‖ + 0 := by
    intro t ht
    rw [add_zero, Prod.norm_def]
    refine max_le ?_ ?_
    · simp only [hz', hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam0]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hlam0
    · calc ‖b' t‖ ≤ L * ‖a t‖ := hb'_bound t ht
        _ = lam * ‖lam • a t‖ := by
            simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam0]
            rw [← hlam2]; ring
        _ ≤ lam * ‖z t‖ := mul_le_mul_of_nonneg_left (le_max_left _ _) hlam0
  have hz0 : ‖z 0‖ ≤ ‖w‖ := by
    have h : ‖z 0‖ = ‖b 0‖ := by simp [hz, ha0, Prod.norm_def]
    rw [h, hw]
  have hzG := norm_le_gronwallBound_of_norm_deriv_right_le (f := z) (f' := z')
    hz_cont hz_deriv hz0 hz_bound
  have hb_le : ∀ t ∈ Icc 0 s, ‖b t‖ ≤ 3 * ‖w‖ := by
    intro t ht
    have h1 := hzG t ht
    rw [sub_zero, gronwallBound_ε0] at h1
    have hexp : Real.exp (lam * t) ≤ 3 := by
      calc Real.exp (lam * t) ≤ Real.exp 1 := by
            apply Real.exp_le_exp.2
            exact (mul_le_mul_of_nonneg_left ht.2 hlam0).trans hls
        _ ≤ 3 := Real.exp_one_lt_three.le
    have h3 : ‖b t‖ ≤ ‖z t‖ := by
      simp only [hz, Prod.norm_def]; exact le_max_right _ _
    calc ‖b t‖ ≤ ‖z t‖ := h3
      _ ≤ ‖w‖ * Real.exp (lam * t) := h1
      _ ≤ ‖w‖ * 3 := mul_le_mul_of_nonneg_left hexp hw0
      _ = 3 * ‖w‖ := by ring
  have ha_le : ∀ t ∈ Icc 0 s, ‖a t‖ ≤ 3 * ‖w‖ * t := by
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := a) (f' := fun t => b t) (B := fun t => 3 * ‖w‖ * t)
      (B' := fun _ => 3 * ‖w‖) ha_cont ha_deriv (by simp [ha0])
      (fun t => by simpa using (hasDerivAt_id t).const_mul (3 * ‖w‖))
      (fun t ht => hb_le t ⟨ht.1, ht.2.le⟩)
    exact fun t ht => h ht
  have hb_sub : ∀ t ∈ Icc 0 s, ‖b t - w‖ ≤ (3 / 2) * L * ‖w‖ * t ^ 2 := by
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun t => b t - w) (f' := fun t => b' t)
      (B := fun t => (3 / 2) * L * ‖w‖ * t ^ 2)
      (B' := fun t => 3 * L * ‖w‖ * t)
      (hb_cont.sub continuousOn_const)
      (fun t ht => (hb_deriv t ht).sub_const w) (by simp [hw])
      (fun t => by
        have := (hasDerivAt_pow 2 t).const_mul ((3 / 2) * L * ‖w‖)
        convert this using 1; push_cast; ring)
      (fun t ht => by
        refine (hb'_bound t ht).trans ?_
        have hle := ha_le t ⟨ht.1, ht.2.le⟩
        calc L * ‖a t‖ ≤ L * (3 * ‖w‖ * t) := mul_le_mul_of_nonneg_left hle hL
          _ = 3 * L * ‖w‖ * t := by ring)
    exact fun t ht => h ht
  have ha_sub : ∀ t ∈ Icc 0 s, ‖a t - t • w‖ ≤ (1 / 2) * L * ‖w‖ * t ^ 3 := by
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun t => a t - t • w) (f' := fun t => b t - w)
      (B := fun t => (1 / 2) * L * ‖w‖ * t ^ 3)
      (B' := fun t => (3 / 2) * L * ‖w‖ * t ^ 2)
      (ha_cont.sub (continuousOn_id.smul continuousOn_const))
      (fun t ht => by
        have hlin : HasDerivWithinAt (fun r : ℝ => r • w) w (Ici t) t := by
          simpa using ((hasDerivAt_id t).smul_const w).hasDerivWithinAt
        exact (ha_deriv t ht).sub hlin)
      (by simp [ha0])
      (fun t => by
        have := (hasDerivAt_pow 3 t).const_mul ((1 / 2) * L * ‖w‖)
        convert this using 1; push_cast; ring)
      (fun t ht => hb_sub t ⟨ht.1, ht.2.le⟩)
    exact fun t ht => h ht
  intro t ht
  have h := ha_sub t ht
  calc ‖a t - t • b 0‖ = ‖a t - t • w‖ := rfl
    _ ≤ (1 / 2) * L * ‖w‖ * t ^ 3 := h
    _ = (L / 2) * t ^ 3 * ‖b 0‖ := by rw [hw]; ring

/-- Right derivative at an interior profile time. -/
lemma svb_hasDerivWithinAt_Ici_of_profile {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {T0 x : ℝ} (hx0 : 0 ≤ x) (hxT : x < T0)
    (h : HasDerivWithinAt f f' (softTimeInterval T0) x) :
    HasDerivWithinAt f f' (Ici x) x := by
  have hsub : Icc x T0 ⊆ softTimeInterval T0 := by
    intro y hy; exact ⟨le_trans hx0 hy.1, hy.2⟩
  have h1 : HasDerivWithinAt f f' (Icc x T0) x := h.mono hsub
  have hmem : Icc x T0 ∈ nhdsWithin x (Ici x) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Iic T0, ?_, ?_⟩
    · exact Iic_mem_nhds hxT
    · intro y hy; exact ⟨hy.2, hy.1⟩
  exact h1.mono_of_mem_nhdsWithin hmem

/-- Position and velocity differences of two trajectories satisfy `a' = b`,
`‖b'‖ ≤ L ‖a‖`. -/
lemma svb_trajectory_diff_hasDeriv
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : SoftVlasovFrameFields T0 f Φ) {r r' : ℝ}
    (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (_hrr' : r ≤ r') (x v₁ v₂ : Pos) :
    (∀ t ∈ Ico 0 (r' - r),
      HasDerivWithinAt (fun t' : ℝ =>
        position (Φ (r + t') r (x, v₁)) - position (Φ (r + t') r (x, v₂)))
        (velocity (Φ (r + t) r (x, v₁)) - velocity (Φ (r + t) r (x, v₂))) (Ici t) t) ∧
    (∀ t ∈ Ico 0 (r' - r),
      HasDerivWithinAt (fun t' : ℝ =>
        velocity (Φ (r + t') r (x, v₁)) - velocity (Φ (r + t') r (x, v₂)))
        (rieszField 2 f (r + t) (position (Φ (r + t) r (x, v₁))) -
        rieszField 2 f (r + t) (position (Φ (r + t) r (x, v₂)))) (Ici t) t) := by
  have hcoord : ∀ (t : ℝ) (ht : t ∈ Ico 0 (r' - r)) (z : Phase),
      HasDerivWithinAt (fun t' : ℝ => Φ (r + t') r z)
        (vlasovField 2 f (r + t) (Φ (r + t) r z)) (Ici t) t := by
    intro t ht z
    have ht0 : 0 ≤ t := ht.1
    have htlt : t < r' - r := ht.2
    have hτmem : r + t ∈ softTimeInterval T0 :=
      ⟨by linarith [hr.1, ht0], by linarith [hr'.2, htlt]⟩
    have hτlt : r + t < T0 := by linarith [hr'.2, htlt]
    have hbase := svb_hasDerivWithinAt_Ici_of_profile (T0 := T0) (by linarith [hr.1, ht0]) hτlt
      (hframe.deriv (r + t) hτmem r hr z)
    have hlin : HasDerivWithinAt (fun t' : ℝ => r + t') 1 (Ici t) t := by
      simpa using ((hasDerivAt_id t).const_add r).hasDerivWithinAt
    have hmaps : MapsTo (fun t' : ℝ => r + t') (Ici t) (Ici (r + t)) := by
      intro t' ht'
      have ht'le : t ≤ t' := ht'
      exact show r + t ≤ r + t' by linarith
    have hcomp := hbase.scomp t hlin hmaps
    convert hcomp using 1
    · funext t'; rfl
    · simp [vlasovField, velocity]
  constructor
  · intro t ht
    have h1 := hcoord t ht (x, v₁)
    have h2 := hcoord t ht (x, v₂)
    have hpos1 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h1
    have hpos2 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h2
    have hpos := hpos1.sub hpos2
    convert hpos using 1
    · funext t'; simp [position]
    · simp [vlasovField, velocity]
  · intro t ht
    have h1 := hcoord t ht (x, v₁)
    have h2 := hcoord t ht (x, v₂)
    have hvel1 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h1
    have hvel2 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h2
    have hvel := hvel1.sub hvel2
    convert hvel using 1
    · funext t'; simp [velocity]
    · simp [vlasovField, position, velocity]



lemma svb_phaseDist_same_vel (x₁ x₂ v : Pos) : phaseDist (x₁, v) (x₂, v) = ‖x₁ - x₂‖ := by
  unfold phaseDist phaseNorm phaseNormSq
  have hsub : ((x₁, v) : Phase) - (x₂, v) = (x₁ - x₂, (0 : Pos)) := by
    ext <;> simp
  rw [hsub]
  simp

lemma svb_field_lipschitz_bound {T0 : ℝ} {f : ℝ → Phase → ℝ} (hbase : SoftProfileCoulomb T0 f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ softTimeInterval T0, ∀ x₁ x₂ : Pos,
      ‖rieszField 2 f t x₁ - rieszField 2 f t x₂‖ ≤ L * ‖x₁ - x₂‖ := by
  obtain ⟨L, hL0, hL⟩ := hbase.field_boundedLipschitz.lipschitz
  refine ⟨L, hL0, fun t ht x₁ x₂ => ?_⟩
  have h := hL t ht ((x₁, (0 : Pos)) : Phase) ((x₂, (0 : Pos)) : Phase)
  simpa [kernelRieszField, rieszField, position, svb_phaseDist_same_vel] using h

lemma svb_trajectory_continuousOn
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : SoftVlasovFrameFields T0 f Φ) {r r' : ℝ}
    (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (_hrr' : r ≤ r') (z : Phase) :
    ContinuousOn (fun t : ℝ => Φ (r + t) r z) (Icc 0 (r' - r)) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, by linarith [hr.1, hr.2]⟩
  have hprod : ContinuousOn (fun t : ℝ => Φ (r + t) 0 (Φ 0 r z))
      (Icc 0 (r' - r)) := by
    have h1 : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
        (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
      hframe.contDiffOn.continuousOn
    have h2 : ContinuousOn (fun t : ℝ => ((r + t, Φ 0 r z) : ℝ × Phase))
        (Icc 0 (r' - r)) := by
      refine (continuousOn_const.add continuousOn_id).prodMk continuousOn_const
    refine h1.comp h2 ?_
    intro t ht
    refine ⟨?_, mem_univ _⟩
    refine ⟨?_, ?_⟩
    · linarith [hr.1, ht.1]
    · have htle : t ≤ r' - r := ht.2
      linarith [hr'.2]
  refine hprod.congr ?_
  intro t ht
  have hmem : r + t ∈ softTimeInterval T0 := by
    refine ⟨?_, ?_⟩
    · linarith [hr.1, ht.1]
    · have htle : t ≤ r' - r := ht.2
      linarith [hr'.2]
  exact (hframe.composition (r + t) hmem 0 h0 r hr z).symm

lemma svb_trajectory_diff_continuousOn
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : SoftVlasovFrameFields T0 f Φ) {r r' : ℝ}
    (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (hrr' : r ≤ r') (z₁ z₂ : Phase) :
    ContinuousOn (fun t : ℝ => Φ (r + t) r z₁) (Icc 0 (r' - r)) ∧
    ContinuousOn (fun t : ℝ => Φ (r + t) r z₂) (Icc 0 (r' - r)) :=
  ⟨svb_trajectory_continuousOn hframe hr hr' hrr' z₁,
   svb_trajectory_continuousOn hframe hr hr' hrr' z₂⟩

/-- Short-time velocity Taylor estimate for two Vlasov trajectories starting at
the same position `x` and different velocities. -/
theorem svb_trajectory_position_taylor_forward_aux
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : SoftVlasovFrameFields T0 f Φ) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ softTimeInterval T0, ∀ x₁ x₂ : Pos,
      ‖rieszField 2 f t x₁ - rieszField 2 f t x₂‖ ≤ L * ‖x₁ - x₂‖)
    {r r' : ℝ} (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (hrr' : r ≤ r') (x v₁ v₂ : Pos) (hLs : L * (r' - r) ^ 2 ≤ 1) :
    ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
        (r' - r) • (v₁ - v₂)‖ ≤
      (L / 2) * (r' - r) ^ 3 * ‖v₁ - v₂‖ := by
  set s : ℝ := r' - r with hsdef
  have hs0 : 0 ≤ s := sub_nonneg.mpr hrr'
  set a : ℝ → Pos := fun t =>
    position (Φ (r + t) r (x, v₁)) - position (Φ (r + t) r (x, v₂)) with ha
  set b : ℝ → Pos := fun t =>
    velocity (Φ (r + t) r (x, v₁)) - velocity (Φ (r + t) r (x, v₂)) with hb
  set b' : ℝ → Pos := fun t =>
    rieszField 2 f (r + t) (position (Φ (r + t) r (x, v₁))) -
      rieszField 2 f (r + t) (position (Φ (r + t) r (x, v₂))) with hb'
  have hcont1 := (svb_trajectory_diff_continuousOn hframe hr hr' hrr' (x, v₁) (x, v₂)).1
  have hcont2 := (svb_trajectory_diff_continuousOn hframe hr hr' hrr' (x, v₁) (x, v₂)).2
  have ha_cont : ContinuousOn a (Icc 0 s) :=
    (continuous_fst.comp_continuousOn hcont1).sub (continuous_fst.comp_continuousOn hcont2)
  have hb_cont : ContinuousOn b (Icc 0 s) :=
    (continuous_snd.comp_continuousOn hcont1).sub (continuous_snd.comp_continuousOn hcont2)
  have hder := svb_trajectory_diff_hasDeriv (hframe := hframe) hr hr' hrr' x v₁ v₂
  have ha_deriv : ∀ t ∈ Ico 0 s, HasDerivWithinAt a (b t) (Ici t) t := by
    intro t ht
    have h := hder.1 t (by simpa [hsdef] using ht)
    simpa [ha, hb, position, velocity] using h
  have hb_deriv : ∀ t ∈ Ico 0 s, HasDerivWithinAt b (b' t) (Ici t) t := by
    intro t ht
    have h := hder.2 t (by simpa [hsdef] using ht)
    simpa [hb, hb', position, velocity] using h
  have hb'_bound : ∀ t ∈ Ico 0 s, ‖b' t‖ ≤ L * ‖a t‖ := by
    intro t ht
    have hmem : r + t ∈ softTimeInterval T0 := by
      refine ⟨?_, ?_⟩
      · linarith [hr.1, hs0, ht.1]
      · have htlt : t < s := ht.2
        have h1 : r + t < r' := by linarith
        exact le_of_lt (lt_of_lt_of_le h1 hr'.2)
    have h := hL (r + t) hmem
      (position (Φ (r + t) r (x, v₁))) (position (Φ (r + t) r (x, v₂)))
    simpa [a, b'] using h
  have ha0 : a 0 = 0 := by
    simp [ha, position, hframe.identity r hr]
  have hmain := svb_second_order_approx_right (E := Pos) (s := s) (L := L) hs0 hL0
    ha_cont hb_cont ha_deriv hb_deriv hb'_bound ha0 hLs
  have hmem_s : s ∈ Icc 0 s := ⟨hs0, le_rfl⟩
  have h := hmain s hmem_s
  have hb0 : b 0 = v₁ - v₂ := by
    simp [b, hframe.identity r hr, velocity]
  have hsval : r + s = r' := by simp [hsdef]
  have ha_s : a s = position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) := by
    simp [a, hsval]
  rw [← ha_s, ← hb0]
  exact h



/-- Left derivative at an interior/boundary profile time. -/
lemma svb_hasDerivWithinAt_Iic_of_profile {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {T0 x : ℝ} (hx0 : 0 < x) (hxT : x ≤ T0)
    (h : HasDerivWithinAt f f' (softTimeInterval T0) x) :
    HasDerivWithinAt f f' (Iic x) x := by
  have hsub : Icc 0 x ⊆ softTimeInterval T0 := by
    intro y hy; exact ⟨hy.1, le_trans hy.2 hxT⟩
  have h1 : HasDerivWithinAt f f' (Icc 0 x) x := h.mono hsub
  have hmem : Icc 0 x ∈ nhdsWithin x (Iic x) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Ioi 0, ?_, ?_⟩
    · exact Ioi_mem_nhds hx0
    · intro y hy; exact ⟨le_of_lt hy.1, hy.2⟩
  exact h1.mono_of_mem_nhdsWithin hmem

lemma svb_trajectory_diff_hasDeriv_neg
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : SoftVlasovFrameFields T0 f Φ) {r r' : ℝ}
    (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (_hrr' : r' ≤ r) (x v₁ v₂ : Pos) :
    (∀ t ∈ Ico 0 (r - r'),
      HasDerivWithinAt (fun t' : ℝ =>
        position (Φ (r - t') r (x, v₁)) - position (Φ (r - t') r (x, v₂)))
        (-(velocity (Φ (r - t) r (x, v₁)) - velocity (Φ (r - t) r (x, v₂)))) (Ici t) t) ∧
    (∀ t ∈ Ico 0 (r - r'),
      HasDerivWithinAt (fun t' : ℝ =>
        velocity (Φ (r - t') r (x, v₁)) - velocity (Φ (r - t') r (x, v₂)))
        (-(rieszField 2 f (r - t) (position (Φ (r - t) r (x, v₁))) -
        rieszField 2 f (r - t) (position (Φ (r - t) r (x, v₂))))) (Ici t) t) := by
  have hcoord : ∀ (t : ℝ) (ht : t ∈ Ico 0 (r - r')) (z : Phase),
      HasDerivWithinAt (fun t' : ℝ => Φ (r - t') r z)
        (- vlasovField 2 f (r - t) (Φ (r - t) r z)) (Ici t) t := by
    intro t ht z
    have ht0 : 0 ≤ t := ht.1
    have htlt : t < r - r' := ht.2
    have hτmem : r - t ∈ softTimeInterval T0 :=
      ⟨by linarith [hr'.1, htlt], by linarith [hr.2]⟩
    have hτpos : 0 < r - t := by linarith [hr'.1, htlt]
    have hτle : r - t ≤ T0 := by linarith [hr.2]
    have hleft := svb_hasDerivWithinAt_Iic_of_profile (T0 := T0) hτpos hτle
      (hframe.deriv (r - t) hτmem r hr z)
    have hlin : HasDerivWithinAt (fun t' : ℝ => r - t') (-1) (Ici t) t := by
      have h := (hasDerivAt_id t).const_sub r
      simpa using h.hasDerivWithinAt
    have hmaps : MapsTo (fun t' : ℝ => r - t') (Ici t) (Iic (r - t)) := by
      intro t' ht'
      have ht'le : t ≤ t' := ht'
      exact show r - t' ≤ r - t by linarith
    have hcomp := hleft.scomp t hlin hmaps
    convert hcomp using 1
    · funext t'; rfl
    · simp
  constructor
  · intro t ht
    have h1 := hcoord t ht (x, v₁)
    have h2 := hcoord t ht (x, v₂)
    have hpos1 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h1
    have hpos2 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h2
    have hpos := hpos1.sub hpos2
    convert hpos using 1
    · funext t'; simp [position]
    · simp [vlasovField, position, velocity]
      abel
  · intro t ht
    have h1 := hcoord t ht (x, v₁)
    have h2 := hcoord t ht (x, v₂)
    have hvel1 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h1
    have hvel2 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h2
    have hvel := hvel1.sub hvel2
    convert hvel using 1
    · funext t'; simp [velocity]
    · simp [vlasovField, position, velocity]
      abel

lemma svb_trajectory_continuousOn_neg
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : SoftVlasovFrameFields T0 f Φ) {r r' : ℝ}
    (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (_hrr' : r' ≤ r) (z : Phase) :
    ContinuousOn (fun t : ℝ => Φ (r - t) r z) (Icc 0 (r - r')) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, by linarith [hr.1, hr.2]⟩
  have hprod : ContinuousOn (fun t : ℝ => Φ (r - t) 0 (Φ 0 r z))
      (Icc 0 (r - r')) := by
    have h1 : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
        (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
      hframe.contDiffOn.continuousOn
    have h2 : ContinuousOn (fun t : ℝ => ((r - t, Φ 0 r z) : ℝ × Phase))
        (Icc 0 (r - r')) := by
      refine (continuousOn_const.sub continuousOn_id).prodMk continuousOn_const
    refine h1.comp h2 ?_
    intro t ht
    have htle : t ≤ r - r' := ht.2
    have ht0 : 0 ≤ t := ht.1
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · linarith [hr'.1, htle]
    · linarith [hr.2, ht0]
  refine hprod.congr ?_
  intro t ht
  have htle : t ≤ r - r' := ht.2
  have ht0 : 0 ≤ t := ht.1
  have hmem : r - t ∈ softTimeInterval T0 :=
    ⟨by linarith [hr'.1, htle], by linarith [hr.2, ht0]⟩
  exact (hframe.composition (r - t) hmem 0 h0 r hr z).symm

theorem svb_trajectory_position_taylor_backward_aux
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : SoftVlasovFrameFields T0 f Φ) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ softTimeInterval T0, ∀ x₁ x₂ : Pos,
      ‖rieszField 2 f t x₁ - rieszField 2 f t x₂‖ ≤ L * ‖x₁ - x₂‖)
    {r r' : ℝ} (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (hrr' : r' ≤ r) (x v₁ v₂ : Pos) (hLs : L * (r - r') ^ 2 ≤ 1) :
    ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
        (r' - r) • (v₁ - v₂)‖ ≤
      (L / 2) * (r - r') ^ 3 * ‖v₁ - v₂‖ := by
  set s : ℝ := r - r' with hsdef
  have hs0 : 0 ≤ s := sub_nonneg.mpr hrr'
  set a : ℝ → Pos := fun t =>
    position (Φ (r - t) r (x, v₁)) - position (Φ (r - t) r (x, v₂)) with ha
  set b : ℝ → Pos := fun t =>
    -(velocity (Φ (r - t) r (x, v₁)) - velocity (Φ (r - t) r (x, v₂))) with hb
  set b' : ℝ → Pos := fun t =>
    rieszField 2 f (r - t) (position (Φ (r - t) r (x, v₁))) -
      rieszField 2 f (r - t) (position (Φ (r - t) r (x, v₂))) with hb'
  have hcont1 := svb_trajectory_continuousOn_neg hframe hr hr' hrr' (x, v₁)
  have hcont2 := svb_trajectory_continuousOn_neg hframe hr hr' hrr' (x, v₂)
  have ha_cont : ContinuousOn a (Icc 0 s) :=
    (continuous_fst.comp_continuousOn hcont1).sub (continuous_fst.comp_continuousOn hcont2)
  have hb_cont : ContinuousOn b (Icc 0 s) :=
    ((continuous_snd.comp_continuousOn hcont1).sub
      (continuous_snd.comp_continuousOn hcont2)).neg
  have hder := svb_trajectory_diff_hasDeriv_neg (hframe := hframe) hr hr' hrr' x v₁ v₂
  have ha_deriv : ∀ t ∈ Ico 0 s, HasDerivWithinAt a (b t) (Ici t) t := by
    intro t ht
    have h := hder.1 t (by simpa [hsdef] using ht)
    convert h using 1
  have hb_deriv : ∀ t ∈ Ico 0 s, HasDerivWithinAt b (b' t) (Ici t) t := by
    intro t ht
    have h := hder.2 t (by simpa [hsdef] using ht)
    have hneg := h.neg
    convert hneg using 1
    simp [hb', position]
  have hb'_bound : ∀ t ∈ Ico 0 s, ‖b' t‖ ≤ L * ‖a t‖ := by
    intro t ht
    have hmem : r - t ∈ softTimeInterval T0 := by
      refine ⟨?_, ?_⟩
      · have htlt : t < s := ht.2
        linarith [hr'.1, htlt]
      · have ht0 : 0 ≤ t := ht.1
        linarith [hr.2, ht0]
    have h := hL (r - t) hmem
      (position (Φ (r - t) r (x, v₁))) (position (Φ (r - t) r (x, v₂)))
    simpa [a, b'] using h
  have ha0 : a 0 = 0 := by
    simp [ha, position, hframe.identity r hr]
  have hmain := svb_second_order_approx_right (E := Pos) (s := s) (L := L) hs0 hL0
    ha_cont hb_cont ha_deriv hb_deriv hb'_bound ha0 hLs
  have hmem_s : s ∈ Icc 0 s := ⟨hs0, le_rfl⟩
  have h := hmain s hmem_s
  have hb0 : b 0 = -(v₁ - v₂) := by
    simp [b, velocity, hframe.identity r hr]
  have hsval : r - s = r' := by simp [hsdef]
  have ha_s : a s = position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) := by
    simp [a, hsval]
  rw [← ha_s]
  have hgoal : a s - (r' - r) • (v₁ - v₂) = a s - s • b 0 := by
    have hsr : r' - r = -s := by simp [hsdef]
    rw [hsr, neg_smul, hb0, smul_neg, sub_neg_eq_add]
  rw [hgoal]
  have hb0norm : ‖b 0‖ = ‖v₁ - v₂‖ := by rw [hb0, norm_neg]
  rw [← hb0norm]
  exact h




theorem svb_trajectory_position_taylor
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖ := by
  obtain ⟨L, hL0, hL⟩ := svb_field_lipschitz_bound hbase
  refine ⟨L, hL0, fun r hr r' hr' hLr x v₁ v₂ => ?_⟩
  rcases le_total r r' with hrr | hrr
  · have habs : |r' - r| = r' - r := abs_of_nonneg (sub_nonneg.mpr hrr)
    have h := svb_trajectory_position_taylor_forward_aux hframe L hL0 hL hr hr' hrr x v₁ v₂
      (by simpa [habs] using hLr)
    simpa [habs] using h
  · have habs : |r' - r| = r - r' := by
      rw [abs_of_nonpos (sub_nonpos.mpr hrr)]; ring
    have h := svb_trajectory_position_taylor_backward_aux hframe L hL0 hL hr hr' hrr x v₁ v₂
      (by simpa [habs] using hLr)
    simpa [habs] using h

lemma svb_volume_preimage_closedBall_le
    {F : Pos → Pos} {s L a : ℝ} {y : Pos}
    (hs : s ≠ 0) (ha : 0 ≤ a) (_hL : 0 ≤ L) (hLs : L * |s| ^ 2 ≤ 1)
    (hF : ∀ v₁ v₂ : Pos,
      ‖F v₁ - F v₂ - s • (v₁ - v₂)‖ ≤ (L / 2) * |s| ^ 3 * ‖v₁ - v₂‖) :
    (volume : Measure Pos) {v : Pos | ‖F v - y‖ ≤ a} ≤
      ENNReal.ofReal ((4 * a / |s|) ^ (3 : ℕ)) *
        (volume : Measure Pos) (Metric.ball (0 : Pos) 1) := by
  classical
  set S : Set Pos := {v : Pos | ‖F v - y‖ ≤ a} with hS
  have hsabs : 0 < |s| := abs_pos.mpr hs
  have hR0 : 0 ≤ 4 * a / |s| := by positivity
  by_cases hne : S.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    have hsub : S ⊆ Metric.closedBall v₀ (4 * a / |s|) := by
      intro v hv
      have hv0 : ‖F v - y‖ ≤ a := hv
      have hv0' : ‖F v₀ - y‖ ≤ a := hv₀
      have hdist : ‖F v - F v₀‖ ≤ 2 * a := by
        calc ‖F v - F v₀‖ = ‖(F v - y) - (F v₀ - y)‖ := by congr 1; abel
          _ ≤ ‖F v - y‖ + ‖F v₀ - y‖ := norm_sub_le _ _
          _ ≤ a + a := add_le_add hv0 hv0'
          _ = 2 * a := by ring
      have hc_le : (L / 2) * |s| ^ 3 ≤ |s| / 2 := by
        have hEq : (L / 2) * |s| ^ 3 = (L * |s| ^ 2) * |s| / 2 := by ring
        rw [hEq]
        nlinarith [abs_nonneg s]
      have hineq : |s| * ‖v - v₀‖ ≤ (|s| / 2) * ‖v - v₀‖ + 2 * a := by
        calc |s| * ‖v - v₀‖ = ‖s • (v - v₀)‖ := by
              rw [norm_smul, Real.norm_eq_abs]
          _ = ‖(F v - F v₀) - (F v - F v₀ - s • (v - v₀))‖ := by congr 1; abel
          _ ≤ ‖F v - F v₀‖ + ‖F v - F v₀ - s • (v - v₀)‖ := norm_sub_le _ _
          _ ≤ 2 * a + (L / 2) * |s| ^ 3 * ‖v - v₀‖ := add_le_add hdist (hF v v₀)
          _ ≤ 2 * a + (|s| / 2) * ‖v - v₀‖ := by gcongr
          _ = (|s| / 2) * ‖v - v₀‖ + 2 * a := by ring
      have hnv : ‖v - v₀‖ ≤ 4 * a / |s| := by
        rw [le_div_iff₀ hsabs]
        nlinarith [abs_nonneg s]
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hnv
    calc (volume : Measure Pos) S
        ≤ (volume : Measure Pos) (Metric.closedBall v₀ (4 * a / |s|)) := measure_mono hsub
      _ = ENNReal.ofReal ((4 * a / |s|) ^ Module.finrank ℝ Pos) *
            (volume : Measure Pos) (Metric.ball (0 : Pos) 1) :=
          Measure.addHaar_closedBall (volume : Measure Pos) v₀ hR0
      _ = ENNReal.ofReal ((4 * a / |s|) ^ (3 : ℕ)) *
            (volume : Measure Pos) (Metric.ball (0 : Pos) 1) := by
          rw [finrank_euclideanSpace_fin]
  · have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hempty, measure_empty]
    exact zero_le

/-- Continuity of a time slice of the Vlasov frame. -/
lemma svb_flow_space_continuous
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : SoftVlasovFrameFields T0 f Φ) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Continuous (fun z : Phase => Φ t 0 z) := by
  have hc : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
    hframe.contDiffOn.continuousOn
  have hmaps : MapsTo (fun z : Phase => ((t, z) : ℝ × Phase)) univ
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
    fun z _ => ⟨ht, mem_univ _⟩
  exact continuousOn_univ.mp (hc.comp (continuous_const.prodMk continuous_id).continuousOn hmaps)

lemma svb_flow_space_continuous_backward
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : SoftVlasovFrameFields T0 f Φ) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Continuous (fun z : Phase => Φ 0 t z) := by
  have hc : ContinuousOn (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
    hframe.contDiffOn_backward.continuousOn
  have hmaps : MapsTo (fun z : Phase => ((t, z) : ℝ × Phase)) univ
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
    fun z _ => ⟨ht, mem_univ _⟩
  exact continuousOn_univ.mp (hc.comp (continuous_const.prodMk continuous_id).continuousOn hmaps)

lemma svb_flow_two_time_continuous
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : SoftVlasovFrameFields T0 f Φ) {r r' : ℝ}
    (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0) :
    Continuous (fun z : Phase => Φ r' r z) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, by linarith [hr.1, hr.2]⟩
  have hfun : (fun z : Phase => Φ r' r z) = fun z => Φ r' 0 (Φ 0 r z) := by
    funext z
    exact (hframe.composition r' hr' 0 h0 r hr z).symm
  rw [hfun]
  exact (svb_flow_space_continuous hframe hr').comp (svb_flow_space_continuous_backward hframe hr)

/-- Volume of the two-time visit set, with fibre bound from the short-time Taylor estimate. -/
theorem svb_volume_visit_set_le
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : SoftVlasovFrameFields T0 f Φ)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖)
    {r r' : ℝ} (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (hrr : r ≠ r') (hLs : L * |r' - r| ^ 2 ≤ 1)
    {a : ℝ} (ha : 0 < a) (z' : Phase) :
    let x₀ := position (Φ r 0 z')
    let x₁ := position (Φ r' 0 z')
    (volume : Measure Phase) {w : Phase |
        ‖position w - x₀‖ ≤ a ∧
        ‖position (Φ r' r w) - x₁‖ ≤ a} ≤
      ENNReal.ofReal (64 * ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal ^ 2 *
        (a ^ 6 / |r' - r| ^ 3)) := by
  intro x₀ x₁
  set s : ℝ := r' - r with hsdef
  have hs : s ≠ 0 := by
    intro h0; apply hrr; linarith
  have hsabs : 0 < |s| := abs_pos.mpr hs
  have hcont : Continuous (fun w : Phase => Φ r' r w) :=
    svb_flow_two_time_continuous hframe hr hr'
  set B : Set Phase := {w : Phase |
      ‖position w - x₀‖ ≤ a ∧ ‖position (Φ r' r w) - x₁‖ ≤ a} with hB
  have hmeas1 : Measurable (fun w : Phase => ‖position w - x₀‖) :=
    (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
  have hmeas2 : Measurable (fun w : Phase => ‖position (Φ r' r w) - x₁‖) :=
    (continuous_norm.comp ((continuous_fst.comp hcont).sub continuous_const)).measurable
  have hBmeas : MeasurableSet B :=
    (hmeas1 (measurableSet_Iic)).inter (hmeas2 (measurableSet_Iic))
  -- volume of B as an integral over x of its v-sections
  have hvolB : (volume : Measure Phase) B =
      ∫⁻ x : Pos, (volume : Measure Pos) (Prod.mk x ⁻¹' B) ∂(volume : Measure Pos) := by
    rw [show (volume : Measure Phase) =
      (volume : Measure Pos).prod (volume : Measure Pos) from rfl]
    exact Measure.prod_apply hBmeas
  set V : ℝ := ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal with hVdef
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hUfin : (volume : Measure Pos) (Metric.ball (0 : Pos) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hUeq : ENNReal.ofReal V = (volume : Measure Pos) (Metric.ball (0 : Pos) 1) := by
    rw [hVdef, ENNReal.ofReal_toReal hUfin]
  set Vb : ℝ≥0∞ :=
    ENNReal.ofReal ((4 * a / |r' - r|) ^ (3 : ℕ)) *
      (volume : Measure Pos) (Metric.ball (0 : Pos) 1) with hVb
  have hsec : ∀ x : Pos,
      (volume : Measure Pos) (Prod.mk x ⁻¹' B) ≤
        (Metric.closedBall x₀ a).indicator (fun _ => Vb) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall x₀ a
    · rw [Set.indicator_of_mem hx]
      have hsub : Prod.mk x ⁻¹' B ⊆
          {v : Pos | ‖position (Φ r' r (x, v)) - x₁‖ ≤ a} := by
        intro v hv
        exact hv.2
      refine (measure_mono hsub).trans ?_
      have hF : ∀ v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖ :=
        fun v₁ v₂ => hTaylor r hr r' hr' hLs x v₁ v₂
      have h := svb_volume_preimage_closedBall_le (F := fun v : Pos => position (Φ r' r (x, v)))
        (s := r' - r) (L := L) (a := a) (y := x₁)
        (by simpa [hsdef] using hs) ha.le hL0 (by simpa using hLs) hF
      simpa [Vb, hsdef] using h
    · rw [Set.indicator_of_notMem hx]
      have hempty : Prod.mk x ⁻¹' B = ∅ := by
        ext v
        simp only [hB, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hcond _
        apply hx
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hcond
      rw [hempty, measure_empty]
  have hmono : ∫⁻ x : Pos, (volume : Measure Pos) (Prod.mk x ⁻¹' B) ∂(volume : Measure Pos) ≤
      ∫⁻ x : Pos, (Metric.closedBall x₀ a).indicator (fun _ => Vb) x ∂(volume : Measure Pos) :=
    lintegral_mono hsec
  have hind : ∫⁻ x : Pos, (Metric.closedBall x₀ a).indicator (fun _ => Vb) x
        ∂(volume : Measure Pos) = Vb * (volume : Measure Pos) (Metric.closedBall x₀ a) :=
    lintegral_indicator_const (measurableSet_closedBall) Vb
  have hcl : (volume : Measure Pos) (Metric.closedBall x₀ a) =
      ENNReal.ofReal (a ^ (3 : ℕ)) * (volume : Measure Pos) (Metric.ball (0 : Pos) 1) := by
    have h := Measure.addHaar_closedBall (volume : Measure Pos) x₀ ha.le
    rw [finrank_euclideanSpace_fin] at h
    exact h
  have hfinal : (volume : Measure Phase) B ≤
      ENNReal.ofReal (64 * V ^ 2 * (a ^ 6 / |r' - r| ^ 3)) := by
    calc (volume : Measure Phase) B
        = ∫⁻ x : Pos, (volume : Measure Pos) (Prod.mk x ⁻¹' B) ∂(volume : Measure Pos) := hvolB
      _ ≤ ∫⁻ x : Pos, (Metric.closedBall x₀ a).indicator (fun _ => Vb) x
            ∂(volume : Measure Pos) := hmono
      _ = Vb * (volume : Measure Pos) (Metric.closedBall x₀ a) := hind
      _ = (ENNReal.ofReal ((4 * a / |r' - r|) ^ (3 : ℕ)) *
            (volume : Measure Pos) (Metric.ball (0 : Pos) 1)) *
          (ENNReal.ofReal (a ^ (3 : ℕ)) *
            (volume : Measure Pos) (Metric.ball (0 : Pos) 1)) := by rw [hcl]
      _ = ENNReal.ofReal ((4 * a / |r' - r|) ^ (3 : ℕ)) * ENNReal.ofReal V *
          (ENNReal.ofReal (a ^ (3 : ℕ)) * ENNReal.ofReal V) := by rw [hUeq]
      _ = ENNReal.ofReal (((4 * a / |r' - r|) ^ (3 : ℕ) * V) *
            (a ^ (3 : ℕ) * V)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (64 * V ^ 2 * (a ^ 6 / |r' - r| ^ 3)) := by
          congr 1
          have hne : |r' - r| ≠ 0 := by simpa [hsdef] using hsabs.ne'
          field_simp
          ring
  exact hfinal

/-- Uniform pointwise bound on the density `f_t`. -/
lemma svb_density_value_bound_of_baseProfile
    {T0 : ℝ} {f : ℝ → Phase → ℝ} (hbase : SoftProfileCoulomb T0 f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ softTimeInterval T0, ∀ z : Phase, f t z ≤ M := by
  obtain ⟨C, hC0, hC⟩ := soft_value_bound_six hbase.regularity
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have h := hC t ht z
  have hpos : 0 < f t z := SoftProfileCoulomb.positive_at hbase ht z
  rw [Real.norm_eq_abs, abs_of_pos hpos] at h
  have hbase1 : (1 : ℝ) ≤ 1 + phaseNormSq z := by linarith [phaseNormSq_nonneg z]
  have hrp : (1 + phaseNormSq z) ^ (-6 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase1 (by norm_num)
  exact h.trans (mul_le_of_le_one_right hC0 hrp)

/-- The two-time visit set as a preimage under the time-`r` characteristic. -/
lemma svb_vlasov_visit_preimage
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : SoftVlasovFrameFields T0 f Φ)
    {r r' : ℝ} (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (a : ℝ) (z' : Phase) :
    vlasovMeasure f 0 {z : Phase |
        ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
        ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} =
      vlasovMeasure f r {w : Phase |
        ‖position w - position (Φ r 0 z')‖ ≤ a ∧
        ‖position (Φ r' r w) - position (Φ r' 0 z')‖ ≤ a} := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := by
    refine ⟨le_rfl, ?_⟩; linarith [hr.1, hr.2]
  have hcont : Continuous (fun w : Phase => Φ r' r w) :=
    svb_flow_two_time_continuous hframe hr hr'
  set B : Set Phase := {w : Phase |
      ‖position w - position (Φ r 0 z')‖ ≤ a ∧
      ‖position (Φ r' r w) - position (Φ r' 0 z')‖ ≤ a} with hB
  have hmeas1 : Measurable (fun w : Phase => ‖position w - position (Φ r 0 z')‖) :=
    (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
  have hmeas2 : Measurable (fun w : Phase => ‖position (Φ r' r w) - position (Φ r' 0 z')‖) :=
    (continuous_norm.comp ((continuous_fst.comp hcont).sub continuous_const)).measurable
  have hBmeas : MeasurableSet B :=
    (hmeas1 (measurableSet_Iic)).inter (hmeas2 (measurableSet_Iic))
  have hpre : {z : Phase |
        ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
        ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} = (Φ r 0) ⁻¹' B := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, hB]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [hframe.composition r' hr' r hr 0 h0 z]
      exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [← hframe.composition r' hr' r hr 0 h0 z]
      exact h2
  rw [hpre]
  exact (hframe.pushes_measure r hr).measure_preimage hBmeas.nullMeasurableSet

/-- One-time spatial mass bound: the visit probability at a single time is `O(a³)`. -/
theorem svb_visit_bound_one_time
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ softTimeInterval T0, ∀ a : ℝ, 0 < a → ∀ z' : Phase,
        vlasovMeasure f 0 {z : Phase |
            ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a} ≤
          ENNReal.ofReal (C * a ^ 3) := by
  obtain ⟨R, hR0, hR⟩ := soft_exists_spatialDensity_bound hbase
  have hUfin : (volume : Measure Pos) (Metric.ball (0 : Pos) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  set V : ℝ := ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hUeq : ENNReal.ofReal V = (volume : Measure Pos) (Metric.ball (0 : Pos) 1) := by
    rw [hV, ENNReal.ofReal_toReal hUfin]
  refine ⟨R * V, mul_nonneg hR0 hV0, fun r hr a ha z' => ?_⟩
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := by
    refine ⟨le_rfl, ?_⟩; linarith [hr.1, hr.2]
  set x₀ : Pos := position (Φ r 0 z') with hx₀
  set A : Set Phase := {w : Phase | ‖position w - x₀‖ ≤ a} with hA
  have hAmeas : MeasurableSet A :=
    ((continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
      measurableSet_Iic)
  have hpush : vlasovMeasure f 0 {z : Phase |
        ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a} = vlasovMeasure f r A := by
    have hpre : {z : Phase | ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a} =
        (Φ r 0) ⁻¹' A := by
      ext z; simp [A, x₀]
    rw [hpre]
    exact (hframe.pushes_measure r hr).measure_preimage hAmeas.nullMeasurableSet
  rw [hpush]
  have hfmeas : Measurable (fun w : Phase => ENNReal.ofReal (f r w)) :=
    (hbase.regularity.slice_contDiff r hr).continuous.measurable.ennreal_ofReal
  have hprod : ∫⁻ w : Phase, A.indicator (fun w => ENNReal.ofReal (f r w)) w
        ∂(volume : Measure Phase) =
      ∫⁻ x : Pos, ∫⁻ v : Pos, A.indicator (fun w => ENNReal.ofReal (f r w)) (x, v)
        ∂(volume : Measure Pos) ∂(volume : Measure Pos) := by
    rw [show (volume : Measure Phase) =
      (volume : Measure Pos).prod (volume : Measure Pos) from rfl]
    exact lintegral_prod _ (hfmeas.indicator hAmeas).aemeasurable
  have hsec_le : ∀ x : Pos,
      (∫⁻ v : Pos, A.indicator (fun w => ENNReal.ofReal (f r w)) (x, v)
        ∂(volume : Measure Pos)) ≤
        (Metric.closedBall x₀ a).indicator (fun _ => ENNReal.ofReal R) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall x₀ a
    · rw [Set.indicator_of_mem hx]
      have hval : ∀ v : Pos,
          A.indicator (fun w : Phase => ENNReal.ofReal (f r w)) (x, v) =
            ENNReal.ofReal (f r (x, v)) := by
        intro v
        rw [Set.indicator_of_mem]
        have hnorm : ‖x - x₀‖ ≤ a := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hx; exact hx
        simpa [A, position] using hnorm
      simp_rw [hval]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hbase.classical.spatialDensity_integrable r hr x)
        (Filter.Eventually.of_forall fun v => (SoftProfileCoulomb.positive_at hbase hr (x, v)).le)]
      have hnonneg : 0 ≤ spatialDensity f r x :=
        integral_nonneg fun v => (SoftProfileCoulomb.positive_at hbase hr (x, v)).le
      refine ENNReal.ofReal_le_ofReal ?_
      exact (le_abs_self _).trans (hR r hr x)
    · rw [Set.indicator_of_notMem hx]
      have hval : ∀ v : Pos,
          A.indicator (fun w : Phase => ENNReal.ofReal (f r w)) (x, v) = 0 := by
        intro v
        rw [Set.indicator_of_notMem]
        intro hmem
        apply hx
        rw [Metric.mem_closedBall, dist_eq_norm]
        simpa [A, position] using hmem
      simp_rw [hval]
      simp
  have hcalc : vlasovMeasure f r A ≤
      ENNReal.ofReal ((R * V) * a ^ 3) := by
    calc vlasovMeasure f r A
        = ∫⁻ w in A, ENNReal.ofReal (f r w) ∂(volume : Measure Phase) := by
          rw [vlasovMeasure, withDensity_apply _ hAmeas]
      _ = ∫⁻ w : Phase, A.indicator (fun w => ENNReal.ofReal (f r w)) w
            ∂(volume : Measure Phase) := (lintegral_indicator hAmeas _).symm
      _ = ∫⁻ x : Pos, ∫⁻ v : Pos, A.indicator (fun w => ENNReal.ofReal (f r w)) (x, v)
            ∂(volume : Measure Pos) ∂(volume : Measure Pos) := hprod
      _ ≤ ∫⁻ x : Pos, (Metric.closedBall x₀ a).indicator (fun _ => ENNReal.ofReal R) x
            ∂(volume : Measure Pos) := lintegral_mono hsec_le
      _ = ENNReal.ofReal R * (volume : Measure Pos) (Metric.closedBall x₀ a) :=
          lintegral_indicator_const (measurableSet_closedBall) _
      _ = ENNReal.ofReal R * (ENNReal.ofReal (a ^ 3) *
            (volume : Measure Pos) (Metric.ball (0 : Pos) 1)) := by
          rw [Measure.addHaar_closedBall (volume : Measure Pos) x₀ ha.le,
            finrank_euclideanSpace_fin]
      _ = ENNReal.ofReal R * (ENNReal.ofReal (a ^ 3) * ENNReal.ofReal V) := by
          rw [hUeq]
      _ = ENNReal.ofReal ((R * V) * a ^ 3) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hR0]
          congr 1; ring
  exact hcalc

/-- Short-time two-time visit bound `O(a^6 / |r-r'|^3)` from the Taylor estimate. -/
theorem svb_visit_bound_ratio_of_taylor
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        r ≠ r' → L * |r' - r| ^ 2 ≤ 1 →
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ z' : Phase,
          vlasovMeasure f 0 {z : Phase |
              ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
              ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} ≤
            ENNReal.ofReal (C * (a ^ 6 / |r' - r| ^ 3)) := by
  obtain ⟨M, hM0, hM⟩ := svb_density_value_bound_of_baseProfile hbase
  have hUfin : (volume : Measure Pos) (Metric.ball (0 : Pos) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  set V : ℝ := ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨M * (64 * V ^ 2), mul_nonneg hM0 (by positivity), fun r hr r' hr' hrr hLs a ha ha1 z' => ?_⟩
  rw [svb_vlasov_visit_preimage hframe hr hr' a z']
  set x₀ : Pos := position (Φ r 0 z')
  set x₁ : Pos := position (Φ r' 0 z')
  set B : Set Phase := {w : Phase |
      ‖position w - x₀‖ ≤ a ∧ ‖position (Φ r' r w) - x₁‖ ≤ a} with hB
  change vlasovMeasure f r B ≤
    ENNReal.ofReal (M * (64 * V ^ 2) * (a ^ 6 / |r' - r| ^ 3))
  have hcont : Continuous (fun w : Phase => Φ r' r w) :=
    svb_flow_two_time_continuous hframe hr hr'
  have hmeas1 : Measurable (fun w : Phase => ‖position w - x₀‖) :=
    (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
  have hmeas2 : Measurable (fun w : Phase => ‖position (Φ r' r w) - x₁‖) :=
    (continuous_norm.comp ((continuous_fst.comp hcont).sub continuous_const)).measurable
  have hBmeas : MeasurableSet B :=
    (hmeas1 (measurableSet_Iic)).inter (hmeas2 (measurableSet_Iic))
  have hvol := svb_volume_visit_set_le (hframe := hframe) (L := L) hL0 hTaylor hr hr' hrr hLs ha z'
  have hvol' : (volume : Measure Phase) B ≤
      ENNReal.ofReal (64 * V ^ 2 * (a ^ 6 / |r' - r| ^ 3)) := by
    simpa only [B, hB, x₀, x₁, hV] using hvol
  calc vlasovMeasure f r B
      = ∫⁻ w in B, ENNReal.ofReal (f r w) ∂(volume : Measure Phase) := by
        rw [vlasovMeasure, withDensity_apply _ hBmeas]
    _ ≤ ∫⁻ w in B, ENNReal.ofReal M ∂(volume : Measure Phase) :=
        lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hM r hr w)
    _ = ENNReal.ofReal M * (volume : Measure Phase) B := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (64 * V ^ 2 * (a ^ 6 / |r' - r| ^ 3)) :=
        mul_le_mul_of_nonneg_left hvol' zero_le
    _ = ENNReal.ofReal (M * (64 * V ^ 2) * (a ^ 6 / |r' - r| ^ 3)) := by
        rw [← ENNReal.ofReal_mul hM0]
        congr 1
        ring

/-- Short-time visit estimate in the `visitBound` form of `ShellVisitsAux`:
uniform constant `C`, threshold `u₀ > 0`, and for `|r' - r| ≤ u₀` the bound
`C * visitBound a |r' - r|` (namely `C a³` if `u ≤ a`, `C a⁶/u³` if `u ≥ a`,
and `C a³` at `u = 0`). -/
theorem svb_visit_bound_short_visitBound
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        |r' - r| ≤ u₀ →
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ z' : Phase,
          vlasovMeasure f 0 {z : Phase |
              ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
              ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} ≤
            ENNReal.ofReal (C * visitBound a |r' - r|) := by
  obtain ⟨L, hL0, hTaylor⟩ := svb_trajectory_position_taylor hbase hframe
  obtain ⟨C1, hC10, hC1⟩ := svb_visit_bound_one_time hbase hframe
  obtain ⟨C2, hC20, hC2⟩ := svb_visit_bound_ratio_of_taylor hbase hframe L hL0 hTaylor
  set C : ℝ := max C1 C2 with hCdef
  have hC0 : 0 ≤ C := le_trans hC10 (le_max_left _ _)
  have hC1le : C1 ≤ C := le_max_left _ _
  have hC2le : C2 ≤ C := le_max_right _ _
  refine ⟨C, hC0, (L + 1)⁻¹, by positivity, ?_, ?_⟩
  · rw [inv_le_one₀ (by linarith [hL0])]
    linarith
  intro r hr r' hr' hshort a ha ha1 z'
  set u : ℝ := |r' - r| with hu
  have hu0 : 0 ≤ u := abs_nonneg _
  have hLs : L * u ^ 2 ≤ 1 := by
    have hu_le : u ≤ (L + 1)⁻¹ := hshort
    have hsq : u ^ 2 ≤ ((L + 1)⁻¹) ^ 2 := by
      simpa using pow_le_pow_left₀ hu0 hu_le (2 : ℕ)
    have hLmul : L * u ^ 2 ≤ L * ((L + 1)⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hL0
    have hEq : L * ((L + 1)⁻¹) ^ 2 = L / (L + 1) ^ 2 := by
      rw [inv_pow, div_eq_mul_inv]
    have hle : L / (L + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg L, hL0]
    exact hLmul.trans (hEq ▸ hle)
  have hcube_set : {z : Phase |
        ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
        ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} ⊆
      {z : Phase | ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a} :=
    fun z hz => hz.1
  have hcube : vlasovMeasure f 0 {z : Phase |
        ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
        ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} ≤
      ENNReal.ofReal (C * a ^ 3) := by
    calc vlasovMeasure f 0 {z : Phase |
          ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
          ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a}
        ≤ vlasovMeasure f 0 {z : Phase |
            ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a} := measure_mono hcube_set
      _ ≤ ENNReal.ofReal (C1 * a ^ 3) := hC1 r hr a ha z'
      _ ≤ ENNReal.ofReal (C * a ^ 3) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_right hC1le (by positivity)
  by_cases hu0eq : u = 0
  · rw [hu0eq, visitBound_zero]
    exact hcube
  · rw [visitBound_of_ne hu0eq]
    have hrr : r ≠ r' := by
      intro h; apply hu0eq; simp [hu, h]
    have hratio : vlasovMeasure f 0 {z : Phase |
          ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
          ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} ≤
        ENNReal.ofReal (C * (a ^ 6 / u ^ 3)) := by
      calc vlasovMeasure f 0 {z : Phase |
            ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
            ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a}
          ≤ ENNReal.ofReal (C2 * (a ^ 6 / |r' - r| ^ 3)) :=
            hC2 r hr r' hr' hrr (by simpa [hu] using hLs) a ha ha1 z'
        _ ≤ ENNReal.ofReal (C * (a ^ 6 / u ^ 3)) := by
            apply ENNReal.ofReal_le_ofReal
            exact mul_le_mul_of_nonneg_right hC2le (by positivity)
    rw [mul_min_of_nonneg _ _ hC0]
    rw [ENNReal.ofReal_min]
    exact le_min hcube hratio

/-- Pair-law short-time visit bound under `μ₀ ⊗ μ₀`, in `visitBound` form. -/
theorem svb_visit_bound_pair_short_visitBound
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        |r' - r| ≤ u₀ →
        ∀ a : ℝ, 0 < a → a ≤ 1 →
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) {p : Phase × Phase |
              ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖ ≤ a ∧
              ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖ ≤ a} ≤
            ENNReal.ofReal (C * visitBound a |r' - r|) := by
  obtain ⟨C, hC0, u₀, hu₀pos, hu₀le1, hshort⟩ := svb_visit_bound_short_visitBound hbase hframe
  refine ⟨C, hC0, u₀, hu₀pos, hu₀le1, fun r hr r' hr' hsmall a ha ha1 => ?_⟩
  have : IsProbabilityMeasure (vlasovMeasure f 0) :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase (le_trans hr.1 hr.2)
  set P : Set (Phase × Phase) := {p : Phase × Phase |
      ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖ ≤ a ∧
      ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖ ≤ a} with hP
  have hcont_r : Continuous (fun z : Phase => Φ r 0 z) := svb_flow_space_continuous hframe hr
  have hcont_r' : Continuous (fun z : Phase => Φ r' 0 z) := svb_flow_space_continuous hframe hr'
  have hm1 : Measurable (fun p : Phase × Phase =>
      ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖) :=
    (continuous_norm.comp
      (((continuous_fst.comp hcont_r).comp continuous_fst).sub
        ((continuous_fst.comp hcont_r).comp continuous_snd))).measurable
  have hm2 : Measurable (fun p : Phase × Phase =>
      ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖) :=
    (continuous_norm.comp
      (((continuous_fst.comp hcont_r').comp continuous_fst).sub
        ((continuous_fst.comp hcont_r').comp continuous_snd))).measurable
  have hPmeas : MeasurableSet P :=
    (hm1 measurableSet_Iic).inter (hm2 measurableSet_Iic)
  have hsec : ∀ x : Phase,
      (vlasovMeasure f 0) (Prod.mk x ⁻¹' P) ≤ ENNReal.ofReal (C * visitBound a |r' - r|) := by
    intro x
    have hset : Prod.mk x ⁻¹' P = {y : Phase |
        ‖position (Φ r 0 y) - position (Φ r 0 x)‖ ≤ a ∧
        ‖position (Φ r' 0 y) - position (Φ r' 0 x)‖ ≤ a} := by
      ext y
      simp only [hP, mem_preimage, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩
    rw [hset]
    exact hshort r hr r' hr' hsmall a ha ha1 x
  calc ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) P
      = ∫⁻ x : Phase, (vlasovMeasure f 0) (Prod.mk x ⁻¹' P) ∂(vlasovMeasure f 0) :=
        Measure.prod_apply hPmeas
    _ ≤ ∫⁻ _x : Phase, ENNReal.ofReal (C * visitBound a |r' - r|)
          ∂(vlasovMeasure f 0) := lintegral_mono hsec
    _ = ENNReal.ofReal (C * visitBound a |r' - r|) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Pair-law one-time/cube bound under `μ₀ ⊗ μ₀`. -/
theorem svb_visit_bound_pair_cube
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        ∀ a : ℝ, 0 < a →
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) {p : Phase × Phase |
              ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖ ≤ a ∧
              ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖ ≤ a} ≤
            ENNReal.ofReal (C * a ^ 3) := by
  obtain ⟨C, hC0, hC⟩ := svb_visit_bound_one_time hbase hframe
  refine ⟨C, hC0, fun r hr r' hr' a ha => ?_⟩
  have : IsProbabilityMeasure (vlasovMeasure f 0) :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase (le_trans hr.1 hr.2)
  set P : Set (Phase × Phase) := {p : Phase × Phase |
      ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖ ≤ a ∧
      ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖ ≤ a} with hP
  have hcont_r : Continuous (fun z : Phase => Φ r 0 z) := svb_flow_space_continuous hframe hr
  have hcont_r' : Continuous (fun z : Phase => Φ r' 0 z) := svb_flow_space_continuous hframe hr'
  have hm1 : Measurable (fun p : Phase × Phase =>
      ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖) :=
    (continuous_norm.comp
      (((continuous_fst.comp hcont_r).comp continuous_fst).sub
        ((continuous_fst.comp hcont_r).comp continuous_snd))).measurable
  have hm2 : Measurable (fun p : Phase × Phase =>
      ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖) :=
    (continuous_norm.comp
      (((continuous_fst.comp hcont_r').comp continuous_fst).sub
        ((continuous_fst.comp hcont_r').comp continuous_snd))).measurable
  have hPmeas : MeasurableSet P :=
    (hm1 measurableSet_Iic).inter (hm2 measurableSet_Iic)
  have hsec : ∀ x : Phase,
      (vlasovMeasure f 0) (Prod.mk x ⁻¹' P) ≤ ENNReal.ofReal (C * a ^ 3) := by
    intro x
    have hset : Prod.mk x ⁻¹' P ⊆ {y : Phase |
        ‖position (Φ r 0 y) - position (Φ r 0 x)‖ ≤ a} := by
      intro y hy
      rw [hP] at hy
      simp only [mem_preimage, mem_ofPred_eq] at hy
      change ‖position (Φ r 0 y) - position (Φ r 0 x)‖ ≤ a
      rw [norm_sub_rev]
      exact hy.1
    calc (vlasovMeasure f 0) (Prod.mk x ⁻¹' P)
        ≤ vlasovMeasure f 0 {y : Phase |
            ‖position (Φ r 0 y) - position (Φ r 0 x)‖ ≤ a} := measure_mono hset
      _ ≤ ENNReal.ofReal (C * a ^ 3) := hC r hr a ha x
  calc ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) P
      = ∫⁻ x : Phase, (vlasovMeasure f 0) (Prod.mk x ⁻¹' P) ∂(vlasovMeasure f 0) :=
        Measure.prod_apply hPmeas
    _ ≤ ∫⁻ _x : Phase, ENNReal.ofReal (C * a ^ 3) ∂(vlasovMeasure f 0) :=
        lintegral_mono hsec
    _ = ENNReal.ofReal (C * a ^ 3) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Two-time cube bound (consequence of the one-time spatial mass bound). -/
theorem svb_visit_bound_two_time_cube
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        ∀ a : ℝ, 0 < a → ∀ z' : Phase,
          vlasovMeasure f 0 {z : Phase |
              ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
              ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} ≤
            ENNReal.ofReal (C * a ^ 3) := by
  obtain ⟨C, hC0, hC⟩ := svb_visit_bound_one_time hbase hframe
  refine ⟨C, hC0, fun r hr r' hr' a ha z' => ?_⟩
  have hsub : {z : Phase |
        ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
        ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} ⊆
      {z : Phase | ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a} :=
    fun z hz => hz.1
  exact (measure_mono hsub).trans (hC r hr a ha z')

/-- Short-time minimum bound in the literal `min` form, for `r ≠ r'`. -/
theorem svb_visit_bound_short_min_of_ne
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        r ≠ r' → |r' - r| ≤ u₀ →
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ z' : Phase,
          vlasovMeasure f 0 {z : Phase |
              ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
              ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} ≤
            ENNReal.ofReal (C * min (a ^ 3) (a ^ 6 / |r' - r| ^ 3)) := by
  obtain ⟨C, hC0, u₀, hu₀pos, hu₀le1, hshort⟩ := svb_visit_bound_short_visitBound hbase hframe
  refine ⟨C, hC0, u₀, hu₀pos, hu₀le1, fun r hr r' hr' hrr hsmall a ha ha1 z' => ?_⟩
  have h := hshort r hr r' hr' hsmall a ha ha1 z'
  have hne : |r' - r| ≠ 0 := by
    intro h0
    have : r' - r = 0 := abs_eq_zero.mp h0
    exact hrr (by linarith)
  rwa [visitBound_of_ne hne] at h




/-! ## Measurability and real-valued corollaries -/

lemma svb_measurableSet_visit_fixed
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : SoftVlasovFrameFields T0 f Φ) {r r' : ℝ}
    (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (a : ℝ) (z' : Phase) :
    MeasurableSet {z : Phase |
      ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
      ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} := by
  have hc1 : Continuous (fun z : Phase => Φ r 0 z) := svb_flow_space_continuous hframe hr
  have hc2 : Continuous (fun z : Phase => Φ r' 0 z) := svb_flow_space_continuous hframe hr'
  have hm1 : Measurable (fun z : Phase => ‖position (Φ r 0 z) - position (Φ r 0 z')‖) :=
    (continuous_norm.comp ((continuous_fst.comp hc1).sub continuous_const)).measurable
  have hm2 : Measurable (fun z : Phase => ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖) :=
    (continuous_norm.comp ((continuous_fst.comp hc2).sub continuous_const)).measurable
  exact (hm1 measurableSet_Iic).inter (hm2 measurableSet_Iic)

lemma svb_measurableSet_visit_pair
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : SoftVlasovFrameFields T0 f Φ) {r r' : ℝ}
    (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (a : ℝ) :
    MeasurableSet {p : Phase × Phase |
      ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖ ≤ a ∧
      ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖ ≤ a} := by
  have hc1 : Continuous (fun z : Phase => Φ r 0 z) := svb_flow_space_continuous hframe hr
  have hc2 : Continuous (fun z : Phase => Φ r' 0 z) := svb_flow_space_continuous hframe hr'
  have hm1 : Measurable (fun p : Phase × Phase =>
      ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖) :=
    (continuous_norm.comp
      (((continuous_fst.comp hc1).comp continuous_fst).sub
        ((continuous_fst.comp hc1).comp continuous_snd))).measurable
  have hm2 : Measurable (fun p : Phase × Phase =>
      ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖) :=
    (continuous_norm.comp
      (((continuous_fst.comp hc2).comp continuous_fst).sub
        ((continuous_fst.comp hc2).comp continuous_snd))).measurable
  exact (hm1 measurableSet_Iic).inter (hm2 measurableSet_Iic)

lemma svb_measure_real_le_of_le_ofReal {X : Type*} {m : MeasurableSpace X}
    {μ : Measure X} {s : Set X} {C : ℝ} (hC0 : 0 ≤ C)
    (h : μ s ≤ ENNReal.ofReal C) : μ.real s ≤ C := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hC0 h

theorem svb_visit_bound_pair_short_real
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        |r' - r| ≤ u₀ →
        ∀ a : ℝ, 0 < a → a ≤ 1 →
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0)).real {p : Phase × Phase |
              ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖ ≤ a ∧
              ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖ ≤ a} ≤
            C * visitBound a |r' - r| := by
  obtain ⟨C, hC0, u₀, hu₀pos, hu₀le1, hshort⟩ :=
    svb_visit_bound_pair_short_visitBound hbase hframe
  refine ⟨C, hC0, u₀, hu₀pos, hu₀le1, fun r hr r' hr' hsmall a ha ha1 => ?_⟩
  exact svb_measure_real_le_of_le_ofReal
    (mul_nonneg hC0 (visitBound_nonneg ha.le (abs_nonneg _)))
    (hshort r hr r' hr' hsmall a ha ha1)

theorem svb_visit_bound_pair_cube_real
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        ∀ a : ℝ, 0 < a →
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0)).real {p : Phase × Phase |
              ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖ ≤ a ∧
              ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖ ≤ a} ≤
            C * a ^ 3 := by
  obtain ⟨C, hC0, hcube⟩ := svb_visit_bound_pair_cube hbase hframe
  refine ⟨C, hC0, fun r hr r' hr' a ha => ?_⟩
  exact svb_measure_real_le_of_le_ofReal (mul_nonneg hC0 (by positivity))
    (hcube r hr r' hr' a ha)

theorem svb_visit_bound_short_real
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        |r' - r| ≤ u₀ →
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ z' : Phase,
          (vlasovMeasure f 0).real {z : Phase |
              ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
              ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} ≤
            C * visitBound a |r' - r| := by
  obtain ⟨C, hC0, u₀, hu₀pos, hu₀le1, hshort⟩ :=
    svb_visit_bound_short_visitBound hbase hframe
  refine ⟨C, hC0, u₀, hu₀pos, hu₀le1, fun r hr r' hr' hsmall a ha ha1 z' => ?_⟩
  exact svb_measure_real_le_of_le_ofReal
    (mul_nonneg hC0 (visitBound_nonneg ha.le (abs_nonneg _)))
    (hshort r hr r' hr' hsmall a ha ha1 z')

/-! ## Two-radius two-time visit bounds -/

/-- Volume bound for the two-radius two-time visit set:
`volume {w : |x - x₀| ≤ a ∧ |x' - x₁| ≤ b} ≤ 64 V² a³ b³ / |r' - r|³`. -/
theorem svb_volume_visit_set_two_radius
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : SoftVlasovFrameFields T0 f Φ)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖)
    {r r' : ℝ} (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (hrr : r ≠ r') (hLs : L * |r' - r| ^ 2 ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z' : Phase) :
    let x₀ := position (Φ r 0 z')
    let x₁ := position (Φ r' 0 z')
    (volume : Measure Phase) {w : Phase |
        ‖position w - x₀‖ ≤ a ∧
        ‖position (Φ r' r w) - x₁‖ ≤ b} ≤
      ENNReal.ofReal (64 * ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal ^ 2 *
        (a ^ 3 * b ^ 3 / |r' - r| ^ 3)) := by
  intro x₀ x₁
  set s : ℝ := r' - r with hsdef
  have hs : s ≠ 0 := by
    intro h0; apply hrr; linarith
  have hsabs : 0 < |s| := abs_pos.mpr hs
  have hcont : Continuous (fun w : Phase => Φ r' r w) :=
    svb_flow_two_time_continuous hframe hr hr'
  set B : Set Phase := {w : Phase |
      ‖position w - x₀‖ ≤ a ∧ ‖position (Φ r' r w) - x₁‖ ≤ b} with hB
  have hmeas1 : Measurable (fun w : Phase => ‖position w - x₀‖) :=
    (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
  have hmeas2 : Measurable (fun w : Phase => ‖position (Φ r' r w) - x₁‖) :=
    (continuous_norm.comp ((continuous_fst.comp hcont).sub continuous_const)).measurable
  have hBmeas : MeasurableSet B :=
    (hmeas1 (measurableSet_Iic)).inter (hmeas2 (measurableSet_Iic))
  have hvolB : (volume : Measure Phase) B =
      ∫⁻ x : Pos, (volume : Measure Pos) (Prod.mk x ⁻¹' B) ∂(volume : Measure Pos) := by
    rw [show (volume : Measure Phase) =
      (volume : Measure Pos).prod (volume : Measure Pos) from rfl]
    exact Measure.prod_apply hBmeas
  set V : ℝ := ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal with hVdef
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hUfin : (volume : Measure Pos) (Metric.ball (0 : Pos) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hUeq : ENNReal.ofReal V = (volume : Measure Pos) (Metric.ball (0 : Pos) 1) := by
    rw [hVdef, ENNReal.ofReal_toReal hUfin]
  set Vb : ℝ≥0∞ :=
    ENNReal.ofReal ((4 * b / |r' - r|) ^ (3 : ℕ)) *
      (volume : Measure Pos) (Metric.ball (0 : Pos) 1) with hVb
  have hsec : ∀ x : Pos,
      (volume : Measure Pos) (Prod.mk x ⁻¹' B) ≤
        (Metric.closedBall x₀ a).indicator (fun _ => Vb) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall x₀ a
    · rw [Set.indicator_of_mem hx]
      have hsub : Prod.mk x ⁻¹' B ⊆
          {v : Pos | ‖position (Φ r' r (x, v)) - x₁‖ ≤ b} := by
        intro v hv
        exact hv.2
      refine (measure_mono hsub).trans ?_
      have hF : ∀ v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖ :=
        fun v₁ v₂ => hTaylor r hr r' hr' hLs x v₁ v₂
      have h := svb_volume_preimage_closedBall_le (F := fun v : Pos => position (Φ r' r (x, v)))
        (s := r' - r) (L := L) (a := b) (y := x₁)
        (by simpa [hsdef] using hs) hb.le hL0 (by simpa using hLs) hF
      simpa [Vb, hsdef] using h
    · rw [Set.indicator_of_notMem hx]
      have hempty : Prod.mk x ⁻¹' B = ∅ := by
        ext v
        simp only [hB, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hcond _
        apply hx
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hcond
      rw [hempty, measure_empty]
  have hmono : ∫⁻ x : Pos, (volume : Measure Pos) (Prod.mk x ⁻¹' B) ∂(volume : Measure Pos) ≤
      ∫⁻ x : Pos, (Metric.closedBall x₀ a).indicator (fun _ => Vb) x ∂(volume : Measure Pos) :=
    lintegral_mono hsec
  have hind : ∫⁻ x : Pos, (Metric.closedBall x₀ a).indicator (fun _ => Vb) x
        ∂(volume : Measure Pos) = Vb * (volume : Measure Pos) (Metric.closedBall x₀ a) :=
    lintegral_indicator_const (measurableSet_closedBall) Vb
  have hcl : (volume : Measure Pos) (Metric.closedBall x₀ a) =
      ENNReal.ofReal (a ^ (3 : ℕ)) * (volume : Measure Pos) (Metric.ball (0 : Pos) 1) := by
    have h := Measure.addHaar_closedBall (volume : Measure Pos) x₀ ha.le
    rw [finrank_euclideanSpace_fin] at h
    exact h
  have hfinal : (volume : Measure Phase) B ≤
      ENNReal.ofReal (64 * V ^ 2 * (a ^ 3 * b ^ 3 / |r' - r| ^ 3)) := by
    calc (volume : Measure Phase) B
        = ∫⁻ x : Pos, (volume : Measure Pos) (Prod.mk x ⁻¹' B) ∂(volume : Measure Pos) := hvolB
      _ ≤ ∫⁻ x : Pos, (Metric.closedBall x₀ a).indicator (fun _ => Vb) x
            ∂(volume : Measure Pos) := hmono
      _ = Vb * (volume : Measure Pos) (Metric.closedBall x₀ a) := hind
      _ = (ENNReal.ofReal ((4 * b / |r' - r|) ^ (3 : ℕ)) *
            (volume : Measure Pos) (Metric.ball (0 : Pos) 1)) *
          (ENNReal.ofReal (a ^ (3 : ℕ)) *
            (volume : Measure Pos) (Metric.ball (0 : Pos) 1)) := by rw [hcl]
      _ = ENNReal.ofReal ((4 * b / |r' - r|) ^ (3 : ℕ)) * ENNReal.ofReal V *
          (ENNReal.ofReal (a ^ (3 : ℕ)) * ENNReal.ofReal V) := by rw [hUeq]
      _ = ENNReal.ofReal (((4 * b / |r' - r|) ^ (3 : ℕ) * V) *
            (a ^ (3 : ℕ) * V)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (64 * V ^ 2 * (a ^ 3 * b ^ 3 / |r' - r| ^ 3)) := by
          congr 1
          have hne : |r' - r| ≠ 0 := by simpa [hsdef] using hsabs.ne'
          field_simp
          ring
  exact hfinal

/-- Two-radius two-time visit set as a preimage under the time-`r` characteristic. -/
lemma svb_vlasov_visit_preimage_two_radius
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : SoftVlasovFrameFields T0 f Φ)
    {r r' : ℝ} (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (a b : ℝ) (z' : Phase) :
    vlasovMeasure f 0 {z : Phase |
        ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
        ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ b} =
      vlasovMeasure f r {w : Phase |
        ‖position w - position (Φ r 0 z')‖ ≤ a ∧
        ‖position (Φ r' r w) - position (Φ r' 0 z')‖ ≤ b} := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := by
    refine ⟨le_rfl, ?_⟩; linarith [hr.1, hr.2]
  have hcont : Continuous (fun w : Phase => Φ r' r w) :=
    svb_flow_two_time_continuous hframe hr hr'
  set B : Set Phase := {w : Phase |
      ‖position w - position (Φ r 0 z')‖ ≤ a ∧
      ‖position (Φ r' r w) - position (Φ r' 0 z')‖ ≤ b} with hB
  have hmeas1 : Measurable (fun w : Phase => ‖position w - position (Φ r 0 z')‖) :=
    (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
  have hmeas2 : Measurable (fun w : Phase => ‖position (Φ r' r w) - position (Φ r' 0 z')‖) :=
    (continuous_norm.comp ((continuous_fst.comp hcont).sub continuous_const)).measurable
  have hBmeas : MeasurableSet B :=
    (hmeas1 (measurableSet_Iic)).inter (hmeas2 (measurableSet_Iic))
  have hpre : {z : Phase |
        ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
        ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ b} = (Φ r 0) ⁻¹' B := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, hB]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [hframe.composition r' hr' r hr 0 h0 z]
      exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [← hframe.composition r' hr' r hr 0 h0 z]
      exact h2
  rw [hpre]
  exact (hframe.pushes_measure r hr).measure_preimage hBmeas.nullMeasurableSet

/-- Short-time two-radius visit bound `O(a³ b³ / |r-r'|³)`. -/
theorem svb_visit_bound_ratio_two_radius
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        r ≠ r' → L * |r' - r| ^ 2 ≤ 1 →
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ z' : Phase,
          vlasovMeasure f 0 {z : Phase |
              ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
              ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ b} ≤
            ENNReal.ofReal (C * (a ^ 3 * b ^ 3 / |r' - r| ^ 3)) := by
  obtain ⟨M, hM0, hM⟩ := svb_density_value_bound_of_baseProfile hbase
  have hUfin : (volume : Measure Pos) (Metric.ball (0 : Pos) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  set V : ℝ := ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨M * (64 * V ^ 2), mul_nonneg hM0 (by positivity),
    fun r hr r' hr' hrr hLs a ha ha1 b hb hb1 z' => ?_⟩
  rw [svb_vlasov_visit_preimage_two_radius hframe hr hr' a b z']
  set x₀ : Pos := position (Φ r 0 z')
  set x₁ : Pos := position (Φ r' 0 z')
  set B : Set Phase := {w : Phase |
      ‖position w - x₀‖ ≤ a ∧ ‖position (Φ r' r w) - x₁‖ ≤ b} with hB
  change vlasovMeasure f r B ≤
    ENNReal.ofReal (M * (64 * V ^ 2) * (a ^ 3 * b ^ 3 / |r' - r| ^ 3))
  have hcont : Continuous (fun w : Phase => Φ r' r w) :=
    svb_flow_two_time_continuous hframe hr hr'
  have hmeas1 : Measurable (fun w : Phase => ‖position w - x₀‖) :=
    (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
  have hmeas2 : Measurable (fun w : Phase => ‖position (Φ r' r w) - x₁‖) :=
    (continuous_norm.comp ((continuous_fst.comp hcont).sub continuous_const)).measurable
  have hBmeas : MeasurableSet B :=
    (hmeas1 (measurableSet_Iic)).inter (hmeas2 (measurableSet_Iic))
  have hvol := svb_volume_visit_set_two_radius (hframe := hframe) (L := L) hL0 hTaylor
    hr hr' hrr hLs ha hb z'
  have hvol' : (volume : Measure Phase) B ≤
      ENNReal.ofReal (64 * V ^ 2 * (a ^ 3 * b ^ 3 / |r' - r| ^ 3)) := by
    simpa only [B, hB, x₀, x₁, hV] using hvol
  calc vlasovMeasure f r B
      = ∫⁻ w in B, ENNReal.ofReal (f r w) ∂(volume : Measure Phase) := by
        rw [vlasovMeasure, withDensity_apply _ hBmeas]
    _ ≤ ∫⁻ w in B, ENNReal.ofReal M ∂(volume : Measure Phase) :=
        lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hM r hr w)
    _ = ENNReal.ofReal M * (volume : Measure Phase) B := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (64 * V ^ 2 * (a ^ 3 * b ^ 3 / |r' - r| ^ 3)) :=
        mul_le_mul_of_nonneg_left hvol' zero_le
    _ = ENNReal.ofReal (M * (64 * V ^ 2) * (a ^ 3 * b ^ 3 / |r' - r| ^ 3)) := by
        rw [← ENNReal.ofReal_mul hM0]
        congr 1
        ring


/-- Two-radius one-time/cube visit bound `O(min(a³, b³))`. -/
theorem svb_visit_bound_two_radius_cubes
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → ∀ z' : Phase,
          vlasovMeasure f 0 {z : Phase |
              ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
              ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ b} ≤
            ENNReal.ofReal (C * min (a ^ 3) (b ^ 3)) := by
  obtain ⟨C, hC0, hC⟩ := svb_visit_bound_one_time hbase hframe
  refine ⟨C, hC0, fun r hr r' hr' a ha b hb z' => ?_⟩
  have h1 : vlasovMeasure f 0 {z : Phase |
        ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
        ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ b} ≤
      ENNReal.ofReal (C * a ^ 3) := by
    refine (measure_mono ?_).trans (hC r hr a ha z')
    intro z hz; exact hz.1
  have h2 : vlasovMeasure f 0 {z : Phase |
        ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
        ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ b} ≤
      ENNReal.ofReal (C * b ^ 3) := by
    refine (measure_mono ?_).trans (hC r' hr' b hb z')
    intro z hz; exact hz.2
  have hmul : C * min (a ^ 3) (b ^ 3) = min (C * a ^ 3) (C * b ^ 3) := by
    rcases le_total (a ^ 3) (b ^ 3) with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h hC0)]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h hC0)]
  rw [hmul, ENNReal.ofReal_min]
  exact le_min h1 h2

/-- Two-radius one-particle short-time ratio bound `O(a³ b³ / |r-r'|³)`. -/
theorem svb_visit_bound_two_radius_ratio
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        r ≠ r' → L * |r' - r| ^ 2 ≤ 1 →
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ z' : Phase,
          vlasovMeasure f 0 {z : Phase |
              ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
              ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ b} ≤
            ENNReal.ofReal (C * (a ^ 3 * b ^ 3 / |r' - r| ^ 3)) :=
  svb_visit_bound_ratio_two_radius hbase hframe L hL0 hTaylor

/-- Two-radius pair-law cube bound under `μ₀ ⊗ μ₀`. -/
theorem svb_visit_bound_pair_two_radius_cubes
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b →
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) {p : Phase × Phase |
              ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖ ≤ a ∧
              ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖ ≤ b} ≤
            ENNReal.ofReal (C * min (a ^ 3) (b ^ 3)) := by
  obtain ⟨C, hC0, hC⟩ := svb_visit_bound_two_radius_cubes hbase hframe
  refine ⟨C, hC0, fun r hr r' hr' a ha b hb => ?_⟩
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase (le_trans hr.1 hr.2)
  set P : Set (Phase × Phase) := {p : Phase × Phase |
      ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖ ≤ a ∧
      ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖ ≤ b} with hP
  have hcont_r : Continuous (fun z : Phase => Φ r 0 z) :=
    svb_flow_space_continuous hframe hr
  have hcont_r' : Continuous (fun z : Phase => Φ r' 0 z) :=
    svb_flow_space_continuous hframe hr'
  have hm1 : Measurable (fun p : Phase × Phase =>
      ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖) :=
    (continuous_norm.comp
      (((continuous_fst.comp hcont_r).comp continuous_fst).sub
        ((continuous_fst.comp hcont_r).comp continuous_snd))).measurable
  have hm2 : Measurable (fun p : Phase × Phase =>
      ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖) :=
    (continuous_norm.comp
      (((continuous_fst.comp hcont_r').comp continuous_fst).sub
        ((continuous_fst.comp hcont_r').comp continuous_snd))).measurable
  have hPmeas : MeasurableSet P :=
    (hm1 measurableSet_Iic).inter (hm2 measurableSet_Iic)
  have hsec : ∀ x : Phase,
      (vlasovMeasure f 0) (Prod.mk x ⁻¹' P) ≤ ENNReal.ofReal (C * min (a ^ 3) (b ^ 3)) := by
    intro x
    have hset : Prod.mk x ⁻¹' P = {y : Phase |
        ‖position (Φ r 0 y) - position (Φ r 0 x)‖ ≤ a ∧
        ‖position (Φ r' 0 y) - position (Φ r' 0 x)‖ ≤ b} := by
      ext y
      simp only [hP, mem_preimage, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩
    rw [hset]
    exact hC r hr r' hr' a ha b hb x
  calc ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) P
      = ∫⁻ x : Phase, (vlasovMeasure f 0) (Prod.mk x ⁻¹' P) ∂(vlasovMeasure f 0) :=
        Measure.prod_apply hPmeas
    _ ≤ ∫⁻ _x : Phase, ENNReal.ofReal (C * min (a ^ 3) (b ^ 3))
          ∂(vlasovMeasure f 0) := lintegral_mono hsec
    _ = ENNReal.ofReal (C * min (a ^ 3) (b ^ 3)) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Two-radius pair-law short-time ratio bound under `μ₀ ⊗ μ₀`. -/
theorem svb_visit_bound_pair_two_radius_ratio
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        r ≠ r' → L * |r' - r| ^ 2 ≤ 1 →
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ b : ℝ, 0 < b → b ≤ 1 →
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) {p : Phase × Phase |
              ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖ ≤ a ∧
              ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖ ≤ b} ≤
            ENNReal.ofReal (C * (a ^ 3 * b ^ 3 / |r' - r| ^ 3)) := by
  obtain ⟨C, hC0, hC⟩ := svb_visit_bound_ratio_two_radius hbase hframe L hL0 hTaylor
  refine ⟨C, hC0, fun r hr r' hr' hrr hLs a ha ha1 b hb hb1 => ?_⟩
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase (le_trans hr.1 hr.2)
  set P : Set (Phase × Phase) := {p : Phase × Phase |
      ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖ ≤ a ∧
      ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖ ≤ b} with hP
  have hcont_r : Continuous (fun z : Phase => Φ r 0 z) :=
    svb_flow_space_continuous hframe hr
  have hcont_r' : Continuous (fun z : Phase => Φ r' 0 z) :=
    svb_flow_space_continuous hframe hr'
  have hm1 : Measurable (fun p : Phase × Phase =>
      ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖) :=
    (continuous_norm.comp
      (((continuous_fst.comp hcont_r).comp continuous_fst).sub
        ((continuous_fst.comp hcont_r).comp continuous_snd))).measurable
  have hm2 : Measurable (fun p : Phase × Phase =>
      ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖) :=
    (continuous_norm.comp
      (((continuous_fst.comp hcont_r').comp continuous_fst).sub
        ((continuous_fst.comp hcont_r').comp continuous_snd))).measurable
  have hPmeas : MeasurableSet P :=
    (hm1 measurableSet_Iic).inter (hm2 measurableSet_Iic)
  have hsec : ∀ x : Phase,
      (vlasovMeasure f 0) (Prod.mk x ⁻¹' P) ≤
        ENNReal.ofReal (C * (a ^ 3 * b ^ 3 / |r' - r| ^ 3)) := by
    intro x
    have hset : Prod.mk x ⁻¹' P = {y : Phase |
        ‖position (Φ r 0 y) - position (Φ r 0 x)‖ ≤ a ∧
        ‖position (Φ r' 0 y) - position (Φ r' 0 x)‖ ≤ b} := by
      ext y
      simp only [hP, mem_preimage, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩
    rw [hset]
    exact hC r hr r' hr' hrr hLs a ha ha1 b hb hb1 x
  calc ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) P
      = ∫⁻ x : Phase, (vlasovMeasure f 0) (Prod.mk x ⁻¹' P) ∂(vlasovMeasure f 0) :=
        Measure.prod_apply hPmeas
    _ ≤ ∫⁻ _x : Phase, ENNReal.ofReal (C * (a ^ 3 * b ^ 3 / |r' - r| ^ 3))
          ∂(vlasovMeasure f 0) := lintegral_mono hsec
    _ = ENNReal.ofReal (C * (a ^ 3 * b ^ 3 / |r' - r| ^ 3)) := by
        rw [lintegral_const, measure_univ, mul_one]

end RieszChaos.ProofsB
