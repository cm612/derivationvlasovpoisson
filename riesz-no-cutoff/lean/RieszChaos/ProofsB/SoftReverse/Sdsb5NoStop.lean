module

public import RieszChaos.ProofsB.SoftReverse.Sdsb4NoStop
public import RieszChaos.ProofsB.SoftReverse.Sdvd0Stmt
public import RieszChaos.ProofsB.SoftReverse.Sdvd3Core
public import RieszChaos.ProofsB.SoftReverse.Sdvc2Aux
public import RieszChaos.ProofsB.SoftReverse.SdySetup
public import RieszChaos.ProofsB.SoftReverse.Sdk2Ker
public import RieszChaos.ProofsB.SoftReverse.Sdme8Fwd

/-! # Item (7), step B4 as a statement: `SdvNoStopStmt` from `SdvSupStmt` (prefix `sdsb_`, writer B5)

* The measurability facts come from `sdme_nostop` (Sdme8Fwd.lean): no named measurability input.
* `sdsb_cont_path`: `t ↦ Λ_t Z` is continuous on `softTimeInterval T` (from the joint `C¹` regularity
  of the profile and the `C¹` flow); proved, not named.
* `sdsb_nostop_stmt`: `SdvNoStopStmt` from `SdvSupStmt` alone.
* `sdsb_tail_stmt`: `SdvsbTailStmt` from `SdvNoStopStmt` (`(1/80) log N < Λ` implies
  `γ log N ≤ Λ` since `γ ≤ 1/80`). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- The path log-likelihood is continuous in the time variable on `softTimeInterval T`. -/
lemma sdsb_cont_path {N : ℕ} {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ)
    {S : ℝ → Config N → Config N} (hS : IsRegularisedParticleFlow χ d S)
    (fin : Phase → ℝ) (Z : Config N) :
    ContinuousOn (fun t => pathLogRatio S g fin t Z) (softTimeInterval T) := by
  unfold pathLogRatio
  apply continuousOn_finsetSum _
  intro i _
  apply ContinuousOn.sub continuousOn_const
  apply ContinuousOn.log
  · have hZ : Continuous (fun t => S t Z) :=
      continuous_iff_continuousAt.2 fun t => (hS.deriv t Z).continuousAt
    have hi : Continuous (fun t => S t Z i) := (continuous_apply i).comp hZ
    have hjoint : ContinuousOn (fun p : ℝ × Phase => g p.1 p.2)
        ((softTimeInterval T) ×ˢ (Set.univ : Set Phase)) :=
      hD.regularity.joint_contDiff.continuousOn
    have hmap : ContinuousOn (fun t => (t, S t Z i)) (softTimeInterval T) :=
      (continuous_id.prodMk hi).continuousOn
    exact hjoint.comp hmap (fun t ht => ⟨ht, Set.mem_univ _⟩)
  · intro t ht
    exact (hD.pos t ht _).ne'

/-- **B4 as a statement.** `SdvNoStopStmt` from the `L²` sup bound and the named measurability facts. -/
theorem sdsb_nostop_stmt (hSup : SdvSupStmt) : SdvNoStopStmt := by
  intro σ T0 χ B hσ0 hσ hT0 hχ
  obtain ⟨C₀, hC₀1, hsetup⟩ := sdy_of_setup χ B hσ0 hσ hT0 hχ
  obtain ⟨C₁, hops⟩ := sdk2_ops C₀
  obtain ⟨CO, hCOdef⟩ : ∃ CO : ℝ, CO = max C₁ 1 := ⟨_, rfl⟩
  have hCO1 : 1 ≤ CO := hCOdef ▸ le_max_right _ _
  have hC₁CO : C₁ ≤ CO := hCOdef ▸ le_max_left _ _
  have hC0pos : 0 < 4 * C₀ := by linarith
  obtain ⟨T₁, hT₁, hNo⟩ := sdme_nostop σ hσ0 hσ χ C₀ CO (zero_le_one.trans hCO1) hSup
  refine ⟨min T₁ (min (1 / (4 * C₀)) T0), lt_min hT₁ (lt_min (by positivity) hT0), ?_⟩
  intro T hT hTT₁ hTT0 f fd h S hS η hη
  have hTT₁' : T ≤ T₁ := hTT₁.trans (min_le_left _ _)
  have hT4 : T ≤ 1 / (4 * C₀) := hTT₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4C : 4 * C₀ * T ≤ 1 := by
    have := (le_div_iff₀ hC0pos).1 hT4
    linarith [show 4 * C₀ * T = T * (4 * C₀) by ring]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℝ → ℝ → Phase → Phase, ∀ N, sun_KernelSoftVlasovFrameOn
      (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) (Φ N) :=
    ⟨fun N => (sun_exists_regularisedFrame h N).choose,
      fun N => (sun_exists_regularisedFrame h N).choose_spec⟩
  have hD1 : ∀ N : ℕ, 1 ≤ N → SdyData C₀ (softCutoffScale σ N) T χ (fd N) (Φ N) :=
    fun N hN => hsetup T hT hTT0 h4C f fd h N hN (Φ N) (hΦ N)
  have hD2 : ∀ N : ℕ, 2 ≤ N → SdyData C₀ (softCutoffScale σ N) T χ (fd N) (Φ N) :=
    fun N hN => hD1 N (by omega)
  have hOne : ∀ N : ℕ, Nonempty (SdyOps CO (softCutoffScale σ N) T (vlasovMeasure (fd N) 0)
      (sdyW χ (softCutoffScale σ N) (fd N) (Φ N))) := by
    intro N
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      rw [softCutoffScale_zero hσ0]
      exact sdvc_dummy_ops CO T hCO1 _ _ (fun s z z' => sdvc_W_zero _ _ _ s z z')
    · obtain ⟨O⟩ := hops _ _ _ _ _ (hD1 N h0)
      exact ⟨sdvc_ops_mono O hC₁CO (hD1 N h0).d_pos.le⟩
  let O : ∀ N : ℕ, SdyOps CO (softCutoffScale σ N) T (vlasovMeasure (fd N) 0)
      (sdyW χ (softCutoffScale σ N) (fd N) (Φ N)) :=
    fun N => Classical.choice (hOne N)
  have hS' : ∀ N, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N) := hS
  have hcont : ∀ N : ℕ, ∀ Z : Config N, ContinuousOn
      (fun t => pathLogRatio (S N) (fd N) (fd N 0) t Z) (softTimeInterval T) := by
    intro N Z
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact (continuousOn_const (c := (0 : ℝ))).congr (fun t _ => by simp [pathLogRatio])
    · exact sdsb_cont_path (hD1 N h0) (hS' N) (fd N 0) Z
  have hlim := hNo T hT hTT₁' fd Φ S O hD2 hS' hcont
  have hev := (tendsto_order.1 hlim).2 _ (ENNReal.ofReal_pos.2 hη)
  filter_upwards [hev] with N hN
  rw [h.same_initial N] at hN
  have hG : sdvdGamma σ = min ((1 - 3 * σ) / 4) (1 / 80) := rfl
  rw [hG]
  exact ENNReal.toReal_le_of_le_ofReal hη.le hN.le

/-- **B5 as a statement.** The tail event `{(1/80) log N < Λ}` has vanishing probability, from `B4`. -/
theorem sdsb_tail_stmt (hNo : SdvNoStopStmt) : SdvsbTailStmt := by
  intro σ T0 χ B hσ0 hσ hT0 hχ
  obtain ⟨T₁, hT₁, hN⟩ := hNo σ T0 χ B hσ0 hσ hT0 hχ
  refine ⟨T₁, hT₁, fun T hT hTT₁ hTT0 f fd h S hS η hη => ?_⟩
  filter_upwards [hN T hT hTT₁ hTT0 f fd h S hS η hη, eventually_ge_atTop 1]
    with N hN' hN1
  have : IsProbabilityMeasure (initialProductLaw (f 0) N) :=
    smb_SoftProfileCoulomb_isProbabilityMeasure_initialProductLaw h.limitingLegacy h.hT0 N
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hsub : {Z : Config N | ∃ t ∈ softTimeInterval T,
        (1 / 80) * Real.log N < pathLogRatio (S N) (fd N) (f 0) t Z}
      ⊆ {Z : Config N | ∃ t ∈ softTimeInterval T,
        sdvdGamma σ * Real.log N ≤ pathLogRatio (S N) (fd N) (f 0) t Z} := by
    rintro Z ⟨t, ht, hlt⟩
    refine ⟨t, ht, le_trans ?_ hlt.le⟩
    show min ((1 - 3 * σ) / 4) (1 / 80) * Real.log N ≤ (1 / 80) * Real.log N
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hlog
  exact le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)) hN'

end RieszChaos.ProofsB
