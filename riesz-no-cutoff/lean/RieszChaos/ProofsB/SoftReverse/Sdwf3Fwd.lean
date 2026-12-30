module

public import RieszChaos.ProofsB.SoftReverse.Sdwf2Input
public import RieszChaos.ProofsB.SoftReverse.SdwrStmt
public import RieszChaos.ProofsB.SoftReverse.Sdsb5NoStop

/-! # `SdvFwdStmt` from the profile comparison and the three probabilistic statements
(prefix `sdwf_`): the data, the constants and the family of operators -/

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB.SoftUniform

set_option maxHeartbeats 800000 in
theorem sdwf_fwd_of (hR : SdvProfileComparison) (h1 : SdwrRemStmt) (h2 : SdwrFourthStmt)
    (h3 : SdwrMeanStmt) : SdvFwdStmt := by
  intro σ T0 χ B hσ0 hσ hT0 hχ
  obtain ⟨C₀, hC₀1, hsetup⟩ := sdy_of_setup χ B hσ0 hσ hT0 hχ
  obtain ⟨C₁, hops⟩ := sdk2_ops C₀
  obtain ⟨CO, hCOdef⟩ : ∃ CO : ℝ, CO = max C₁ 1 := ⟨_, rfl⟩
  have hCO1 : 1 ≤ CO := hCOdef ▸ le_max_right _ _
  have hC₁CO : C₁ ≤ CO := hCOdef ▸ le_max_left _ _
  have hCO0 : 0 ≤ CO := zero_le_one.trans hCO1
  have hC0pos : 0 < 4 * C₀ := by linarith
  obtain ⟨TR, hTR, hRem⟩ := h1 σ hσ0 hσ χ C₀ CO hCO0
  obtain ⟨C₄, -, N₄, hFour⟩ := h2 σ hσ0 hσ χ C₀ CO hCO0
  have hMean := h3 σ hσ0 hσ χ C₀ CO hCO0
  refine ⟨min TR (1 / (4 * C₀)), lt_min hTR (by positivity), ?_⟩
  intro T hT hTT₁ hTT0 hT1 hTlim f fd h S hS
  have hTR' : T ≤ TR := hTT₁.trans (min_le_left _ _)
  have h4C : 4 * C₀ * T ≤ 1 := by
    have := (le_div_iff₀ hC0pos).1 (hTT₁.trans (min_le_right _ _))
    linarith [show 4 * C₀ * T = T * (4 * C₀) by ring]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℝ → ℝ → Phase → Phase, ∀ N, sun_KernelSoftVlasovFrameOn
      (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) (Φ N) :=
    ⟨fun N => (sun_exists_regularisedFrame h N).choose,
      fun N => (sun_exists_regularisedFrame h N).choose_spec⟩
  have hD : ∀ N : ℕ, 1 ≤ N → SdyData C₀ (softCutoffScale σ N) T χ (fd N) (Φ N) :=
    fun N hN => hsetup T hT hTT0 h4C f fd h N hN (Φ N) (hΦ N)
  have hD2 : ∀ N : ℕ, 2 ≤ N → SdyData C₀ (softCutoffScale σ N) T χ (fd N) (Φ N) :=
    fun N hN => hD N (by omega)
  have hOne : ∀ N : ℕ, Nonempty (SdyOps CO (softCutoffScale σ N) T (vlasovMeasure (fd N) 0)
      (sdyW χ (softCutoffScale σ N) (fd N) (Φ N))) := by
    intro N
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      rw [softCutoffScale_zero hσ0]
      exact sdvc_dummy_ops CO T hCO1 _ _ (fun s z z' => sdvc_W_zero _ _ _ s z z')
    · obtain ⟨O⟩ := hops _ _ _ _ _ (hD N h0)
      exact ⟨sdvc_ops_mono O hC₁CO (hD N h0).d_pos.le⟩
  let O : ∀ N : ℕ, SdyOps CO (softCutoffScale σ N) T (vlasovMeasure (fd N) 0)
      (sdyW χ (softCutoffScale σ N) (fd N) (Φ N)) :=
    fun N => Classical.choice (hOne N)
  have hcont : ∀ N : ℕ, ∀ Z : Config N, ContinuousOn
      (fun t => pathLogRatio (S N) (fd N) (fd N 0) t Z) (softTimeInterval T) := by
    intro N Z
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact (continuousOn_const (c := (0 : ℝ))).congr (fun t _ => by simp [pathLogRatio])
    · exact sdsb_cont_path (hD N h0) (hS N) (fd N 0) Z
  refine sdwf_input hR h Φ hΦ hT hT1 hTT0 hTlim C₀ CO hCO1 hD O S ?_ ?_ ?_
  · refine ⟨C₄, N₄, fun N hN s hs t ht => ?_⟩
    have := hFour T fd Φ O hD2 N hN s hs t ht
    rwa [h.same_initial N] at this
  · exact ⟨2, fun N hN => hMean T fd Φ O hD2 N hN⟩
  · intro ε hε
    have := hRem T hT hTR' fd Φ S O hD2 hS hcont ε hε
    refine this.congr (fun N => ?_)
    rw [h.same_initial N]

end RieszChaos.ProofsB
