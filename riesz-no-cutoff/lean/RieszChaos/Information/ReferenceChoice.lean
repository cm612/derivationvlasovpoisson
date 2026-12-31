module

public import RieszChaos.ProofsB.InfoGram.ShortReference
public import RieszChaos.Information.Fixed

/-! # `cor:short` for each reference law, and `theo:fixed` at a prescribed time -/

@[expose] public section

namespace RieszChaos
open Set Filter MeasureTheory
open scoped Topology

/-- First assertion of `cor:short` (TeX 2768–2770) for each reference law separately: if for one choice of `Q_t` the distance
`‖F_{t_N} − Q_{t_N}‖_TV` tends to zero for all data of the finite regularity class, then `t_N log N → 0`. -/
theorem corollary_short_choice (M : ℕ) (hM : 6 ≤ M) (t : ℕ → ℝ) (ht : IsShortTimeNullSequence t)
    (choice : FixedQChoice)
    (h : ∀ T : ℝ, 0 < T → ∀ x : FixedDatumRaw, IsFiniteFixedDatum M T x →
      Tendsto (fun N : ℕ => fixedTVLaw N choice x (t N)) atTop (𝓝 0)) :
    Tendsto (shortScale t) atTop (𝓝 0) := by
  refine (ProofsB.corollary_short_proof M hM t ht).1 ?_
  unfold ShortTVLimitZero
  intro T hT x hxF c'
  have hcore : FixedDatumCore T x := hxF.toFixedDatumCore
  have hτ : ∀ᶠ N in atTop, t N ∈ fixedTimeInterval T := by
    filter_upwards [ht.tendsto_zero.eventually (gt_mem_nhds hT)] with N hN
    exact Set.mem_Icc.mpr ⟨(ht.positive N).le, hN.le⟩
  have href := ProofsB.srf_reference_tv hcore t hτ
  have hpair : Tendsto (fun N : ℕ => tvDistPaper
      (fixedReferenceLaw choice (fixedDatumProfile x) N (t N))
      (fixedReferenceLaw c' (fixedDatumProfile x) N (t N))) atTop (𝓝 0) := by
    cases choice <;> cases c'
    · simp only [tvDistPaper_self]; exact tendsto_const_nhds
    · exact href
    · exact href.congr (fun N => tvDistPaper_comm _ _)
    · simp only [tvDistPaper_self]; exact tendsto_const_nhds
  have hbd : ∀ᶠ N in atTop, fixedTVLaw N c' x (t N) ≤ fixedTVLaw N choice x (t N)
      + tvDistPaper (fixedReferenceLaw choice (fixedDatumProfile x) N (t N))
          (fixedReferenceLaw c' (fixedDatumProfile x) N (t N)) := by
    filter_upwards [hτ] with N hN
    haveI := hcore.referenceLaw_isProbability choice N hN
    unfold fixedTVLaw fixedTVLawOf
    exact tvDistPaper_triangle _ (fixedReferenceLaw choice (fixedDatumProfile x) N (t N)) _
  have hsum := (h T hT x hxF).add hpair
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ hbd
  exact Filter.Eventually.of_forall fun N => by
    unfold fixedTVLaw fixedTVLawOf
    exact tvDistPaper_nonneg _ _

/-- The assertion of `theo:fixed` for a prescribed time (TeX 2506–2508), for the law of data of `theorem_fixed_distribution`:
at every `t ∈ [T/2,T]`, almost every datum satisfies the bound for all large dyadic `N`. -/
theorem theorem_fixed_prescribed :
    ∃ (T : ℝ) (L : FixedDataLaw T) (c C : ℝ), 0 < T ∧ 0 < c ∧ 0 < C ∧
      ∀ t : ℝ, t ∈ fixedMidTimeInterval T →
        ∀ᵐ ω ∂L.μ, ∀ᶠ j : ℕ in atTop, ∀ choice : FixedQChoice,
          fixedEventProbability (2 ^ j) choice (L.flows ω (2 ^ j))
              (L.profile ω) t (c * fixedLN (2 ^ j)) ≤
            C * Real.exp (-(c * fixedLN (2 ^ j))) := by
  obtain ⟨T, L, c, C, N₀, hT, hc, hC, -, h⟩ := theorem_fixed_distribution
  obtain ⟨c', hc', -, H⟩ := theorem_fixed_dyadic hT L hc hC (eventually_atTop.mpr ⟨N₀, fun N hN => h N hN⟩)
  exact ⟨T, L, c', C, hT, hc', hC, H⟩

end RieszChaos
