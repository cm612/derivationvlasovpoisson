module

public import RieszChaos.ProofsB.ShlVisit2
public import RieszChaos.ProofsB.ShlStatements
public import RieszChaos.ProofsB.MshKernelFub

/-!
# Visit sets for the M1 L² estimate (TeX eq:visits, two times)

For a fixed reference phase `z`, the visit set at time offset `u` is
`A_u = {w : |pos Φ_{s+u,s} z - pos Φ_{s+u,s} w| ≤ 2r}` (with clamped times).
* `shgVis_one`: `μ_s(A_u) ≤ C r³`.
* `shgVis_pair`: for `u ≤ v` in `[0,h]`, `μ_s(A_u ∩ A_v) ≤ C · visitBound2 (2r) (2r) (v-u)`
  (base time moved to `s+u` by measure preservation).
* `shgVis_measurable`, `shgVis_joint`: measurability, including jointly in `(u,w)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- The visit set at offset `u` for the reference phase `z`, with clamped times. -/
noncomputable def shgVis (T : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s r : ℝ) (z : Phase) (u : ℝ) :
    Set Phase :=
  {w : Phase | ‖position (Φ (micClamp T (s + u)) s z) - position (Φ (micClamp T (s + u)) s w)‖
    ≤ 2 * r}

lemma shgVis_eq {T : ℝ} {Φ : ℝ → ℝ → Phase → Phase} {s r h u : ℝ}
    (hT : 0 < T) (hs : s ∈ Icc (0 : ℝ) T) (hh1 : h ≤ 1) (hu : u ∈ Icc (0 : ℝ) h) (z : Phase) :
    shgVis T Φ s r z u =
      {w : Phase | ‖position (Φ (s + u) s z) - position (Φ (s + u) s w)‖ ≤ 2 * r} := by
  have hmem : s + u ∈ profileTimeInterval T := ⟨by linarith [hs.1, hu.1], by
    linarith [hs.2, hu.2]⟩
  unfold shgVis
  rw [micClamp_of_mem hmem]

lemma shgVis_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) {s r : ℝ} (hs : s ∈ profileTimeInterval T)
    (z : Phase) (u : ℝ) : MeasurableSet (shgVis T Φ s r z u) := by
  have hc : micClamp T (s + u) ∈ profileTimeInterval T := micClamp_mem hT _
  have hΦ : Continuous (fun w : Phase => Φ (micClamp T (s + u)) s w) :=
    flow_two_time_continuous hframe hs hc
  have hcont : Continuous (fun w : Phase =>
      ‖position (Φ (micClamp T (s + u)) s z) - position (Φ (micClamp T (s + u)) s w)‖) :=
    continuous_norm.comp (continuous_const.sub (continuous_fst.comp hΦ))
  exact measurableSet_le hcont.measurable measurable_const

/-- Joint measurability of the visit indicator in the offset and the phase. -/
lemma shgVis_joint {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) {s r : ℝ} (hs : s ∈ profileTimeInterval T)
    (z : Phase) : MeasurableSet {q : ℝ × Phase |
      ‖position (Φ (micClamp T (s + q.1)) s z) - position (Φ (micClamp T (s + q.1)) s q.2)‖
        ≤ 2 * r} := by
  have hΦ := msh_Phi_continuousOn hframe hs
  have hmap : Continuous (fun q : ℝ × Phase => ((micClamp T (s + q.1), q.2) : ℝ × Phase)) :=
    ((micClamp_continuous T).comp (continuous_const.add continuous_fst)).prodMk continuous_snd
  have hmap0 : Continuous (fun q : ℝ × Phase => ((micClamp T (s + q.1), z) : ℝ × Phase)) :=
    ((micClamp_continuous T).comp (continuous_const.add continuous_fst)).prodMk continuous_const
  have hcomp : Continuous (fun q : ℝ × Phase => Φ (micClamp T (s + q.1)) s q.2) :=
    hΦ.comp_continuous hmap (fun q => ⟨micClamp_mem hT _, mem_univ _⟩)
  have hcomp0 : Continuous (fun q : ℝ × Phase => Φ (micClamp T (s + q.1)) s z) :=
    hΦ.comp_continuous hmap0 (fun q => ⟨micClamp_mem hT _, mem_univ _⟩)
  have hcont : Continuous (fun q : ℝ × Phase =>
      ‖position (Φ (micClamp T (s + q.1)) s z) - position (Φ (micClamp T (s + q.1)) s q.2)‖) :=
    continuous_norm.comp ((continuous_fst.comp hcomp0).sub (continuous_fst.comp hcomp))
  exact measurableSet_le hcont.measurable measurable_const

/-- One-radius visit bound: `μ_s(A_u) ≤ C₁ (2r)³`. -/
lemma shgVis_one {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {C1 : ℝ}
    (hC1 : ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
      ∀ (x : Pos) (b : ℝ), 0 < b →
        vlasovMeasure f r {w : Phase | ‖position (Φ r' r w) - x‖ ≤ b} ≤
          ENNReal.ofReal (C1 * b ^ 3))
    {s r : ℝ} (hs : s ∈ profileTimeInterval T) (hr : 0 < r) (z : Phase) (u : ℝ)
    (hu : micClamp T (s + u) ∈ profileTimeInterval T) :
    vlasovMeasure f s (shgVis T Φ s r z u) ≤ ENNReal.ofReal (C1 * (2 * r) ^ 3) := by
  unfold shgVis
  have hset : {w : Phase | ‖position (Φ (micClamp T (s + u)) s z) -
      position (Φ (micClamp T (s + u)) s w)‖ ≤ 2 * r} =
      {w : Phase | ‖position (Φ (micClamp T (s + u)) s w) -
        position (Φ (micClamp T (s + u)) s z)‖ ≤ 2 * r} := by
    ext w
    simp only [mem_setOf_eq]
    rw [norm_sub_rev]
  rw [hset]
  exact hC1 s hs (micClamp T (s + u)) hu _ (2 * r) (by positivity)

/-- Two-time visit bound: for `u ≤ v` in `[0,h]`, `μ_s(A_u ∩ A_v) ≤ C · visitBound2 (2r) (2r) (v-u)`.
The base time is moved to `s+u` by measure preservation of `Φ_{s+u,s}`. -/
lemma shgVis_pair {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) {C u₀ : ℝ} (hC0 : 0 ≤ C) (hu₀ : u₀ ≤ 1)
    (hvis : ∀ s ∈ profileTimeInterval T, ∀ u : ℝ, 0 ≤ u → u ≤ u₀ → s + u ∈ profileTimeInterval T →
      ∀ a b : ℝ, 0 < a → 0 < b → ∀ ζ x₁ : Pos,
        vlasovMeasure f s {w : Phase | ‖position w - ζ‖ ≤ a ∧
          ‖position (Φ (s + u) s w) - x₁‖ ≤ b} ≤ ENNReal.ofReal (C * visitBound2 a b u))
    {s r h u v : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (hr : 0 < r) (hh1 : h ≤ 1) (hhu : h ≤ u₀)
    (hu : u ∈ Icc (0 : ℝ) h) (hv : v ∈ Icc (0 : ℝ) h) (huv : u ≤ v) (z : Phase) :
    vlasovMeasure f s (shgVis T Φ s r z u ∩ shgVis T Φ s r z v) ≤
      ENNReal.ofReal (C * visitBound2 (2 * r) (2 * r) (v - u)) := by
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  have hσI : s + u ∈ profileTimeInterval T := ⟨by linarith [hs.1, hu.1], by
    linarith [hs.2, hu.2]⟩
  have hvI : s + v ∈ profileTimeInterval T := ⟨by linarith [hs.1, hv.1], by
    linarith [hs.2, hv.2]⟩
  rw [shgVis_eq hT hs hh1 hu, shgVis_eq hT hs hh1 hv]
  set σ : ℝ := s + u with hσ
  set δ : ℝ := v - u with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  have hδu : δ ≤ u₀ := by rw [hδ]; linarith [hu.1, hv.2]
  have hσδ : σ + δ ∈ profileTimeInterval T := by
    rw [hσ, hδ, show s + u + (v - u) = s + v by ring]; exact hvI
  -- measure preservation of `Φ_{σ,s}`
  have hpres : MeasurePreserving (Φ σ s) (vlasovMeasure f s) (vlasovMeasure f σ) := by
    have h1 := (hframe.pushes_measure σ hσI).comp (hframe.pushes_measure_backward s hs')
    have e : (Φ σ 0) ∘ (Φ 0 s) = Φ σ s := funext fun w =>
      hframe.characteristics.composition σ hσI 0 h0 s hs' w
    rw [e] at h1
    exact h1
  have hcomp : ∀ w : Phase, Φ (σ + δ) σ (Φ σ s w) = Φ (s + v) s w := by
    intro w
    rw [hσ, hδ, show s + u + (v - u) = s + v by ring]
    exact hframe.characteristics.composition (s + v) hvI (s + u) hσI s hs' w
  set E : Set Phase := {w : Phase | ‖position (Φ σ s z) - position w‖ ≤ 2 * r ∧
    ‖position (Φ (s + v) s z) - position (Φ (σ + δ) σ w)‖ ≤ 2 * r} with hE
  have hEmeas : MeasurableSet E := by
    have hc1 : Continuous (fun w : Phase => ‖position (Φ σ s z) - position w‖) :=
      continuous_norm.comp (continuous_const.sub continuous_fst)
    have hc2 : Continuous (fun w : Phase => ‖position (Φ (s + v) s z) - position (Φ (σ + δ) σ w)‖) :=
      continuous_norm.comp (continuous_const.sub (continuous_fst.comp
        (flow_two_time_continuous hframe hσI hσδ)))
    exact (measurableSet_le hc1.measurable measurable_const).inter
      (measurableSet_le hc2.measurable measurable_const)
  have hpre : {w : Phase | ‖position (Φ σ s z) - position (Φ σ s w)‖ ≤ 2 * r} ∩
      {w : Phase | ‖position (Φ (s + v) s z) - position (Φ (s + v) s w)‖ ≤ 2 * r} =
      (Φ σ s) ⁻¹' E := by
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, hE, hcomp]
  have hEE : E = {w : Phase | ‖position w - position (Φ σ s z)‖ ≤ 2 * r ∧
      ‖position (Φ (σ + δ) σ w) - position (Φ (s + v) s z)‖ ≤ 2 * r} := by
    ext w
    simp only [hE, mem_ofPred_eq]
    rw [norm_sub_rev (position (Φ σ s z)) (position w),
      norm_sub_rev (position (Φ (s + v) s z)) (position (Φ (σ + δ) σ w))]
  rw [hpre, hpres.measure_preimage hEmeas.nullMeasurableSet, hEE]
  exact hvis σ hσI δ hδ0 hδu hσδ (2 * r) (2 * r) (by positivity) (by positivity)
    (position (Φ σ s z)) (position (Φ (s + v) s z))

end RieszChaos.ProofsB
