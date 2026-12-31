module

public import RieszChaos.ProofsB.Cut.MixJetVisit
public import RieszChaos.ProofsB.M3.RowSquare

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory Topology RieszChaos
open scoped ENNReal

lemma cut_mix_visit_pair (D : CutTrial) {N : ℕ} (hN : 1 ≤ N)
    (hpush : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, ∀ t ∈ profileTimeInterval D.T,
      MeasurePreserving (D.flow.Φ t s) (vlasovMeasure (D.F N) s) (vlasovMeasure (D.F N) t))
{C u₀ : ℝ} (hC0 : 0 ≤ C) (hu₀ : u₀ ≤ 1)
    (hvis : ∀ s ∈ profileTimeInterval D.T, ∀ u : ℝ, 0 ≤ u → u ≤ u₀ → s + u ∈ profileTimeInterval D.T →
      ∀ a b : ℝ, 0 < a → 0 < b → ∀ ζ x₁ : Pos,
        vlasovMeasure (D.F N) s {w : Phase | ‖position w - ζ‖ ≤ a ∧
          ‖position (D.flow.Φ (s + u) s w) - x₁‖ ≤ b} ≤ ENNReal.ofReal (C * visitBound2 a b u))
    {s r h u v : ℝ} (hs : s ∈ Icc (0 : ℝ) D.T) (hr : 0 < r) (hh1 : h ≤ 1) (hhu : h ≤ u₀)
    (hu : u ∈ Icc (0 : ℝ) h) (hv : v ∈ Icc (0 : ℝ) h) (huv : u ≤ v) (z : Phase) :
    vlasovMeasure (D.F N) s (shgVis D.T D.flow.Φ s r z u ∩ shgVis D.T D.flow.Φ s r z v) ≤
      ENNReal.ofReal (C * visitBound2 (2 * r) (2 * r) (v - u)) := by
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval D.T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  have hσI : s + u ∈ profileTimeInterval D.T := ⟨by linarith [hs.1, hu.1], by
    linarith [hs.2, hu.2]⟩
  have hvI : s + v ∈ profileTimeInterval D.T := ⟨by linarith [hs.1, hv.1], by
    linarith [hs.2, hv.2]⟩
  rw [shgVis_eq D.hT hs hh1 hu, shgVis_eq D.hT hs hh1 hv]
  set σ : ℝ := s + u with hσ
  set δ : ℝ := v - u with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  have hδu : δ ≤ u₀ := by rw [hδ]; linarith [hu.1, hv.2]
  have hσδ : σ + δ ∈ profileTimeInterval D.T := by
    rw [hσ, hδ, show s + u + (v - u) = s + v by ring]; exact hvI
  -- measure preservation of `Φ_{σ,s}`
  have hpres := hpush N hN s hs' σ hσI
  have hcomp : ∀ w : Phase, D.flow.Φ (σ + δ) σ (D.flow.Φ σ s w) = D.flow.Φ (s + v) s w := by
    intro w
    rw [hσ, hδ, show s + u + (v - u) = s + v by ring]
    exact D.frame.characteristics.composition (s + v) hvI (s + u) hσI s hs' w
  set E : Set Phase := {w : Phase | ‖position (D.flow.Φ σ s z) - position w‖ ≤ 2 * r ∧
    ‖position (D.flow.Φ (s + v) s z) - position (D.flow.Φ (σ + δ) σ w)‖ ≤ 2 * r} with hE
  have hEmeas : MeasurableSet E := by
    have hc1 : Continuous (fun w : Phase => ‖position (D.flow.Φ σ s z) - position w‖) :=
      continuous_norm.comp (continuous_const.sub continuous_fst)
    have hc2 : Continuous (fun w : Phase => ‖position (D.flow.Φ (s + v) s z) - position (D.flow.Φ (σ + δ) σ w)‖) :=
      continuous_norm.comp (continuous_const.sub (continuous_fst.comp
        (flow_two_time_continuous D.frame hσI hσδ)))
    exact (measurableSet_le hc1.measurable measurable_const).inter
      (measurableSet_le hc2.measurable measurable_const)
  have hpre : {w : Phase | ‖position (D.flow.Φ σ s z) - position (D.flow.Φ σ s w)‖ ≤ 2 * r} ∩
      {w : Phase | ‖position (D.flow.Φ (s + v) s z) - position (D.flow.Φ (s + v) s w)‖ ≤ 2 * r} =
      (D.flow.Φ σ s) ⁻¹' E := by
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, hE, hcomp]
  have hEE : E = {w : Phase | ‖position w - position (D.flow.Φ σ s z)‖ ≤ 2 * r ∧
      ‖position (D.flow.Φ (σ + δ) σ w) - position (D.flow.Φ (s + v) s z)‖ ≤ 2 * r} := by
    ext w
    simp only [hE, mem_ofPred_eq]
    rw [norm_sub_rev (position (D.flow.Φ σ s z)) (position w),
      norm_sub_rev (position (D.flow.Φ (s + v) s z)) (position (D.flow.Φ (σ + δ) σ w))]
  rw [hpre, hpres.measure_preimage hEmeas.nullMeasurableSet, hEE]
  exact hvis σ hσI δ hδ0 hδu hσδ (2 * r) (2 * r) (by positivity) (by positivity)
    (position (D.flow.Φ σ s z)) (position (D.flow.Φ (s + v) s z))

lemma cut_mix_pair_integral (D : CutTrial) {N : ℕ} (hN : 1 ≤ N)
    (hpush : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, ∀ t ∈ profileTimeInterval D.T,
      MeasurePreserving (D.flow.Φ t s) (vlasovMeasure (D.F N) s) (vlasovMeasure (D.F N) t))
    {C1 Cv u₀ : ℝ} (hC10 : 0 ≤ C1)
    (hCv0 : 0 ≤ Cv)
    (hC1 : ∀ r ∈ profileTimeInterval D.T, ∀ r' ∈ profileTimeInterval D.T,
      ∀ (x : Pos) (b : ℝ), 0 < b →
        vlasovMeasure (D.F N) r {w : Phase | ‖position (D.flow.Φ r' r w) - x‖ ≤ b} ≤
          ENNReal.ofReal (C1 * b ^ 3))
    (hvis : ∀ s ∈ profileTimeInterval D.T, ∀ u : ℝ, 0 ≤ u → u ≤ u₀ → s + u ∈ profileTimeInterval D.T →
      ∀ a b : ℝ, 0 < a → 0 < b → ∀ ζ x₁ : Pos,
        vlasovMeasure (D.F N) s {w : Phase | ‖position w - ζ‖ ≤ a ∧
          ‖position (D.flow.Φ (s + u) s w) - x₁‖ ≤ b} ≤ ENNReal.ofReal (Cv * visitBound2 a b u))
    {s r h : ℝ} (hs : s ∈ Icc (0 : ℝ) D.T) (hr : 0 < r) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hhu : h ≤ u₀) (hu₀ : u₀ ≤ 1) (z : Phase) :
    ∫⁻ q, vlasovMeasure (D.F N) s (shgVis D.T D.flow.Φ s r z q.1 ∩ shgVis D.T D.flow.Φ s r z q.2)
        ∂((volume.restrict (Ioc (0 : ℝ) h)).prod (volume.restrict (Ioc (0 : ℝ) h)))
      ≤ ENNReal.ofReal (3 * (C1 + Cv) * h * (2 * r) ^ 4) := by
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  have hC0 : 0 ≤ C1 + Cv := add_nonneg hC10 hCv0
  have hone : ∀ u : ℝ, vlasovMeasure (D.F N) s (shgVis D.T D.flow.Φ s r z u) ≤
      ENNReal.ofReal (C1 * (2 * r) ^ 3) :=
    fun u => shgVis_one hC1 hs' hr z u (micClamp_mem D.hT _)
  have hfin : ∀ q : ℝ × ℝ, vlasovMeasure (D.F N) s (shgVis D.T D.flow.Φ s r z q.1 ∩ shgVis D.T D.flow.Φ s r z q.2) ≠ ⊤ :=
    fun q => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((measure_mono inter_subset_left).trans (hone q.1))
  set p : ℝ → ℝ → ℝ := fun u v =>
    (vlasovMeasure (D.F N) s (shgVis D.T D.flow.Φ s r z u ∩ shgVis D.T D.flow.Φ s r z v)).toReal with hp
  have hcube : ∀ u ∈ Ioc (0 : ℝ) h, ∀ v ∈ Ioc (0 : ℝ) h, p u v ≤ (C1 + Cv) * (2 * r) ^ 3 := by
    intro u _ v _
    have h1 : vlasovMeasure (D.F N) s (shgVis D.T D.flow.Φ s r z u ∩ shgVis D.T D.flow.Φ s r z v) ≤
        ENNReal.ofReal (C1 * (2 * r) ^ 3) :=
      (measure_mono inter_subset_left).trans (hone u)
    have h2 : (vlasovMeasure (D.F N) s (shgVis D.T D.flow.Φ s r z u ∩ shgVis D.T D.flow.Φ s r z v)).toReal ≤
        C1 * (2 * r) ^ 3 := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    show (vlasovMeasure (D.F N) s (shgVis D.T D.flow.Φ s r z u ∩ shgVis D.T D.flow.Φ s r z v)).toReal ≤ _
    refine h2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hpair_le : ∀ u ∈ Icc (0 : ℝ) h, ∀ v ∈ Icc (0 : ℝ) h, u ≤ v →
      vlasovMeasure (D.F N) s (shgVis D.T D.flow.Φ s r z u ∩ shgVis D.T D.flow.Φ s r z v) ≤
        ENNReal.ofReal (Cv * visitBound2 (2 * r) (2 * r) (v - u)) :=
    fun u hu v hv huv => cut_mix_visit_pair D hN hpush hCv0 hu₀ hvis hs hr hh1 hhu hu hv huv z
  -- the two-time bound for ordered times
  have hord : ∀ u ∈ Icc (0 : ℝ) h, ∀ v ∈ Icc (0 : ℝ) h, u < v →
      vlasovMeasure (D.F N) s (shgVis D.T D.flow.Φ s r z u ∩ shgVis D.T D.flow.Φ s r z v) ≤
        ENNReal.ofReal (Cv * ((2 * r) ^ 3 * (2 * r) ^ 3 / (v - u) ^ 3)) := by
    intro u hu v hv huv
    refine (hpair_le u hu v hv huv.le).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (shg_visitBound2_ratio (by linarith)) hCv0
  have hratio : ∀ u ∈ Ioc (0 : ℝ) h, ∀ v ∈ Ioc (0 : ℝ) h, u ≠ v →
      p u v ≤ (C1 + Cv) * ((2 * r) ^ 6 / |u - v| ^ 3) := by
    intro u hu v hv huv
    have hu' : u ∈ Icc (0 : ℝ) h := ⟨hu.1.le, hu.2⟩
    have hv' : v ∈ Icc (0 : ℝ) h := ⟨hv.1.le, hv.2⟩
    have hY0 : 0 ≤ (2 * r) ^ 6 / |u - v| ^ 3 := by positivity
    have hkey : vlasovMeasure (D.F N) s (shgVis D.T D.flow.Φ s r z u ∩ shgVis D.T D.flow.Φ s r z v) ≤
        ENNReal.ofReal (Cv * ((2 * r) ^ 6 / |u - v| ^ 3)) := by
      rcases lt_or_gt_of_ne huv with h1 | h1
      · have hab : |u - v| = v - u := by
          rw [abs_sub_comm, abs_of_pos (by linarith)]
        rw [hab]
        refine (hord u hu' v hv' h1).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [show (2 * r) ^ 6 = (2 * r) ^ 3 * (2 * r) ^ 3 by ring]
      · have hab : |u - v| = u - v := abs_of_pos (by linarith)
        rw [hab, inter_comm]
        refine (hord v hv' u hu' h1).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [show (2 * r) ^ 6 = (2 * r) ^ 3 * (2 * r) ^ 3 by ring]
    show (vlasovMeasure (D.F N) s (shgVis D.T D.flow.Φ s r z u ∩ shgVis D.T D.flow.Φ s r z v)).toReal ≤ _
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hkey).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hY0
  have hlin := lintegral_timePair_le_of_min_bound_gen (p := p) (a := 2 * r) (a0 := 0) (b0 := h)
    (C := C1 + Cv) (by positivity) hh0 hC0 (fun u v => ENNReal.toReal_nonneg) hcube hratio
  have hconv : ∫⁻ q, vlasovMeasure (D.F N) s (shgVis D.T D.flow.Φ s r z q.1 ∩ shgVis D.T D.flow.Φ s r z q.2)
      ∂((volume.restrict (Ioc (0 : ℝ) h)).prod (volume.restrict (Ioc (0 : ℝ) h))) =
      ∫⁻ q, ENNReal.ofReal (p q.1 q.2)
        ∂((volume.restrict (Ioc (0 : ℝ) h)).prod (volume.restrict (Ioc (0 : ℝ) h))) :=
    lintegral_congr fun q => (ENNReal.ofReal_toReal (hfin q)).symm
  rw [hconv]
  refine hlin.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [sub_zero]

end RieszChaos.ProofsB
