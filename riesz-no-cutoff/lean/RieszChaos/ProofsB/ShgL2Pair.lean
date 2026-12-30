module

public import RieszChaos.ProofsB.ShgL2Vis
public import RieszChaos.ProofsB.ShellTime

/-!
# Time-pair integral of the visit measure (M1 L², TeX eq:visits)

`∫∫_{(0,h)²} μ_s(A_u ∩ A_v) du dv ≤ 3 C h (2r)⁴`, from the one-time bound `μ_s(A_u) ≤ C (2r)³`
and the two-time bound `μ_s(A_u ∩ A_v) ≤ C (2r)⁶ / |u-v|³`, via
`lintegral_timePair_le_of_min_bound_gen`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

lemma shg_visitBound2_ratio {a b δ : ℝ} (hδ : 0 < δ) :
    visitBound2 a b δ ≤ a ^ 3 * b ^ 3 / δ ^ 3 := by
  unfold visitBound2
  rw [if_neg hδ.ne']
  exact (min_le_right _ _).trans (min_le_right _ _)

/-- The double time integral of the two-time visit measure on `(0,h)²`. -/
lemma shg_pair_integral {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) {C1 Cv u₀ : ℝ} (hC10 : 0 ≤ C1)
    (hCv0 : 0 ≤ Cv)
    (hC1 : ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
      ∀ (x : Pos) (b : ℝ), 0 < b →
        vlasovMeasure f r {w : Phase | ‖position (Φ r' r w) - x‖ ≤ b} ≤
          ENNReal.ofReal (C1 * b ^ 3))
    (hvis : ∀ s ∈ profileTimeInterval T, ∀ u : ℝ, 0 ≤ u → u ≤ u₀ → s + u ∈ profileTimeInterval T →
      ∀ a b : ℝ, 0 < a → 0 < b → ∀ ζ x₁ : Pos,
        vlasovMeasure f s {w : Phase | ‖position w - ζ‖ ≤ a ∧
          ‖position (Φ (s + u) s w) - x₁‖ ≤ b} ≤ ENNReal.ofReal (Cv * visitBound2 a b u))
    {s r h : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (hr : 0 < r) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hhu : h ≤ u₀) (hu₀ : u₀ ≤ 1) (z : Phase) :
    ∫⁻ q, vlasovMeasure f s (shgVis T Φ s r z q.1 ∩ shgVis T Φ s r z q.2)
        ∂((volume.restrict (Ioc (0 : ℝ) h)).prod (volume.restrict (Ioc (0 : ℝ) h)))
      ≤ ENNReal.ofReal (3 * (C1 + Cv) * h * (2 * r) ^ 4) := by
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hC0 : 0 ≤ C1 + Cv := add_nonneg hC10 hCv0
  have hone : ∀ u : ℝ, vlasovMeasure f s (shgVis T Φ s r z u) ≤
      ENNReal.ofReal (C1 * (2 * r) ^ 3) :=
    fun u => shgVis_one hC1 hs' hr z u (micClamp_mem hT _)
  have hfin : ∀ q : ℝ × ℝ, vlasovMeasure f s (shgVis T Φ s r z q.1 ∩ shgVis T Φ s r z q.2) ≠ ⊤ :=
    fun q => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((measure_mono inter_subset_left).trans (hone q.1))
  set p : ℝ → ℝ → ℝ := fun u v =>
    (vlasovMeasure f s (shgVis T Φ s r z u ∩ shgVis T Φ s r z v)).toReal with hp
  have hcube : ∀ u ∈ Ioc (0 : ℝ) h, ∀ v ∈ Ioc (0 : ℝ) h, p u v ≤ (C1 + Cv) * (2 * r) ^ 3 := by
    intro u _ v _
    have h1 : vlasovMeasure f s (shgVis T Φ s r z u ∩ shgVis T Φ s r z v) ≤
        ENNReal.ofReal (C1 * (2 * r) ^ 3) :=
      (measure_mono inter_subset_left).trans (hone u)
    have h2 : (vlasovMeasure f s (shgVis T Φ s r z u ∩ shgVis T Φ s r z v)).toReal ≤
        C1 * (2 * r) ^ 3 := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    show (vlasovMeasure f s (shgVis T Φ s r z u ∩ shgVis T Φ s r z v)).toReal ≤ _
    refine h2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hpair_le : ∀ u ∈ Icc (0 : ℝ) h, ∀ v ∈ Icc (0 : ℝ) h, u ≤ v →
      vlasovMeasure f s (shgVis T Φ s r z u ∩ shgVis T Φ s r z v) ≤
        ENNReal.ofReal (Cv * visitBound2 (2 * r) (2 * r) (v - u)) :=
    fun u hu v hv huv => shgVis_pair hT hframe hCv0 hu₀ hvis hs hr hh1 hhu hu hv huv z
  -- the two-time bound for ordered times
  have hord : ∀ u ∈ Icc (0 : ℝ) h, ∀ v ∈ Icc (0 : ℝ) h, u < v →
      vlasovMeasure f s (shgVis T Φ s r z u ∩ shgVis T Φ s r z v) ≤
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
    have hkey : vlasovMeasure f s (shgVis T Φ s r z u ∩ shgVis T Φ s r z v) ≤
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
    show (vlasovMeasure f s (shgVis T Φ s r z u ∩ shgVis T Φ s r z v)).toReal ≤ _
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hkey).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hY0
  have hlin := lintegral_timePair_le_of_min_bound_gen (p := p) (a := 2 * r) (a0 := 0) (b0 := h)
    (C := C1 + Cv) (by positivity) hh0 hC0 (fun u v => ENNReal.toReal_nonneg) hcube hratio
  have hconv : ∫⁻ q, vlasovMeasure f s (shgVis T Φ s r z q.1 ∩ shgVis T Φ s r z q.2)
      ∂((volume.restrict (Ioc (0 : ℝ) h)).prod (volume.restrict (Ioc (0 : ℝ) h))) =
      ∫⁻ q, ENNReal.ofReal (p q.1 q.2)
        ∂((volume.restrict (Ioc (0 : ℝ) h)).prod (volume.restrict (Ioc (0 : ℝ) h))) :=
    lintegral_congr fun q => (ENNReal.ofReal_toReal (hfin q)).symm
  rw [hconv]
  refine hlin.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [sub_zero]

end RieszChaos.ProofsB
