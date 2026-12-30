module

public import RieszChaos.ProofsB.Lead.CrsDefs
public import RieszChaos.ProofsB.Lead.CrsLayer
public import RieszChaos.ProofsB.Lead.CrsFlow
public import RieszChaos.ProofsB.Lead.CrpPhys
public import RieszChaos.ProofsB.SoftVisitBounds

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Position distance of the pulled-back pair at time `t` (the layer-cake variable). -/
noncomputable def crpD (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (q : Phase × Phase) : ℝ :=
  ‖position (Φ t 0 q.1) - position (Φ t 0 q.2)‖

lemma crpD_nonneg (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (q : Phase × Phase) :
    0 ≤ crpD Φ t q := norm_nonneg _

lemma crpD_measurable {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (crpD Φ t) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hc : Continuous (fun z : Phase => Φ t 0 z) := crp_flow_cont hΦ hT0 ht h0
  have c1 : Continuous (fun q : Phase × Phase => Φ t 0 q.1) := hc.comp continuous_fst
  have c2 : Continuous (fun q : Phase × Phase => Φ t 0 q.2) := hc.comp continuous_snd
  exact (continuous_norm.comp ((continuous_fst.comp c1).sub (continuous_fst.comp c2))).measurable

/-- Combination of two bounds by `C1 m1` and `C2 m2` into one by `C min(m1, m2)`. -/
lemma crp_min_comb {P : ℝ≥0∞} {m1 m2 c1 c2 C : ℝ} (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2)
    (hc1 : c1 ≤ C) (hc2 : c2 ≤ C)
    (h1 : P ≤ ENNReal.ofReal (c1 * m1)) (h2 : P ≤ ENNReal.ofReal (c2 * m2)) :
    P ≤ ENNReal.ofReal (C * min m1 m2) := by
  rcases le_total m1 m2 with h | h
  · rw [min_eq_left h]
    exact h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc1 hm1))
  · rw [min_eq_right h]
    exact h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc2 hm2))

/-- Mixed case: one radius is at most one and the other at least one. -/
lemma crp_mixed {P : ℝ≥0∞} {m1 m2 c1 C : ℝ} (hm1 : 0 ≤ m1) (hc1 : c1 ≤ C)
    (hle : m1 ≤ m2) (h1 : P ≤ ENNReal.ofReal (c1 * m1)) :
    P ≤ ENNReal.ofReal (C * min m1 m2) := by
  rw [min_eq_left hle]
  exact h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc1 hm1))

/-- The pair-visit hypothesis of the layer-cake lemmas, for `μ₀ ⊗ μ₀` and short time separation. -/
theorem crp_pair_bound {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ softTimeInterval T0, ∀ h : ℝ, 0 < h → h ≤ 1 → L * h ^ 2 ≤ 1 →
        r + h ∈ softTimeInterval T0 → ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b →
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))
            {p : Phase × Phase | crpD Φ r p ≤ a ∧ crpD Φ (r + h) p ≤ b} ≤
          ENNReal.ofReal (C * min (min (a ^ 3) (b ^ 3)) (a ^ 3 * b ^ 3 / h ^ 3)) := by
    obtain ⟨L, hL0, hTay⟩ := svb_trajectory_position_taylor hb hΦ
    obtain ⟨C1, hC1, hcub⟩ := svb_visit_bound_pair_two_radius_cubes hb hΦ
    obtain ⟨C2, hC2, hrat⟩ := svb_visit_bound_pair_two_radius_ratio hb hΦ L hL0 hTay
    refine ⟨L, hL0, max (max C1 C2) 1, le_max_of_le_left (le_max_of_le_left hC1), ?_⟩
    intro r hr h hh h1 hLh hrh a ha b hb'
    haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
      svb_soft_isProbabilityMeasure_vlasovMeasure_zero hb (le_trans hr.1 hr.2)
    have hC1' : C1 ≤ max (max C1 C2) 1 := le_max_of_le_left (le_max_left _ _)
    have hC2' : C2 ≤ max (max C1 C2) 1 := le_max_of_le_left (le_max_right _ _)
    have hC1one : (1 : ℝ) ≤ max (max C1 C2) 1 := le_max_right _ _
    set C := max (max C1 C2) 1 with hCdef
    have hcube := hcub r hr (r + h) hrh a ha b hb'
    have hm1 : 0 ≤ min (a ^ 3) (b ^ 3) := le_min (by positivity) (by positivity)
    have hm2 : 0 ≤ a ^ 3 * b ^ 3 / h ^ 3 := by positivity
    have habs : |r + h - r| = h := by
      rw [show r + h - r = h by ring]
      exact abs_of_pos hh
    have hne : r ≠ r + h := by intro e; linarith
    have hLs : L * |r + h - r| ^ 2 ≤ 1 := by rw [habs]; exact hLh
    have hpos3 : (0 : ℝ) < h ^ 3 := by positivity
    rcases le_total a 1 with ha1 | ha1 <;> rcases le_total b 1 with hb1 | hb1
    · -- both radii at most one: both bounds
      have hratio := hrat r hr (r + h) hrh hne hLs a ha ha1 b hb' hb1
      rw [habs] at hratio
      exact crp_min_comb hm1 hm2 hC1' hC2' hcube hratio
    · -- `a ≤ 1 ≤ b`: the cube bound at `a³`
      have hle : min (a ^ 3) (b ^ 3) ≤ a ^ 3 * b ^ 3 / h ^ 3 := by
        rw [le_div_iff₀ hpos3]
        have hmin : min (a ^ 3) (b ^ 3) ≤ a ^ 3 := min_le_left _ _
        have hb3 : h ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hh.le (by linarith) 3
        have ha3 : 0 ≤ a ^ 3 := by positivity
        have hmin' : min (a ^ 3) (b ^ 3) ≤ a ^ 3 := hmin
        have : min (a ^ 3) (b ^ 3) * h ^ 3 ≤ min (a ^ 3) (b ^ 3) * b ^ 3 :=
          mul_le_mul_of_nonneg_left hb3 hm1
        have hmb : min (a ^ 3) (b ^ 3) ≤ b ^ 3 := min_le_right _ _
        have hmm : min (a ^ 3) (b ^ 3) * b ^ 3 ≤ a ^ 3 * b ^ 3 :=
          mul_le_mul_of_nonneg_right hmin (by positivity)
        linarith
      exact crp_mixed hm1 hC1' hle hcube
    · -- `b ≤ 1 ≤ a`: symmetric
      have hle : min (a ^ 3) (b ^ 3) ≤ a ^ 3 * b ^ 3 / h ^ 3 := by
        rw [le_div_iff₀ hpos3]
        have ha3 : h ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hh.le (by linarith) 3
        have hmb : min (a ^ 3) (b ^ 3) ≤ b ^ 3 := min_le_right _ _
        have hmm : min (a ^ 3) (b ^ 3) * h ^ 3 ≤ min (a ^ 3) (b ^ 3) * a ^ 3 :=
          mul_le_mul_of_nonneg_left ha3 hm1
        have hma : min (a ^ 3) (b ^ 3) ≤ a ^ 3 := min_le_left _ _
        have hmm2 : min (a ^ 3) (b ^ 3) * a ^ 3 ≤ b ^ 3 * a ^ 3 :=
          mul_le_mul_of_nonneg_right hmb (by positivity)
        nlinarith
      exact crp_mixed hm1 hC1' hle hcube
    · -- both radii at least one: the probability bound
      have hle : (1 : ℝ) ≤ min (min (a ^ 3) (b ^ 3)) (a ^ 3 * b ^ 3 / h ^ 3) := by
        refine le_min (le_min ?_ ?_) ?_
        · exact one_le_pow₀ ha1
        · exact one_le_pow₀ hb1
        · rw [le_div_iff₀ hpos3]
          have h3 : h ^ 3 ≤ 1 := pow_le_one₀ hh.le h1
          nlinarith [pow_le_pow_left₀ (zero_le_one) ha1 3, pow_le_pow_left₀ (zero_le_one) hb1 3]
      have hP1 : ((vlasovMeasure f 0).prod (vlasovMeasure f 0))
            {p : Phase × Phase | crpD Φ r p ≤ a ∧ crpD Φ (r + h) p ≤ b} ≤ 1 := prob_le_one
      calc _ ≤ 1 := hP1
        _ ≤ ENNReal.ofReal (C * 1) := by
          rw [mul_one]
          exact ENNReal.one_le_ofReal.2 (by nlinarith)
        _ ≤ ENNReal.ofReal (C * min (min (a ^ 3) (b ^ 3)) (a ^ 3 * b ^ 3 / h ^ 3)) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_left hle (by linarith)

end RieszChaos.ProofsB
