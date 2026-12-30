module

public import RieszChaos.ProofsB.Lead.CrsDefs
public import RieszChaos.ProofsB.Lead.CrsLayer
public import RieszChaos.ProofsB.Lead.CrsFlow
public import RieszChaos.ProofsB.Lead.CrpPhys
public import RieszChaos.ProofsB.Lead.CrpBound
public import RieszChaos.ProofsB.Lead.CrpBad
public import RieszChaos.ProofsB.Lead.CrpBad2

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

/-- The physical set where the rescaled pair is not in the good region (time `r` variables). -/
noncomputable def crpE (Φ : ℝ → ℝ → Phase → Phase) (r h ρ : ℝ) : Set (Phase × Phase) :=
  {q | crpPd q ≤ ρ * h} ∪ {q | h / ρ ≤ crpPd q} ∪ {q | crpPd2 Φ r h q ≤ 3 * ρ * h}

lemma crpE_measurable {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) {r h : ℝ} (hr : r ∈ softTimeInterval T0)
    (hrh : r + h ∈ softTimeInterval T0) (ρ : ℝ) :
    MeasurableSet (crpE Φ r h ρ) :=
  ((measurableSet_le crpPd_measurable measurable_const).union
    (measurableSet_le measurable_const crpPd_measurable)).union
    (measurableSet_le (crpPd2_measurable hΦ hT0 hr hrh) measurable_const)

/-- Geometric inclusion: outside the good set, the physical pair lies in `crpE`. -/
lemma crp_bad_mem {Φ : ℝ → ℝ → Phase → Phase} {r h ρ Cd : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hCd : Cd * h ≤ ρ)
    (hdisp : ∀ z z' : Phase, ‖((Φ (r + h) r z).1 - (Φ (r + h) r z').1) -
        ((z.1 - z'.1) + (r + h - r) • (z.2 - z'.2))‖ ≤ Cd * (r + h - r) ^ 2)
    (p : CrsVar) (hp : p ∉ crsGood ρ) : crp_T h p ∈ crpE Φ r h ρ := by
  have hsub : r + h - r = h := by ring
  simp only [hsub] at hdisp
  have key : ‖p.2.2‖ ≤ ρ ∨ ρ⁻¹ ≤ ‖p.2.2‖ ∨ ‖p.2.2 + (p.1.2 - p.2.1)‖ ≤ 2 * ρ := by
    by_contra hcon
    push_neg at hcon
    exact hp (show ρ < ‖p.2.2‖ ∧ ‖p.2.2‖ < ρ⁻¹ ∧ 2 * ρ < ‖p.2.2 + (p.1.2 - p.2.1)‖ from
      ⟨hcon.1, hcon.2.1, hcon.2.2⟩)
  have hTp1 : crpPd (crp_T h p) = h * ‖p.2.2‖ := by
    show ‖p.1.1 - (p.1.1 - h • p.2.2)‖ = h * ‖p.2.2‖
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hh.le]
  unfold crpE
  simp only [Set.mem_union, Set.mem_setOf_eq]
  rcases key with k1 | k2 | k3
  · left; left
    rw [hTp1]
    rw [mul_comm ρ h]
    exact mul_le_mul_of_nonneg_left k1 hh.le
  · left; right
    rw [hTp1, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left k2 hh.le
  · right
    have e := hdisp (crp_T h p).1 (crp_T h p).2
    have e2 : ((crp_T h p).1.1 - (crp_T h p).2.1) + h • ((crp_T h p).1.2 - (crp_T h p).2.2) =
        h • (p.2.2 + (p.1.2 - p.2.1)) := by
      show (p.1.1 - (p.1.1 - h • p.2.2)) + h • (p.1.2 - p.2.1) = h • (p.2.2 + (p.1.2 - p.2.1))
      rw [sub_sub_cancel, smul_add]
    rw [e2] at e
    have hn : ‖h • (p.2.2 + (p.1.2 - p.2.1))‖ = h * ‖p.2.2 + (p.1.2 - p.2.1)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hh.le]
    have htri : ‖(Φ (r + h) r (crp_T h p).1).1 - (Φ (r + h) r (crp_T h p).2).1‖ ≤
        ‖(Φ (r + h) r (crp_T h p).1).1 - (Φ (r + h) r (crp_T h p).2).1 - h • (p.2.2 + (p.1.2 - p.2.1))‖ +
          ‖h • (p.2.2 + (p.1.2 - p.2.1))‖ := by
      have := norm_add_le
        ((Φ (r + h) r (crp_T h p).1).1 - (Φ (r + h) r (crp_T h p).2).1 - h • (p.2.2 + (p.1.2 - p.2.1)))
        (h • (p.2.2 + (p.1.2 - p.2.1)))
      simpa using this
    have hCd2 : Cd * h ^ 2 ≤ ρ * h := by
      have := mul_le_mul_of_nonneg_right hCd hh.le
      nlinarith
    have hk : h * ‖p.2.2 + (p.1.2 - p.2.1)‖ ≤ h * (2 * ρ) := mul_le_mul_of_nonneg_left k3 hh.le
    show ‖position (Φ (r + h) r (crp_T h p).1) - position (Φ (r + h) r (crp_T h p).2)‖ ≤ 3 * ρ * h
    change ‖(Φ (r + h) r (crp_T h p).1).1 - (Φ (r + h) r (crp_T h p).2).1‖ ≤ 3 * ρ * h
    linarith [htri, hn, e, hk, hCd2]

/-- Pointwise indicator bound: the bad-set indicator of the physical kernel is at most `4 B^2` times the layer weights. -/
lemma crp_E_pointwise {χ : ℝ → ℝ} {d : ℝ} (hχ : SmoothCutoff χ) (hd : 0 < d)
    {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {T0 : ℝ} {r h ρ B : ℝ}
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hB : ∀ z : Phase, ‖velocityScore f r z‖ ≤ B)
    (hB' : ∀ z : Phase, ‖velocityScore f (r + h) z‖ ≤ B) (hr : r ∈ softTimeInterval T0)
    (hrh : r + h ∈ softTimeInterval T0) (z : Phase × Phase) :
    (crpE Φ r h ρ).indicator (fun q : Phase × Phase => ENNReal.ofReal |crpR χ d f Φ r h q.1 q.2|)
        (Φ r 0 z.1, Φ r 0 z.2) ≤
      ENNReal.ofReal (4 * B ^ 2) *
        ({ω : Phase × Phase | crpD Φ r ω ≤ ρ * h}.indicator
            (fun ω => ENNReal.ofReal ((crpD Φ r ω ^ 2)⁻¹ * (crpD Φ (r + h) ω ^ 2)⁻¹)) z +
          {ω : Phase × Phase | h / ρ ≤ crpD Φ r ω}.indicator
            (fun ω => ENNReal.ofReal ((crpD Φ r ω ^ 2)⁻¹ * (crpD Φ (r + h) ω ^ 2)⁻¹)) z +
          {ω : Phase × Phase | crpD Φ (r + h) ω ≤ 3 * ρ * h}.indicator
            (fun ω => ENNReal.ofReal ((crpD Φ r ω ^ 2)⁻¹ * (crpD Φ (r + h) ω ^ 2)⁻¹)) z) := by
  by_cases hq : (Φ r 0 z.1, Φ r 0 z.2) ∈ crpE Φ r h ρ
  · rw [indicator_of_mem hq]
    have hD2 : crpD Φ (r + h) z = crpPd2 Φ r h (Φ r 0 z.1, Φ r 0 z.2) := by
      exact crp_D2_eq hΦ hT0 hr hrh z
    have hsum : ENNReal.ofReal ((crpD Φ r z ^ 2)⁻¹ * (crpD Φ (r + h) z ^ 2)⁻¹) ≤
        {ω : Phase × Phase | crpD Φ r ω ≤ ρ * h}.indicator
            (fun ω => ENNReal.ofReal ((crpD Φ r ω ^ 2)⁻¹ * (crpD Φ (r + h) ω ^ 2)⁻¹)) z +
          {ω : Phase × Phase | h / ρ ≤ crpD Φ r ω}.indicator
            (fun ω => ENNReal.ofReal ((crpD Φ r ω ^ 2)⁻¹ * (crpD Φ (r + h) ω ^ 2)⁻¹)) z +
          {ω : Phase × Phase | crpD Φ (r + h) ω ≤ 3 * ρ * h}.indicator
            (fun ω => ENNReal.ofReal ((crpD Φ r ω ^ 2)⁻¹ * (crpD Φ (r + h) ω ^ 2)⁻¹)) z := by
      unfold crpE at hq
      simp only [Set.mem_union, Set.mem_setOf_eq] at hq
      rcases hq with (h1 | h2) | h3
      · have hz1 : z ∈ {ω : Phase × Phase | crpD Φ r ω ≤ ρ * h} := h1
        refine (le_of_eq (indicator_of_mem hz1 (fun ω => ENNReal.ofReal ((crpD Φ r ω ^ 2)⁻¹ * (crpD Φ (r + h) ω ^ 2)⁻¹))).symm).trans ?_
        exact le_trans le_self_add le_self_add
      · have hz2 : z ∈ {ω : Phase × Phase | h / ρ ≤ crpD Φ r ω} := h2
        refine (le_of_eq (indicator_of_mem hz2 (fun ω => ENNReal.ofReal ((crpD Φ r ω ^ 2)⁻¹ * (crpD Φ (r + h) ω ^ 2)⁻¹))).symm).trans ?_
        exact le_trans le_add_self le_self_add
      · have hz3 : z ∈ {ω : Phase × Phase | crpD Φ (r + h) ω ≤ 3 * ρ * h} := by
          show crpD Φ (r + h) z ≤ 3 * ρ * h
          rw [hD2]; exact h3
        refine (le_of_eq (indicator_of_mem hz3 (fun ω => ENNReal.ofReal ((crpD Φ r ω ^ 2)⁻¹ * (crpD Φ (r + h) ω ^ 2)⁻¹))).symm).trans ?_
        exact le_add_self
    exact (crp_H_bound hχ hd hΦ hT0 hB hB' hr hrh z).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  · rw [indicator_of_notMem hq]
    exact zero_le

end RieszChaos.ProofsB
