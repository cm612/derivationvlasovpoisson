module
public import RepulsiveChaos.Fast.Metric.Admissible

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical Topology

theorem metric_supportGap_continuous {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center z : Space d) {R : ℝ} (hR : 0 ≤ R) :
    Continuous (fun ξ => supportGap φ center ξ z R) := by
  unfold supportGap
  exact (continuous_const.add (supportingCost_convex_lipschitz hφ center hR).2.continuous).sub
    (continuous_id.inner (𝕜:=ℝ) continuous_const)

theorem metric_levelSet_convex_compact {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R : ℝ} (hR : 0 ≤ R) {z : Space d} (hz : z ∈ Metric.closedBall center R)
    (s : ℝ) :
    Convex ℝ (levelSet φ center z R s) ∧ IsCompact (levelSet φ center z R s) := by
  let B := Metric.closedBall (0:Space d) 1
  have he : levelSet φ center z R s = B ∩ {ξ | supportGap φ center ξ z R ≤ s} := rfl
  rw [he]
  constructor
  · apply (convex_closedBall _ _).inter
    have h := (supportGap_facts hφ center hR hz).2.2
    have hh := h.convex_le s
    simpa using hh
  · exact (isCompact_closedBall _ _).inter_right
      (isClosed_le (metric_supportGap_continuous hφ center z hR) continuous_const)

theorem metric_slopes_levelSet {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R : ℝ} (hR : 0 ≤ R) {z : Space d} (hz : z ∈ Metric.closedBall center R)
    (s : ℝ) (hs : 0 ≤ s) : supportSlopes φ z ⊆ levelSet φ center z R s := by
  intro ξ hξ
  refine ⟨(supportSlopes_compact hφ z).2.2 hξ,?_⟩
  show supportGap φ center ξ z R ≤ s
  rw [(supportGap_facts hφ center hR hz).2.1 ξ hξ]
  exact hs

theorem metric_homothety_combo {d : ℕ} (ζ ξ : Space d) (r : ℝ) :
    AffineMap.homothety ζ r ξ = (1-r) • ζ+r • ξ := by
  rw [AffineMap.homothety_apply]
  change r • (ξ-ζ)+ζ = _
  rw [smul_sub,sub_smul,one_smul]
  abel

theorem metric_homothety_volume {d : ℕ} (ζ : Space d) (r : ℝ) (hr : 0 ≤ r) (S : Set (Space d)) :
    volume (AffineMap.homothety ζ r '' S) = ENNReal.ofReal (r^d)*volume S := by
  rw [Measure.addHaar_image_homothety,finrank_euclideanSpace_fin,abs_of_nonneg (pow_nonneg hr _)]

theorem metric_levelSet_contract {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R : ℝ} (hR : 0 ≤ R) {z : Space d} (hz : z ∈ Metric.closedBall center R)
    {ζ : Space d} (hζ : ζ ∈ supportSlopes φ z) {r S s : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hscale : r*S ≤ s) :
    AffineMap.homothety ζ r '' levelSet φ center z R S ⊆ levelSet φ center z R s := by
  rintro _ ⟨ξ,hξ,rfl⟩
  rw [metric_homothety_combo]
  have hζB := (supportSlopes_compact hφ z).2.2 hζ
  have hξB : ξ ∈ Metric.closedBall (0:Space d) 1 := hξ.1
  have hξS : supportGap φ center ξ z R ≤ S := hξ.2
  have hconv := (supportGap_facts hφ center hR hz).2.2
  have hh := hconv.2 (mem_univ ζ) (mem_univ ξ) (sub_nonneg.mpr hr') hr (by ring)
  dsimp only at hh
  rw [(supportGap_facts hφ center hR hz).2.1 ζ hζ] at hh
  simp only [smul_eq_mul,mul_zero,zero_add] at hh
  exact ⟨(convex_closedBall (0:Space d) 1) hζB hξB (sub_nonneg.mpr hr') hr (by ring),
    hh.trans ((mul_le_mul_of_nonneg_left hξS hr).trans hscale)⟩

theorem metric_levelSet_pos {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R : ℝ} (hR : 0 < R) {z : Space d} (hz : z ∈ Metric.closedBall center R)
    (s : ℝ) (hs : 0 < s) : 0 < volume (levelSet φ center z R s) := by
  obtain ⟨ζ,hζ⟩ := (supportSlopes_compact hφ z).1
  let r := min 1 (s/(4*R))
  have hr : 0 < r := lt_min zero_lt_one (div_pos hs (by positivity))
  have hr' : r ≤ 1 := min_le_left _ _
  have hscale : r*(4*R) ≤ s :=
    (le_div_iff₀ (by positivity : 0 < 4*R)).mp (min_le_right _ _)
  have he : Metric.closedBall (0:Space d) 1 ⊆ levelSet φ center z R (4*R) :=
    fun ξ hξ => ⟨hξ,((supportGap_facts hφ center hR.le hz).1 ξ hξ).2⟩
  have hh := metric_levelSet_contract hφ center hR.le hz hζ hr.le hr' hscale
  have hsub : AffineMap.homothety ζ r '' Metric.closedBall (0:Space d) 1 ⊆ levelSet φ center z R s :=
    (image_mono he).trans hh
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [metric_homothety_volume ζ r hr.le]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' (Metric.measure_closedBall_pos volume _ zero_lt_one).ne'

theorem metric_levelSet_scale {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R : ℝ} (hR : 0 < R) {z : Space d} (hz : z ∈ Metric.closedBall center R)
    (s : ℝ) (hs : 0 < s) (t : ℝ) (ht : 1 ≤ t) :
    volume (levelSet φ center z R (t*s)) ≤ ENNReal.ofReal (t^d)*volume (levelSet φ center z R s) := by
  obtain ⟨ζ,hζ⟩ := (supportSlopes_compact hφ z).1
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hscale : t⁻¹*(t*s) ≤ s := by rw [← mul_assoc,inv_mul_cancel₀ ht0.ne',one_mul]
  have hc := metric_levelSet_contract hφ center hR.le hz hζ (inv_nonneg.mpr ht0.le)
    (inv_le_one_of_one_le₀ ht) hscale
  have he : levelSet φ center z R (t*s) ⊆ AffineMap.homothety ζ t '' levelSet φ center z R s := by
    intro ξ hξ
    refine ⟨AffineMap.homothety ζ t⁻¹ ξ,hc (mem_image_of_mem _ hξ),?_⟩
    rw [AffineMap.homothety_apply,AffineMap.homothety_apply]
    change t • ((t⁻¹ • (ξ-ζ)+ζ)-ζ)+ζ = ξ
    rw [add_sub_cancel_right,smul_smul,mul_inv_cancel₀ ht0.ne',one_smul,sub_add_cancel]
  exact (measure_mono he).trans_eq (metric_homothety_volume ζ t ht0.le _)

theorem levelSet_facts {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R : ℝ} (hR : 0 < R) {z : Space d} (hz : z ∈ Metric.closedBall center R) :
    (∀ s, Convex ℝ (levelSet φ center z R s)) ∧ (∀ s, IsCompact (levelSet φ center z R s)) ∧
    (∀ s, 0 ≤ s → supportSlopes φ z ⊆ levelSet φ center z R s) ∧
    (∀ s, 0 < s → 0 < volume (levelSet φ center z R s)) ∧
    ∀ s, 0 < s → ∀ t : ℝ, 1 ≤ t →
      volume (levelSet φ center z R (t*s)) ≤ ENNReal.ofReal (t^d)*volume (levelSet φ center z R s) := by
  exact ⟨fun s => (metric_levelSet_convex_compact hφ center hR.le hz s).1,
    fun s => (metric_levelSet_convex_compact hφ center hR.le hz s).2,
    metric_slopes_levelSet hφ center hR.le hz,metric_levelSet_pos hφ center hR hz,
    metric_levelSet_scale hφ center hR hz⟩

end RepulsiveChaos
