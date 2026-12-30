module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.CentralDiagArith
public import ChaosF.Section5.Proofs.CoefDyadicCap
public import ChaosF.Section4.Proofs.FreeFlightMass

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal

/-- One-time spatial mass in arbitrary marked coordinates. -/
theorem central_visit_one_mass {T pad Cf cf : ℝ} {f : ℝ→Phase→ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ→ℝ→Phase→Phase} (hφ : ReferenceFlow T pad f φ) {a u r : ℝ}
    (ha : a∈paddedWindow T pad) (hu : u∈paddedWindow T pad) (hr : 0<r) (z : Phase) :
    (∫ z',if im_R φ a z z' u≤r then (1:ℝ) else 0 ∂markLaw f a)≤coarseMassK Cf cf*r^3 := by
  let X := {w : Phase | ‖(φ u a z).1-w.1‖≤r}
  have hm : MeasurableSet X := measurableSet_le ((continuous_const.sub continuous_fst).norm.measurable) measurable_const
  have he : (fun z'=>if im_R φ a z z' u≤r then (1:ℝ) else 0)=
      (φ u a ⁻¹' X).indicator 1 := by
        funext w
        by_cases h : im_R φ a z w u≤r
        · rw [if_pos h,Set.indicator_of_mem (show w∈φ u a ⁻¹' X from h)]
          rfl
        · rw [if_neg h,Set.indicator_of_notMem (show w∉φ u a ⁻¹' X from h)]
  rw [he,integral_indicator_one (hm.preimage (im_slice_cont hφ ha hu).measurable)]
  have he' : markLaw f a (φ u a ⁻¹' X)=markLaw f u X := by
    rw [←Measure.map_apply (im_slice_cont hφ ha hu).measurable hm,im_map hf hφ hu ha]
  change (markLaw f a (φ u a ⁻¹' X)).toReal≤_
  rw [he']
  have h := free_ball_mass hf hu (φ u a z).1 0 r hr
  simp only [zero_smul,add_zero] at h
  exact ENNReal.toReal_le_of_le_ofReal (by positivity [coarseMassK_nonneg Cf cf hf.C_pos.le]) h

/-- Mixed past dyadic force and future ball indicator. The past
dyadic index is summed with its true mixed mass, not with a uniform
conditional second-moment loss. -/
theorem central_diag_dyadic_mean {T pad Cf cf : ℝ} {f : ℝ→Phase→ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ→ℝ→Phase→Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0≤B)
    (H2 : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow T pad → s ∈ paddedWindow T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(φ s t w).1 - (φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3)))
    {a u v r : ℝ} (ha : a∈paddedWindow T pad) (hu : u∈paddedWindow T pad)
    (hv : v∈paddedWindow T pad) (huv : u<v) (hvu : v-u≤u₀) (hr : 0<r)
    (K : ℕ) (z : Phase) :
    (∫ z',im_A K φ a z z' u*(if im_R φ a z z' v≤r then (1:ℝ) else 0) ∂markLaw f a)≤
      16*B*K*r^3/(r+(v-u))^2 := by
  let μ := markLaw f a
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData a ha).1
  let F := fun w : Phase=>if im_R φ a z w v≤r then (1:ℝ) else 0
  let G := fun (k : ℕ) (w : Phase)=>if im_R φ a z w u≤(1/2:ℝ)^k then (1:ℝ) else 0
  have hFm : Measurable F := measurable_const.piecewise (measurableSet_le (ie_R_cont hφ ha hv z).measurable measurable_const) measurable_const
  have hGm (k : ℕ) : Measurable (G k) := measurable_const.piecewise (measurableSet_le (ie_R_cont hφ ha hu z).measurable measurable_const) measurable_const
  have hF (w : Phase) : 0≤F w ∧ F w≤1 := by unfold F; split <;> norm_num
  have hG (k : ℕ) (w : Phase) : 0≤G k w ∧ G k w≤1 := by unfold G; split <;> norm_num
  have hi (k : ℕ) : Integrable (fun w=> (4:ℝ)^(k+1)*(G k w*F w)) μ :=
    (visit_integrable_bounded μ _ ((hGm k).mul hFm) 1 (fun w=>⟨mul_nonneg (hG k w).1 (hF w).1,
      (mul_le_mul (hG k w).2 (hF w).2 (hF w).1 zero_le_one).trans_eq (by ring)⟩)).const_mul _
  have he (w : Phase) : im_A K φ a z w u*F w=∑ k∈range K,(4:ℝ)^(k+1)*(G k w*F w) := by
    unfold im_A
    rw [sum_mul]
    apply sum_congr rfl
    intro k _
    unfold G
    split <;> ring
  change (∫ w,im_A K φ a z w u*F w ∂μ)≤_
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _=>hi k)]
  calc
    _ ≤ ∑ _k∈range K,16*B*r^3/(r+(v-u))^2 := by
      apply sum_le_sum
      intro k _
      rw [integral_const_mul]
      let y := (1/2:ℝ)^k
      have hy : 0<y := by dsimp [y]; positivity
      have hmass := ie_pair_real hf hφ hB H2 ha hu hv huv hvu hy hr z
      have hh := central_diag_dyadic_bound y r (v-u) hy hr (by linarith)
      have hmass' : (∫ w,G k w*F w ∂μ)≤B*(4*r^3/(r+(v-u))^2*y^2) := hmass.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp hh) hB)
      refine (mul_le_mul_of_nonneg_left hmass' (by positivity)).trans_eq ?_
      change (4:ℝ)^(k+1)*(B*(4*r^3/(r+(v-u))^2*y^2))=_
      calc
        _ = ((4:ℝ)^(k+1)*y^2)*(B*(4*r^3/(r+(v-u))^2)) := by ring
        _ = _ := by rw [show (4:ℝ)^(k+1)*y^2=4 from ie_weight k]; ring
    _ = _ := by simp [sum_const,nsmul_eq_mul]; ring

end ChaosF.Proofs
