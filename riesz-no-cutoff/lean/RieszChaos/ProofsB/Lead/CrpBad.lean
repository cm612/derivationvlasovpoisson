module

public import RieszChaos.ProofsB.Lead.CrsDefs
public import RieszChaos.ProofsB.Lead.CrsLayer
public import RieszChaos.ProofsB.Lead.CrsFlow
public import RieszChaos.ProofsB.Lead.CrpPhys
public import RieszChaos.ProofsB.Lead.CrpBound

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

lemma crp_rpow_neg_two (x : Pos) : ‖x‖ ^ (-2 : ℝ) = (‖x‖ ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _), Real.rpow_two]

lemma crp_norm_kernel_inv {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) (x : Pos) :
    ‖regularisedKernel 2 χ d x‖ ≤ (‖x‖ ^ 2)⁻¹ :=
  (norm_regularisedKernel_two_le hχ hd x).trans (crp_rpow_neg_two x).le

/-- Pointwise bound of the physical kernel product by the inverse squared distances. -/
lemma crp_R_pointwise {χ : ℝ → ℝ} {d : ℝ} (hχ : SmoothCutoff χ) (hd : 0 < d)
    {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {r h B : ℝ}
    (hB : ∀ z : Phase, ‖velocityScore f r z‖ ≤ B)
    (hB' : ∀ z : Phase, ‖velocityScore f (r + h) z‖ ≤ B) (Z Z' : Phase) :
    |crpR χ d f Φ r h Z Z'| ≤
      (2 * B * (‖position Z - position Z'‖ ^ 2)⁻¹) *
        (2 * B * (‖position (Φ (r + h) r Z) - position (Φ (r + h) r Z')‖ ^ 2)⁻¹) := by
  unfold crpR
  rw [abs_mul]
  have hA : ∀ w w' : Phase, ‖velocityScore f r w - velocityScore f r w'‖ ≤ 2 * B := by
    intro w w'
    have e := norm_sub_le (velocityScore f r w) (velocityScore f r w')
    linarith [hB w, hB w']
  have hA' : ∀ w w' : Phase, ‖velocityScore f (r + h) w - velocityScore f (r + h) w'‖ ≤ 2 * B := by
    intro w w'
    have e := norm_sub_le (velocityScore f (r + h) w) (velocityScore f (r + h) w')
    linarith [hB' w, hB' w']
  have hM : 0 ≤ (2 * B) := le_trans (norm_nonneg _) (hA Z Z')
  apply mul_le_mul
  · exact crp_inner_bound _ _ (hA Z Z') (crp_norm_kernel_inv hχ hd _)
  · exact crp_inner_bound _ _ (hA' _ _) (crp_norm_kernel_inv hχ hd _)
  · exact abs_nonneg _
  · exact mul_nonneg hM (by positivity)

/-- The composition identity for the second time, in the pulled-back variables. -/
lemma crp_D2_eq {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) {r h : ℝ} (hr : r ∈ softTimeInterval T0)
    (hrh : r + h ∈ softTimeInterval T0) (z : Phase × Phase) :
    ‖position (Φ (r + h) 0 z.1) - position (Φ (r + h) 0 z.2)‖ =
      ‖position (Φ (r + h) r (Φ r 0 z.1)) - position (Φ (r + h) r (Φ r 0 z.2))‖ := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  rw [hΦ.composition (r + h) hrh r hr 0 h0 z.1, hΦ.composition (r + h) hrh r hr 0 h0 z.2]

/-- Distance of two physical points at time `r`, as a function on `Phase × Phase`. -/
noncomputable def crpPd (q : Phase × Phase) : ℝ := ‖position q.1 - position q.2‖

/-- Distance at time `r + h` of two physical points at time `r`. -/
noncomputable def crpPd2 (Φ : ℝ → ℝ → Phase → Phase) (r h : ℝ) (q : Phase × Phase) : ℝ :=
  ‖position (Φ (r + h) r q.1) - position (Φ (r + h) r q.2)‖

lemma crpPd_measurable : Measurable crpPd := by
  have c1 : Continuous (fun q : Phase × Phase => q.1.1) := continuous_fst.comp continuous_fst
  have c2 : Continuous (fun q : Phase × Phase => q.2.1) := continuous_fst.comp continuous_snd
  exact (continuous_norm.comp (c1.sub c2)).measurable

lemma crpPd2_measurable {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) {r h : ℝ} (hr : r ∈ softTimeInterval T0)
    (hrh : r + h ∈ softTimeInterval T0) : Measurable (crpPd2 Φ r h) := by
  have hc : Continuous (fun z : Phase => Φ (r + h) r z) := crp_flow_cont hΦ hT0 hrh hr
  have c1 : Continuous (fun q : Phase × Phase => Φ (r + h) r q.1) := hc.comp continuous_fst
  have c2 : Continuous (fun q : Phase × Phase => Φ (r + h) r q.2) := hc.comp continuous_snd
  exact (continuous_norm.comp ((continuous_fst.comp c1).sub (continuous_fst.comp c2))).measurable

/-- Pulled-back layer-cake variables are measurable. -/
lemma crp_W_measurable {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) {r h : ℝ} (hr : r ∈ softTimeInterval T0)
    (hrh : r + h ∈ softTimeInterval T0) :
    Measurable (fun z : Phase × Phase =>
      ENNReal.ofReal ((crpD Φ r z ^ 2)⁻¹ * (crpD Φ (r + h) z ^ 2)⁻¹)) :=
  (((crpD_measurable hΦ hT0 hr).pow_const 2).inv.mul
    (((crpD_measurable hΦ hT0 hrh).pow_const 2).inv)).ennreal_ofReal

/-- Pointwise bound of the physical integrand by `4 B^2 W`. -/
lemma crp_H_bound {χ : ℝ → ℝ} {d : ℝ} (hχ : SmoothCutoff χ) (hd : 0 < d)
    {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {T0 : ℝ} {r h B : ℝ}
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hB : ∀ z : Phase, ‖velocityScore f r z‖ ≤ B)
    (hB' : ∀ z : Phase, ‖velocityScore f (r + h) z‖ ≤ B) (hr : r ∈ softTimeInterval T0)
    (hrh : r + h ∈ softTimeInterval T0) (z : Phase × Phase) :
    ENNReal.ofReal |crpR χ d f Φ r h (Φ r 0 z.1) (Φ r 0 z.2)| ≤
      ENNReal.ofReal (4 * B ^ 2) *
        ENNReal.ofReal ((crpD Φ r z ^ 2)⁻¹ * (crpD Φ (r + h) z ^ 2)⁻¹) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hbd := crp_R_pointwise (f := f) (Φ := Φ) (r := r) (h := h) (B := B) hχ hd hB hB' (Φ r 0 z.1) (Φ r 0 z.2)
  have hD2 := crp_D2_eq hΦ hT0 hr hrh z
  have e1 : crpD Φ r z = ‖position (Φ r 0 z.1) - position (Φ r 0 z.2)‖ := rfl
  have e2 : crpD Φ (r + h) z = ‖position (Φ (r + h) r (Φ r 0 z.1)) - position (Φ (r + h) r (Φ r 0 z.2))‖ := by
    rw [← hD2]; rfl
  rw [← e1, ← e2] at hbd
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 * B ^ 2 by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnn : 0 ≤ (crpD Φ r z ^ 2)⁻¹ * (crpD Φ (r + h) z ^ 2)⁻¹ := by positivity
  calc |crpR χ d f Φ r h (Φ r 0 z.1) (Φ r 0 z.2)|
      ≤ (2 * B * (crpD Φ r z ^ 2)⁻¹) * (2 * B * (crpD Φ (r + h) z ^ 2)⁻¹) := hbd
    _ = 4 * B ^ 2 * ((crpD Φ r z ^ 2)⁻¹ * (crpD Φ (r + h) z ^ 2)⁻¹) := by ring

end RieszChaos.ProofsB
