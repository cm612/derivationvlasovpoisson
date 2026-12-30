module

public import RieszChaos.ProofsB.Lead.CrsDefs
public import RieszChaos.ProofsB.Lead.CrsLayer
public import RieszChaos.ProofsB.Lead.CrsFlow
public import RieszChaos.ProofsB.Lead.CrpPhys
public import RieszChaos.ProofsB.Lead.CrpBound
public import RieszChaos.ProofsB.Lead.CrpBad

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

/-- Lintegral form of the change of variables `x' = x - h y`. -/
lemma crp_lint_CoV {h : ℝ} (hh : 0 < h) (G : Phase × Phase → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ p : CrsVar, G (crp_T h p) = ENNReal.ofReal (h ^ 3)⁻¹ * ∫⁻ z : Phase × Phase, G z := by
  rw [← lintegral_map hG (crp_T_measurable h), crp_map hh, lintegral_smul_measure, smul_eq_mul]

/-- Transport of a lintegral from `μ₀ ⊗ μ₀` to `μ_r ⊗ μ_r`. -/
lemma crp_lint_transport {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : SoftVlasovFrameFields T0 f Φ) {r : ℝ} (hr : r ∈ softTimeInterval T0)
    (G : Phase × Phase → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z : Phase × Phase, G (Φ r 0 z.1, Φ r 0 z.2) ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) =
      ∫⁻ z, G z ∂((vlasovMeasure f r).prod (vlasovMeasure f r)) := by
  have hP : MeasurePreserving (Prod.map (Φ r 0) (Φ r 0))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0))
      ((vlasovMeasure f r).prod (vlasovMeasure f r)) :=
    (hΦ.pushes_measure r hr).prod (hΦ.pushes_measure r hr)
  rw [← hP.map_eq, lintegral_map hG hP.measurable]
  rfl

/-- Density identity for the product of the time-`r` measures. -/
lemma crp_lint_nu {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f) {r : ℝ}
    (hr : r ∈ softTimeInterval T0) (G : Phase × Phase → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z, G z ∂((vlasovMeasure f r).prod (vlasovMeasure f r)) =
      ∫⁻ z : Phase × Phase, ENNReal.ofReal (f r z.1) * ENNReal.ofReal (f r z.2) * G z := by
  have hF : Measurable (fun z : Phase => ENNReal.ofReal (f r z)) := ecm1_density_measurable hb hr
  have hD : Measurable (fun p : Phase × Phase => ENNReal.ofReal (f r p.1) * ENNReal.ofReal (f r p.2)) :=
    (hF.comp measurable_fst).mul (hF.comp measurable_snd)
  rw [crp_nu_prod hb hr, lintegral_withDensity_eq_lintegral_mul _ hD hG]
  rfl

/-- The product of two `ofReal`s, pulled out of `ofReal |h^4 (f z f z' R)|`. -/
lemma crp_ofReal_abs {h : ℝ} (hh : 0 < h) {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal |h ^ 4 * (a * b * R)| =
      ENNReal.ofReal (h ^ 4) * (ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal |R|) := by
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 4)]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul ha]

/-- Pointwise: the absolute physical integrand is `h^4` times the density-weighted kernel. -/
lemma crp_F_eq {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    {d : ℝ} (hb : SoftProfileCoulomb T0 f) {r h : ℝ} (hr : r ∈ softTimeInterval T0) (hh : 0 < h)
    (p : CrsVar) :
    ENNReal.ofReal |crsPhys χ d f Φ r h p| =
      ENNReal.ofReal (h ^ 4) * (ENNReal.ofReal (f r (crp_T h p).1) *
        ENNReal.ofReal (f r (crp_T h p).2) *
        ENNReal.ofReal |crpR χ d f Φ r h (crp_T h p).1 (crp_T h p).2|) := by
  rw [crp_phys_eq_G χ d f Φ r h hh p]
  unfold crpG
  exact crp_ofReal_abs hh (SoftProfileCoulomb.positive_at hb hr _).le
    (SoftProfileCoulomb.positive_at hb hr _).le

/-- Pointwise bound of the transported kernel product by `4 B^2 W` (lintegral version). -/
lemma crp_lint_H {χ : ℝ → ℝ} {d : ℝ} (hχ : SmoothCutoff χ) (hd : 0 < d)
    {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {T0 : ℝ} {r h B : ℝ}
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hB : ∀ z : Phase, ‖velocityScore f r z‖ ≤ B)
    (hB' : ∀ z : Phase, ‖velocityScore f (r + h) z‖ ≤ B) (hr : r ∈ softTimeInterval T0)
    (hrh : r + h ∈ softTimeInterval T0) :
    ∫⁻ z : Phase × Phase, ENNReal.ofReal |crpR χ d f Φ r h (Φ r 0 z.1) (Φ r 0 z.2)|
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤
      ENNReal.ofReal (4 * B ^ 2) * ∫⁻ z : Phase × Phase,
        ENNReal.ofReal ((crpD Φ r z ^ 2)⁻¹ * (crpD Φ (r + h) z ^ 2)⁻¹)
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun z => crp_H_bound hχ hd hΦ hT0 hB hB' hr hrh z

/-- Part A: the full lintegral of the absolute physical integrand. -/
lemma crp_partA {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    {d : ℝ} (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) (hd : 0 < d) {r h B C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hB : ∀ z : Phase, ‖velocityScore f r z‖ ≤ B)
    (hB' : ∀ z : Phase, ‖velocityScore f (r + h) z‖ ≤ B) (hr : r ∈ softTimeInterval T0)
    (hrh : r + h ∈ softTimeInterval T0)
    (hP : ∀ a b : ℝ, 0 < a → 0 < b →
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) {ω : Phase × Phase | crpD Φ r ω ≤ a ∧ crpD Φ (r + h) ω ≤ b} ≤
        ENNReal.ofReal (C * min (min (a ^ 3) (b ^ 3)) (a ^ 3 * b ^ 3 / h ^ 3))) :
    ∫⁻ p : CrsVar, ENNReal.ofReal |crsPhys χ d f Φ r h p| ≤
      ENNReal.ofReal (60 * B ^ 2 * C) := by
  have hmeasF : Measurable (fun z : Phase => f r z) :=
    (hb.regularity.slice_contDiff r hr).continuous.measurable
  have hΨ : Measurable (fun q : Phase × Phase => ENNReal.ofReal (f r q.1) * ENNReal.ofReal (f r q.2) *
      ENNReal.ofReal |crpR χ d f Φ r h q.1 q.2|) :=
    (((hmeasF.comp measurable_fst).ennreal_ofReal).mul ((hmeasF.comp measurable_snd).ennreal_ofReal)).mul
      (((crp_R_measurable hb hΦ hT0 hχ hd hr hrh).abs).ennreal_ofReal)
  calc ∫⁻ p : CrsVar, ENNReal.ofReal |crsPhys χ d f Φ r h p|
      = ∫⁻ p : CrsVar, ENNReal.ofReal (h ^ 4) * (ENNReal.ofReal (f r (crp_T h p).1) *
          ENNReal.ofReal (f r (crp_T h p).2) * ENNReal.ofReal |crpR χ d f Φ r h (crp_T h p).1 (crp_T h p).2|) :=
        lintegral_congr fun p => crp_F_eq hb hr hh p
    _ = ENNReal.ofReal (h ^ 4) * ∫⁻ p : CrsVar, (fun q : Phase × Phase => ENNReal.ofReal (f r q.1) *
          ENNReal.ofReal (f r q.2) * ENNReal.ofReal |crpR χ d f Φ r h q.1 q.2|) (crp_T h p) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (h ^ 4) * (ENNReal.ofReal (h ^ 3)⁻¹ * ∫⁻ z : Phase × Phase,
          ENNReal.ofReal (f r z.1) * ENNReal.ofReal (f r z.2) * ENNReal.ofReal |crpR χ d f Φ r h z.1 z.2|) := by
        rw [crp_lint_CoV hh _ hΨ]
    _ = ENNReal.ofReal (h ^ 4) * (ENNReal.ofReal (h ^ 3)⁻¹ * ∫⁻ z : Phase × Phase,
          ENNReal.ofReal |crpR χ d f Φ r h z.1 z.2|
            ∂((vlasovMeasure f r).prod (vlasovMeasure f r))) := by
        rw [crp_lint_nu hb hr _ (((crp_R_measurable hb hΦ hT0 hχ hd hr hrh).abs).ennreal_ofReal)]
    _ = ENNReal.ofReal (h ^ 4) * (ENNReal.ofReal (h ^ 3)⁻¹ * ∫⁻ z : Phase × Phase,
          ENNReal.ofReal |crpR χ d f Φ r h (Φ r 0 z.1) (Φ r 0 z.2)|
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
        rw [crp_lint_transport hΦ hr _ (((crp_R_measurable hb hΦ hT0 hχ hd hr hrh).abs).ennreal_ofReal)]
    _ ≤ ENNReal.ofReal (h ^ 4) * (ENNReal.ofReal (h ^ 3)⁻¹ * (ENNReal.ofReal (4 * B ^ 2) *
          ∫⁻ z : Phase × Phase, ENNReal.ofReal ((crpD Φ r z ^ 2)⁻¹ * (crpD Φ (r + h) z ^ 2)⁻¹)
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))) := by
        gcongr
        exact crp_lint_H hχ hd hΦ hT0 hB hB' hr hrh
    _ ≤ ENNReal.ofReal (h ^ 4) * (ENNReal.ofReal (h ^ 3)⁻¹ * (ENNReal.ofReal (4 * B ^ 2) *
          ENNReal.ofReal (15 * C / h))) := by
        gcongr
        exact crs_layer_all (crpD_measurable hΦ hT0 hr) (crpD_measurable hΦ hT0 hrh)
          (fun ω => crpD_nonneg Φ r ω) (fun ω => crpD_nonneg Φ (r + h) ω) hh hC hP
    _ = ENNReal.ofReal (60 * B ^ 2 * C) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring

end RieszChaos.ProofsB
