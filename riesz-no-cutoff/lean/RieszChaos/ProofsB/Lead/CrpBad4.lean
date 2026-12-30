module

public import RieszChaos.ProofsB.Lead.CrsDefs
public import RieszChaos.ProofsB.Lead.CrsLayer
public import RieszChaos.ProofsB.Lead.CrsFlow
public import RieszChaos.ProofsB.Lead.CrpPhys
public import RieszChaos.ProofsB.Lead.CrpBound
public import RieszChaos.ProofsB.Lead.CrpBad
public import RieszChaos.ProofsB.Lead.CrpBad2
public import RieszChaos.ProofsB.Lead.CrpBad3

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

/-- Lintegral form of Part B: the integral of `|crsPhys|` over the bad set is at most `168 B^2 C rho`. -/
lemma crp_partB_lint {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    {d : ℝ} (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) (hd : 0 < d) {r h B C ρ Cd : ℝ} (hh : 0 < h) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hB : ∀ z : Phase, ‖velocityScore f r z‖ ≤ B)
    (hB' : ∀ z : Phase, ‖velocityScore f (r + h) z‖ ≤ B) (hr : r ∈ softTimeInterval T0)
    (hrh : r + h ∈ softTimeInterval T0)
    (hdisp : ∀ z z' : Phase,
      ‖((Φ (r + h) r z).1 - (Φ (r + h) r z').1) - ((z.1 - z'.1) + (r + h - r) • (z.2 - z'.2))‖ ≤
        Cd * (r + h - r) ^ 2)
    (hCd : Cd * h ≤ ρ)
    (hP : ∀ a b : ℝ, 0 < a → 0 < b →
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) {ω : Phase × Phase | crpD Φ r ω ≤ a ∧ crpD Φ (r + h) ω ≤ b} ≤
        ENNReal.ofReal (C * min (min (a ^ 3) (b ^ 3)) (a ^ 3 * b ^ 3 / h ^ 3))) :
    ∫⁻ p : CrsVar, (crsGood ρ)ᶜ.indicator (fun p => ENNReal.ofReal |crsPhys χ d f Φ r h p|) p ≤
      ENNReal.ofReal (168 * B ^ 2 * C * ρ) := by
  have hE : MeasurableSet (crpE Φ r h ρ) := crpE_measurable hΦ hT0 hr hrh ρ
  set Gd : Phase × Phase → ℝ≥0∞ :=
    (crpE Φ r h ρ).indicator (fun q => ENNReal.ofReal |crpR χ d f Φ r h q.1 q.2|) with hGd
  have hGdm : Measurable Gd :=
    (((crp_R_measurable hb hΦ hT0 hχ hd hr hrh).abs).ennreal_ofReal).indicator hE
  set G : Phase × Phase → ℝ≥0∞ := fun z => ENNReal.ofReal (f r z.1) * ENNReal.ofReal (f r z.2) * Gd z
    with hGdef
  have hmeasF : Measurable (fun z : Phase => f r z) :=
    (hb.regularity.slice_contDiff r hr).continuous.measurable
  have hGm : Measurable G :=
    (((hmeasF.comp measurable_fst).ennreal_ofReal).mul ((hmeasF.comp measurable_snd).ennreal_ofReal)).mul hGdm
  -- Step 1: pointwise domination by h^4 * G(T p)
  have hpt : ∀ p : CrsVar, (crsGood ρ)ᶜ.indicator (fun p => ENNReal.ofReal |crsPhys χ d f Φ r h p|) p ≤
      ENNReal.ofReal (h ^ 4) * G (crp_T h p) := by
    intro p
    by_cases hp : p ∈ (crsGood ρ)ᶜ
    · rw [indicator_of_mem hp]
      rw [crp_F_eq hb hr hh p]
      have hmem : crp_T h p ∈ crpE Φ r h ρ := crp_bad_mem hh hρ hCd hdisp p hp
      have hGv : Gd (crp_T h p) = ENNReal.ofReal |crpR χ d f Φ r h (crp_T h p).1 (crp_T h p).2| := by
        rw [hGd, indicator_of_mem hmem]
      rw [hGdef]
      dsimp only
      rw [hGv]
    · rw [indicator_of_notMem hp]
      exact zero_le
  -- Step 2: change of variables
  have hstep1 : ∫⁻ p : CrsVar, ENNReal.ofReal (h ^ 4) * G (crp_T h p) =
      ENNReal.ofReal (h ^ 4) * (ENNReal.ofReal (h ^ 3)⁻¹ * ∫⁻ z, G z) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, crp_lint_CoV hh G hGm]
  -- Step 3: density identity and transport
  have hstep2 : ∫⁻ z, G z = ∫⁻ z, Gd z ∂((vlasovMeasure f r).prod (vlasovMeasure f r)) :=
    (crp_lint_nu hb hr Gd hGdm).symm
  have hstep3 : ∫⁻ z, Gd z ∂((vlasovMeasure f r).prod (vlasovMeasure f r)) =
      ∫⁻ z, Gd (Φ r 0 z.1, Φ r 0 z.2) ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    (crp_lint_transport hΦ hr Gd hGdm).symm
  -- Step 4: pointwise bound by the three layer sets
  have hsetA : MeasurableSet {ω : Phase × Phase | crpD Φ r ω ≤ ρ * h} :=
    measurableSet_le (crpD_measurable hΦ hT0 hr) measurable_const
  have hsetB : MeasurableSet {ω : Phase × Phase | h / ρ ≤ crpD Φ r ω} :=
    measurableSet_le measurable_const (crpD_measurable hΦ hT0 hr)
  have hsetC : MeasurableSet {ω : Phase × Phase | crpD Φ (r + h) ω ≤ 3 * ρ * h} :=
    measurableSet_le (crpD_measurable hΦ hT0 hrh) measurable_const
  have hW : Measurable (fun ω : Phase × Phase =>
      ENNReal.ofReal ((crpD Φ r ω ^ 2)⁻¹ * (crpD Φ (r + h) ω ^ 2)⁻¹)) :=
    crp_W_measurable hΦ hT0 hr hrh
  have hstep4 : ∫⁻ z, Gd (Φ r 0 z.1, Φ r 0 z.2) ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤
      ENNReal.ofReal (4 * B ^ 2) * (
        ∫⁻ z, {ω : Phase × Phase | crpD Φ r ω ≤ ρ * h}.indicator
            (fun ω => ENNReal.ofReal ((crpD Φ r ω ^ 2)⁻¹ * (crpD Φ (r + h) ω ^ 2)⁻¹)) z
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) +
        ∫⁻ z, {ω : Phase × Phase | h / ρ ≤ crpD Φ r ω}.indicator
            (fun ω => ENNReal.ofReal ((crpD Φ r ω ^ 2)⁻¹ * (crpD Φ (r + h) ω ^ 2)⁻¹)) z
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) +
        ∫⁻ z, {ω : Phase × Phase | crpD Φ (r + h) ω ≤ 3 * ρ * h}.indicator
            (fun ω => ENNReal.ofReal ((crpD Φ r ω ^ 2)⁻¹ * (crpD Φ (r + h) ω ^ 2)⁻¹)) z
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
    rw [← lintegral_add_left' ?_, ← lintegral_add_left' ?_]
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun z => crp_E_pointwise hχ hd hΦ hT0 hB hB' hr hrh z
    all_goals first
      | exact (hW.indicator hsetA).aemeasurable
      | exact ((hW.indicator hsetA).add (hW.indicator hsetB)).aemeasurable
      | exact (((hW.indicator hsetA).add (hW.indicator hsetB)).add (hW.indicator hsetC)).aemeasurable
  set M := (vlasovMeasure f 0).prod (vlasovMeasure f 0) with hM
  set F : Phase × Phase → ℝ≥0∞ := fun ω => ENNReal.ofReal ((crpD Φ r ω ^ 2)⁻¹ * (crpD Φ (r + h) ω ^ 2)⁻¹)
    with hFdef
  have hL1 : ∫⁻ z, {ω : Phase × Phase | crpD Φ r ω ≤ ρ * h}.indicator F z ∂M ≤
      ENNReal.ofReal (9 * C * (ρ * h) / h ^ 2) := by
    rw [lintegral_indicator hsetA]
    exact crs_layer_near (P := M) (crpD_measurable hΦ hT0 hr) (crpD_measurable hΦ hT0 hrh)
      (crpD_nonneg Φ r) (crpD_nonneg Φ (r + h)) hh hC hP (mul_pos hρ hh)
  have hL2 : ∫⁻ z, {ω : Phase × Phase | h / ρ ≤ crpD Φ r ω}.indicator F z ∂M ≤
      ENNReal.ofReal (6 * C / (h / ρ)) := by
    rw [lintegral_indicator hsetB]
    exact crs_layer_far (P := M) (crpD_measurable hΦ hT0 hr) (crpD_measurable hΦ hT0 hrh)
      (crpD_nonneg Φ r) (crpD_nonneg Φ (r + h)) hh hC hP (div_pos hh hρ)
  have hL3 : ∫⁻ z, {ω : Phase × Phase | crpD Φ (r + h) ω ≤ 3 * ρ * h}.indicator F z ∂M ≤
      ENNReal.ofReal (9 * C * (3 * ρ * h) / h ^ 2) := by
    rw [lintegral_indicator hsetC]
    exact crs_layer_near' (P := M) (crpD_measurable hΦ hT0 hr) (crpD_measurable hΦ hT0 hrh)
      (crpD_nonneg Φ r) (crpD_nonneg Φ (r + h)) hh hC hP (by positivity)
  have hX : ENNReal.ofReal (9 * C * (ρ * h) / h ^ 2) + ENNReal.ofReal (6 * C / (h / ρ)) +
      ENNReal.ofReal (9 * C * (3 * ρ * h) / h ^ 2) =
      ENNReal.ofReal (9 * C * (ρ * h) / h ^ 2 + 6 * C / (h / ρ) + 9 * C * (3 * ρ * h) / h ^ 2) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  have hsumI : (∫⁻ z, {ω : Phase × Phase | crpD Φ r ω ≤ ρ * h}.indicator F z ∂M) +
      (∫⁻ z, {ω : Phase × Phase | h / ρ ≤ crpD Φ r ω}.indicator F z ∂M) +
      (∫⁻ z, {ω : Phase × Phase | crpD Φ (r + h) ω ≤ 3 * ρ * h}.indicator F z ∂M) ≤
      ENNReal.ofReal (9 * C * (ρ * h) / h ^ 2 + 6 * C / (h / ρ) + 9 * C * (3 * ρ * h) / h ^ 2) := by
    rw [← hX]
    exact add_le_add (add_le_add hL1 hL2) hL3
  have hbig : ∫⁻ z, Gd (Φ r 0 z.1, Φ r 0 z.2) ∂M ≤
      ENNReal.ofReal (4 * B ^ 2) * ENNReal.ofReal
        (9 * C * (ρ * h) / h ^ 2 + 6 * C / (h / ρ) + 9 * C * (3 * ρ * h) / h ^ 2) :=
    hstep4.trans (mul_le_mul_of_nonneg_left hsumI (by positivity))
  have hfin : ENNReal.ofReal (h ^ 4) * (ENNReal.ofReal (h ^ 3)⁻¹ * (ENNReal.ofReal (4 * B ^ 2) *
      ENNReal.ofReal (9 * C * (ρ * h) / h ^ 2 + 6 * C / (h / ρ) + 9 * C * (3 * ρ * h) / h ^ 2))) =
      ENNReal.ofReal (168 * B ^ 2 * C * ρ) := by
    rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 * B ^ 2 by positivity),
      ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ (h ^ 3)⁻¹ by positivity),
      ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ h ^ 4 by positivity)]
    congr 1
    field_simp
    ring
  calc ∫⁻ p : CrsVar, (crsGood ρ)ᶜ.indicator (fun p => ENNReal.ofReal |crsPhys χ d f Φ r h p|) p
      ≤ ∫⁻ p : CrsVar, ENNReal.ofReal (h ^ 4) * G (crp_T h p) := lintegral_mono hpt
    _ = ENNReal.ofReal (h ^ 4) * (ENNReal.ofReal (h ^ 3)⁻¹ *
          ∫⁻ z, Gd z ∂((vlasovMeasure f r).prod (vlasovMeasure f r))) := by
        rw [hstep1, hstep2]
    _ = ENNReal.ofReal (h ^ 4) * (ENNReal.ofReal (h ^ 3)⁻¹ * ∫⁻ z, Gd (Φ r 0 z.1, Φ r 0 z.2) ∂M) := by
        rw [hstep3]
    _ ≤ ENNReal.ofReal (h ^ 4) * (ENNReal.ofReal (h ^ 3)⁻¹ * (ENNReal.ofReal (4 * B ^ 2) *
          ENNReal.ofReal (9 * C * (ρ * h) / h ^ 2 + 6 * C / (h / ρ) + 9 * C * (3 * ρ * h) / h ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbig (by positivity)) (by positivity)
    _ = ENNReal.ofReal (168 * B ^ 2 * C * ρ) := hfin

end RieszChaos.ProofsB
