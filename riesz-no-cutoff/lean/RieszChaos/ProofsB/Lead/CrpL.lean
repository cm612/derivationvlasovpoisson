module

public import RieszChaos.ProofsB.Lead.CrpBad5

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

theorem crp_taylor_L {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : SoftVlasovFrameFields T0 f Φ) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ softTimeInterval T0, ∀ x₁ x₂ : Pos, ‖rieszField 2 f t x₁ - rieszField 2 f t x₂‖ ≤ L * ‖x₁ - x₂‖) :
    ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0, L * |r' - r| ^ 2 ≤ 1 → ∀ x v₁ v₂ : Pos,
      ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) - (r' - r) • (v₁ - v₂)‖ ≤
        (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖ := by
  intro r hr r' hr' hLr x v₁ v₂
  rcases le_total r r' with hrr | hrr
  · have habs : |r' - r| = r' - r := abs_of_nonneg (sub_nonneg.mpr hrr)
    have h := svb_trajectory_position_taylor_forward_aux hframe L hL0 hL hr hr' hrr x v₁ v₂
      (by simpa [habs] using hLr)
    simpa [habs] using h
  · have habs : |r' - r| = r - r' := by
      rw [abs_of_nonpos (sub_nonpos.mpr hrr)]; ring
    have h := svb_trajectory_position_taylor_backward_aux hframe L hL0 hL hr hr' hrr x v₁ v₂
      (by simpa [habs] using hLr)
    simpa [habs] using h

theorem crp_pair_bound_L {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {L : ℝ}
    (hL0 : 0 ≤ L) (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ)
    (hTay : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0, L * |r' - r| ^ 2 ≤ 1 →
      ∀ x v₁ v₂ : Pos, ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) - (r' - r) • (v₁ - v₂)‖ ≤
        (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ softTimeInterval T0, ∀ h : ℝ, 0 < h → h ≤ 1 → L * h ^ 2 ≤ 1 →
        r + h ∈ softTimeInterval T0 → ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b →
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))
            {p : Phase × Phase | crpD Φ r p ≤ a ∧ crpD Φ (r + h) p ≤ b} ≤
          ENNReal.ofReal (C * min (min (a ^ 3) (b ^ 3)) (a ^ 3 * b ^ 3 / h ^ 3)) := by

    obtain ⟨C1, hC1, hcub⟩ := svb_visit_bound_pair_two_radius_cubes hb hΦ
    obtain ⟨C2, hC2, hrat⟩ := svb_visit_bound_pair_two_radius_ratio hb hΦ L hL0 hTay
    refine ⟨max (max C1 C2) 1, le_max_of_le_left (le_max_of_le_left hC1), ?_⟩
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


theorem crs_phys_bad_L {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) (hΦ : SoftVlasovFrameFields T0 f Φ)
    (hχ : SmoothCutoff χ) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ softTimeInterval T0, ∀ x x' : Pos, ‖rieszField 2 f t x - rieszField 2 f t x'‖ ≤ L * ‖x - x'‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d r h : ℝ, 0 < d → 0 < h → h ≤ 1 / (L + 1) →
      r ∈ softTimeInterval T0 → r + h ∈ softTimeInterval T0 →
      ∫ p, |crsPhys χ d f Φ r h p| ≤ C ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → C * h ≤ ρ →
        ∫ p in (crsGood ρ)ᶜ, |crsPhys χ d f Φ r h p| ≤ C * ρ := by

  obtain ⟨B, hB0, hBb⟩ := ecm1_score_bound hb
  obtain ⟨CP, hCP0, hpair⟩ := crp_pair_bound_L hL0 hb hΦ (crp_taylor_L hΦ hL0 hL)
  obtain ⟨Cd, hCd0, hdisp⟩ := crs_disp hb hΦ hT0
  set Ctot : ℝ := 228 * B ^ 2 * CP + Cd with hCtot
  have hCtot0 : 0 ≤ Ctot := by positivity
  have hCdC : Cd ≤ Ctot := by
    have : 0 ≤ 228 * B ^ 2 * CP := by positivity
    linarith
  refine ⟨Ctot, hCtot0, ?_⟩
  intro d r h hd hh hh0 hr hrh
  have hh1 : h ≤ 1 := hh0.trans (by
    rw [div_le_iff₀ (by positivity)]; nlinarith)
  have hLh : L * h ^ 2 ≤ 1 := by
    have hhL : h * (L + 1) ≤ 1 := by
      have := hh0
      rw [le_div_iff₀ (by positivity)] at this
      exact this
    nlinarith
  have hB : ∀ z : Phase, ‖velocityScore f r z‖ ≤ B := fun z => hBb r hr z
  have hB' : ∀ z : Phase, ‖velocityScore f (r + h) z‖ ≤ B := fun z => hBb (r + h) hrh z
  have hPair := fun (a b : ℝ) (ha : 0 < a) (hb' : 0 < b) => hpair r hr h hh hh1 hLh hrh a ha b hb'
  have hdispC : ∀ z z' : Phase,
      ‖((Φ (r + h) r z).1 - (Φ (r + h) r z').1) - ((z.1 - z'.1) + (r + h - r) • (z.2 - z'.2))‖ ≤
        Ctot * (r + h - r) ^ 2 := by
    intro z z'
    have hle : r ≤ r + h := by linarith
    exact (hdisp r (r + h) hr hrh hle z z').trans
      (mul_le_mul_of_nonneg_right hCdC (sq_nonneg _))
  -- Part A
  have hmeasPhys : Measurable (crsPhys χ d f Φ r h) := by
    have e : crsPhys χ d f Φ r h = fun p => h ^ 4 * crpG χ d f Φ r h (crp_T h p).1 (crp_T h p).2 :=
      funext (crp_phys_eq_G χ d f Φ r h hh)
    rw [e]
    exact ((crp_G_measurable hb hΦ hT0 hχ hd hr hrh).comp (crp_T_measurable h)).const_mul _
  have hA : ∫⁻ p : CrsVar, ENNReal.ofReal |crsPhys χ d f Φ r h p| ≤ ENNReal.ofReal (60 * B ^ 2 * CP) :=
    crp_partA hb hΦ hT0 hχ hd hh hCP0 hB hB' hr hrh hPair
  have hIntA : ∫ p, |crsPhys χ d f Φ r h p| ≤ Ctot := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => abs_nonneg _)
      hmeasPhys.abs.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hCtot0 (hA.trans (ENNReal.ofReal_le_ofReal ?_))
    have : 0 ≤ 228 * B ^ 2 * CP := by positivity
    rw [hCtot]
    linarith
  refine ⟨hIntA, ?_⟩
  -- Part B
  intro ρ hρ _ hCρ
  have hgood : MeasurableSet (crsGood ρ) := by
    have c : Continuous (fun p : CrsVar => p.2.2) := continuous_snd.comp continuous_snd
    have c2 : Continuous (fun p : CrsVar => p.2.2 + (p.1.2 - p.2.1)) :=
      c.add ((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_snd))
    have m1 : Measurable (fun p : CrsVar => ‖p.2.2‖) := (continuous_norm.comp c).measurable
    have m2 : Measurable (fun p : CrsVar => ‖p.2.2 + (p.1.2 - p.2.1)‖) :=
      (continuous_norm.comp c2).measurable
    have e : crsGood ρ = {p : CrsVar | ρ < ‖p.2.2‖} ∩ {p : CrsVar | ‖p.2.2‖ < ρ⁻¹} ∩
        {p : CrsVar | 2 * ρ < ‖p.2.2 + (p.1.2 - p.2.1)‖} := by
      ext p
      simp [crsGood, and_assoc]
    rw [e]
    exact ((measurableSet_lt measurable_const m1).inter (measurableSet_lt m1 measurable_const)).inter
      (measurableSet_lt measurable_const m2)
  have hS : MeasurableSet (crsGood ρ)ᶜ := hgood.compl
  have hB2 : ∫⁻ p : CrsVar, (crsGood ρ)ᶜ.indicator (fun p => ENNReal.ofReal |crsPhys χ d f Φ r h p|) p ≤
      ENNReal.ofReal (168 * B ^ 2 * CP * ρ) :=
    crp_partB_lint hb hΦ hT0 hχ hd hh hρ hCP0 hB hB' hr hrh hdispC hCρ hPair
  have hpt : ∀ p : CrsVar, ENNReal.ofReal ((crsGood ρ)ᶜ.indicator (fun p => |crsPhys χ d f Φ r h p|) p) =
      (crsGood ρ)ᶜ.indicator (fun p => ENNReal.ofReal |crsPhys χ d f Φ r h p|) p := by
    intro p
    by_cases hp : p ∈ (crsGood ρ)ᶜ <;> simp [hp]
  rw [← integral_indicator hS]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun p => indicator_nonneg (fun p _ => abs_nonneg _) p)
    (hmeasPhys.abs.indicator hS).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCtot0 hρ.le) ?_
  have hcongr : ∫⁻ p : CrsVar, ENNReal.ofReal ((crsGood ρ)ᶜ.indicator (fun p => |crsPhys χ d f Φ r h p|) p) =
      ∫⁻ p : CrsVar, (crsGood ρ)ᶜ.indicator (fun p => ENNReal.ofReal |crsPhys χ d f Φ r h p|) p :=
    lintegral_congr hpt
  rw [hcongr]
  refine hB2.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 0 ≤ (60 * B ^ 2 * CP + Cd) * ρ := mul_nonneg (add_nonneg (by positivity) hCd0) hρ.le
  have h2 : Ctot * ρ = 168 * B ^ 2 * CP * ρ + (60 * B ^ 2 * CP + Cd) * ρ := by
    rw [hCtot]; ring
  linarith


end RieszChaos.ProofsB
