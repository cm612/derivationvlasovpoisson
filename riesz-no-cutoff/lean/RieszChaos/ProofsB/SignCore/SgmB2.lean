module

public import RieszChaos.ProofsB.SignCore.SgmB1

/-! A3 (`sgm_potential`): velocity factor, smoothness, growth and integral bounds. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos.ProofsB

lemma sgmb_vel {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {w : ℝ} (hw : 0 < w) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => 1 - χ (‖v‖ / w)) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  rcases lt_or_ge ‖v‖ w with hlt | hge
  · have hev : (fun v : Pos => 1 - χ (‖v‖ / w)) =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with z hz
      have hle : ‖z‖ / w ≤ 1 := (div_le_one hw).2 hz.le
      rw [hχ.one_of_mem_Icc (div_nonneg (norm_nonneg z) hw.le) hle]
      norm_num
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hv : v ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hge
      linarith
    have hχc : ContDiffAt ℝ (⊤ : ℕ∞) χ (‖v‖ / w) :=
      ((hχ.contDiffOn.mono Ioi_subset_Ici_self).contDiffAt
        (isOpen_Ioi.mem_nhds (div_pos (norm_pos_iff.2 hv) hw)))
    have hcomp := ContDiffAt.comp v hχc ((contDiffAt_norm ℝ hv).div_const w)
    exact contDiffAt_const.sub hcomp

lemma sgmb_smooth (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) :
    ContDiff ℝ (⊤ : ℕ∞) (sgmPot D N) := by
  have hpos : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => position z) := contDiff_fst
  have hvel : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => velocity z) := contDiff_snd
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => signBPrime D.row N • position z) :=
    hpos.const_smul (signBPrime D.row N)
  have hP : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Phase => predictionPotential D.α D.χ D.row N (signBPrime D.row N • position z)) :=
    (sgmb_pot D.hα D.hχ D.hrow hN).comp hsm
  have hV : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Phase => 1 - D.χ (‖(signBPrime D.row N / signH D.row N) • velocity z‖ /
        signW D.row N)) :=
    (sgmb_vel D.hχ (signW_pos D.row hN)).comp (hvel.const_smul (signBPrime D.row N / signH D.row N))
  unfold sgmPot
  exact hP.mul hV

lemma sgmb_fac_mem (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) (z : Phase) :
    0 ≤ 1 - D.χ (‖(signBPrime D.row N / signH D.row N) • velocity z‖ / signW D.row N) ∧
      1 - D.χ (‖(signBPrime D.row N / signH D.row N) • velocity z‖ / signW D.row N) ≤ 1 := by
  have hm := D.hχ.mem_Icc
    (div_nonneg (norm_nonneg ((signBPrime D.row N / signH D.row N) • velocity z))
      (signW_pos D.row hN).le)
  constructor <;> linarith [hm.1, hm.2]

lemma sgmb_abs_mul_le (x f : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    |x * f| ≤ |x| := by
  rw [abs_mul, abs_of_nonneg hf0]
  exact mul_le_of_le_one_right (abs_nonneg _) hf1

lemma sgm_potential (D : CutTrial) :
    (∀ N : ℕ, 1 ≤ N → ContDiff ℝ (⊤ : ℕ∞) (sgmPot D N)) ∧
    (∃ C q : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ z, |sgmPot D N z| ≤ C * (N : ℝ) ^ q) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      (∀ z, |sgmPot D N z| ≤
        |predictionPotential D.α D.χ D.row N (signBPrime D.row N • position z)|) ∧
      (∫⁻ y : Pos, ENNReal.ofReal |predictionPotential D.α D.χ D.row N y|) ≤
        ENNReal.ofReal (C * signRstar D.row N ^ (2 + (D.row.d : ℝ))) := by
  have hgrow : ∀ N : ℕ, 1 ≤ N → ∀ z : Phase,
      |sgmPot D N z| ≤ (4 / (D.α - 1)) * (N : ℝ) ^ (-(D.row.a : ℝ) * (1 - D.α)) := by
    intro N hN z
    have hT : signA D.row N ^ (1 - D.α) = (N : ℝ) ^ (-(D.row.a : ℝ) * (1 - D.α)) := by
      unfold signA lengthScale
      rw [← Real.rpow_mul (Nat.cast_nonneg N)]
    have hpp := predictionPotential_le_const D.hα D.hχ D.hrow hN
      (signBPrime D.row N • position z)
    have hnn := predictionPotential_nonneg (α := D.α) D.hχ D.hrow hN (signBPrime D.row N • position z)
    have hf := sgmb_fac_mem D hN z
    unfold sgmPot
    refine (sgmb_abs_mul_le _ _ hf.1 hf.2).trans ?_
    rw [abs_of_nonneg hnn]
    refine hpp.trans (le_of_eq ?_)
    rw [hT]
    ring
  refine ⟨fun N hN => sgmb_smooth D hN, ⟨4 / (D.α - 1), -(D.row.a : ℝ) * (1 - D.α),
    div_nonneg (by norm_num) (by linarith [D.hα.one_lt]), fun N hN z => hgrow N hN z⟩, ?_⟩
  obtain ⟨Cl, hCl, hint⟩ := integral_abs_predictionPotential_le D.hα D.hχ D.hrow
  refine ⟨Cl, hCl, fun N hN => ⟨fun z => ?_, ?_⟩⟩
  · unfold sgmPot
    exact sgmb_abs_mul_le _ _ (sgmb_fac_mem D hN z).1 (sgmb_fac_mem D hN z).2
  · have hRst : (0 : ℝ) ≤ (D.row.Rstar : ℝ) := by
      rcases D.hrow with h | h <;> rw [h] <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
    have hR : signRstar D.row N ≤ 1 := by
      unfold signRstar lengthScale
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)
    have hRpos := signRstar_pos D.row hN
    have hexp : 2 + (D.row.d : ℝ) ≤ 4 - D.α := by linarith [D.hd]
    have hI := integrable_abs_predictionPotential D.hα D.hχ D.hrow hN
    have hlin : (∫⁻ y : Pos, ENNReal.ofReal |predictionPotential D.α D.χ D.row N y|) =
        ENNReal.ofReal (∫ y : Pos, |predictionPotential D.α D.χ D.row N y|) :=
      (ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun _ => abs_nonneg _)).symm
    rw [hlin]
    apply ENNReal.ofReal_le_ofReal
    calc (∫ y : Pos, |predictionPotential D.α D.χ D.row N y|)
        ≤ Cl * signRstar D.row N ^ (4 - D.α) := hint hN
      _ ≤ Cl * signRstar D.row N ^ (2 + (D.row.d : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hRpos hR hexp) hCl

end RieszChaos.ProofsB
