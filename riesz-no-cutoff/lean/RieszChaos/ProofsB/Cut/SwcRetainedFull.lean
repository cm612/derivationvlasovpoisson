module

public import RieszChaos.ProofsB.Cut.SwcRetained
public import RieszChaos.ProofsB.Cut.SwcRetainedTail
public import RieszChaos.ProofsB.Cut.SwcTailScales

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter S11
open scoped ENNReal

set_option maxHeartbeats 700000 in
/-- Retained soft discrepancy and support budgets, with all velocities included. -/
theorem cut_swc_retained_full (D : CutTrial) (hf : StrongProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      ∀ l k q : Fin N, l ≠ k → l ≠ q → k ≠ q →
      let ρ := productLaw (D.F N) s N
      let G (Z : Config N) :=
        ENNReal.ofReal ‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N ((Z l).1,v) (Z k)) (Z l).2‖
      let F (Z : Config N) := ENNReal.ofReal
        (‖predictionDeltaNoJ D.α D.g s N q Z l‖ + ‖predictionDeltaNoJ D.α D.g s N q Z k‖)
      let S := signm D.row N / signB D.row N * signM D.row N
      (∫⁻ Z, G Z ∂ρ) ≤ ENNReal.ofReal (C*S) ∧
      (∫⁻ Z, G Z * F Z ∂ρ) ≤ ENNReal.ofReal (C*(N : ℝ)^η *
        (S * (N : ℝ)^(-(1+(D.row.d:ℝ))/3) + signB D.row N / (N : ℝ))) := by
  have hα2 : D.α ≤ 2 := by linarith [D.hd,predictionRow_d_nonneg D.hrow]
  obtain ⟨A,hA,HA⟩ := cut_swc_retained_row_means hf D.hα.1.le hα2 D.hχ D.row D.hrow hη
  obtain ⟨B,hB,HB⟩ := cut_swc_retained_tail D hf.toBaseProfile hF (δ := min η (1/20)) (lt_min hη (by norm_num)) 6
  obtain ⟨J,hJ,HJ⟩ := cut_swc_retained_soft D hf.toBaseProfile hF
  let C := A + 2*(J*A + (A+B))
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),HA,HB] with N hN HA HB
  intro s hs l k q hlk hlq hkq ρ G F S
  let V (Z : Config N) := ENNReal.ofReal ‖rieszKernel D.α (position (Z l)-position (Z k))‖
  let U := {Z : Config N | ‖velocity (Z l)-velocity (Z k)‖ ≤ 2*(N : ℝ)^min η (1/20)}
  let b := signB D.row N
  let w := (N : ℝ)^η
  let p := (N : ℝ)^(-(1+(D.row.d:ℝ))/3)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hw : 1 ≤ w := Real.one_le_rpow (by exact_mod_cast hN) hη.le
  have hS : 0 ≤ S := by unfold S signM; positivity [signm_pos D.row hN,signB_pos D.row hN]
  have hb : 0 < b := signB_pos D.row hN
  have hA₀ : (∫⁻ Z, G Z ∂ρ) ≤ ENNReal.ofReal (A*S) := by
    simpa only [ρ,hF N,G,S,mul_assoc] using (HA s hs l k hlk).1
  have hA₁ : (∫⁻ Z in U, G Z * V Z ∂ρ) ≤ ENNReal.ofReal (A*b*w) := by
    simpa only [ρ,hF N,G,V,U,b,w] using (HA s hs l k hlk).2
  have hB₁ : (∫⁻ Z in Uᶜ, G Z * V Z ∂ρ) ≤ ENNReal.ofReal (B*b*w) := by
    refine (HB s hs l k hlk).trans (ENNReal.ofReal_le_ofReal ?_)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      ((cut_swc_tail_scales D.row D.hrow hN).1.trans (le_mul_of_one_le_right hb.le hw)) hB
  have hU : MeasurableSet U := measurableSet_le
    (((measurable_pi_apply l).snd.sub (measurable_pi_apply k).snd).norm) measurable_const
  have hV : (∫⁻ Z, G Z * V Z ∂ρ) ≤ ENNReal.ofReal ((A+B)*b*w) := by
    rw [← lintegral_add_compl _ hU]
    refine (add_le_add hA₁ hB₁).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  constructor
  · exact hA₀.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (show 0 ≤ 2*(J*A+(A+B)) by positivity)) hS))
  · let W (p : Phase × Phase) :=
      ENNReal.ofReal ‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N (p.1.1,v) p.2) p.1.2‖
    have hW : Measurable W :=
      (cut_switch_first_derivative_measurable D.hχ D.row hN).norm.ennreal_ofReal
    refine (HJ N hN s hs l k q hlk hlq hkq W hW).trans ?_
    refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hA₀)
      (mul_le_mul' le_rfl hV))).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hN',
      ← ENNReal.ofReal_mul (show 0 ≤ J*p by positivity),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hN'.le),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    change 2*(J*p*(A*S) + (N : ℝ)⁻¹*((A+B)*b*w)) ≤ C*w*(S*p + b/(N : ℝ))
    have hL : 2*(J*A) ≤ C*w := by
      refine le_trans ?_ (le_mul_of_one_le_right (by dsimp [C]; positivity) hw)
      dsimp [C]
      linarith [show 0 ≤ 2*(A+B) by positivity]
    have hR : 2*(A+B) ≤ C := by dsimp [C]; linarith [show 0 ≤ 2*(J*A) by positivity]
    calc
      _ = (2*(J*A))*(S*p) + (2*(A+B))*(w*(b/(N : ℝ))) := by ring
      _ ≤ (C*w)*(S*p) + C*(w*(b/(N : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_right hL (by positivity))
          (mul_le_mul_of_nonneg_right hR (by positivity))
      _ = _ := by ring

end RieszChaos.ProofsB
