module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrWeightedRow
public import ChaosF.Section7.Proofs.ArrWeightedTime
public import ChaosF.Section2.Proofs.ExtRow

/-! # Uniform row second moments, including intervals shorter than the cutoff -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

private theorem arr_weighted_row_short_time {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hf : BaseData T pad Cf cf f) (hφ : ReferenceFlow T pad f φ)
    {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d) (hq : 0 ≤ q)
    {a c e : ℝ} (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad)
    (he : e ∈ paddedWindow T pad) (hce : c ≤ e)
    (x : ℝ → Pos) (hx : Continuous x) :
    (∫ z', ‖(∫ u in c..e, q • outForce χ ζ ε d (x u - (φ u a z').1))‖^2
      ∂(RepulsiveChaos.markLaw f a)) ≤
      (e-c)^2 * (12 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q^2 / d) := by
  let τ := fun u : ℝ => max c (min u e)
  have hτ (u : ℝ) : τ u ∈ Icc c e := ⟨le_max_left _ _, max_le hce (min_le_right _ _)⟩
  have hτeq (u : ℝ) (hu : u ∈ Icc c e) : τ u = u := by
    dsimp [τ]
    rw [min_eq_left hu.2, max_eq_right hu.1]
  have hW : Icc c e ⊆ paddedWindow T pad := fun u hu => ordConnected_Ioo.out hc he hu
  have hJ : Continuous (fun p : ℝ × Phase => φ (τ p.1) a p.2) :=
    (im_cont_var hφ ha hW).comp_continuous
      ((continuous_const.max (continuous_fst.min continuous_const)).prodMk continuous_snd)
      (fun p => ⟨hτ p.1, mem_univ _⟩)
  let E := fun u (z : Phase) => q • outForce χ ζ ε d (x u - (φ (τ u) a z).1)
  let F := fun u z => ‖E u z‖
  let μ := RepulsiveChaos.markLaw f a
  have : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData a ha).1
  have hX : Continuous (fun p : ℝ × Phase => x p.1) := hx.comp continuous_fst
  have hdiff : Measurable (fun p : ℝ × Phase => x p.1 - (φ (τ p.1) a p.2).1) :=
    (hX.sub (continuous_fst.comp hJ)).measurable
  have hOut : Measurable (fun p : ℝ × Phase =>
      outForce χ ζ ε d (x p.1 - (φ (τ p.1) a p.2).1)) :=
    (xt_out_meas hχ hζ hε d).comp hdiff
  have hFm : Measurable (Function.uncurry F) := by
    change Measurable (fun p : ℝ × Phase =>
      ‖q • outForce χ ζ ε d (x p.1 - (φ (τ p.1) a p.2).1)‖)
    exact (hOut.const_smul q).norm
  have hpoint (u : ℝ) (_ : u ∈ Ioc c e) (z : Phase) :
      0 ≤ F u z ∧ F u z ≤ q * (16 / d^2) := by
    refine ⟨norm_nonneg _, ?_⟩
    dsimp [F,E]
    rw [norm_smul, Real.norm_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (xt_out_le hχ hζ hε hd _).2 hq
  have hmoment (u : ℝ) (hu : u ∈ Ioc c e) :
      (∫ z, (F u z)^2 ∂μ) ≤
        12 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q^2 / d := by
    let g := fun z : Phase => ‖outForce χ ζ ε d (x u - z.1)‖^2
    have hg : Measurable g :=
      (((xt_out_meas hχ hζ hε d).comp (measurable_const.sub measurable_fst)).norm).pow_const 2
    have huW := hW (show u ∈ Icc c e from ⟨hu.1.le,hu.2⟩)
    have heq (z : Phase) : F u z ^ 2 = q^2 * g (φ u a z) := by
      dsimp [F,E,g]
      rw [hτeq u ⟨hu.1.le,hu.2⟩, norm_smul, Real.norm_of_nonneg hq, mul_pow]
    simp_rw [heq]
    rw [integral_const_mul, im_transport hf hφ ha huW hg]
    refine (mul_le_mul_of_nonneg_left (xt_sq_mass hf huW hχ hζ hε hd (x u)) (sq_nonneg q)).trans_eq ?_
    rw [inv_div]
    ring
  obtain ⟨_, hGi, hG⟩ := arr_weighted_time μ F hce
    (mul_nonneg hq (by positivity)) hFm hpoint hmoment
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => sq_nonneg _) hGi ?_).trans hG
  filter_upwards [] with z
  have heq : (∫ u in c..e, q • outForce χ ζ ε d (x u - (φ u a z).1)) =
      ∫ u in c..e, E u z := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hce] at hu
    simp only [E, hτeq u hu]
  rw [heq]
  have hnorm := intervalIntegral.norm_integral_le_integral_norm
    (f := fun u => E u z) (μ := volume) hce
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

theorem arr_weighted_row_short (T pad Cf cf : ℝ) :
    ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧
      ∀ {χ ζ : ℝ → ℝ}, RadialCutoff χ → Cutoff ζ →
        ∀ {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase},
        BaseData T pad Cf cf f → ReferenceFlow T pad f φ →
        ∀ {ε d q : ℝ}, 0 < ε → 0 < d → d ≤ 1 → 0 ≤ q →
        ∀ {a c e : ℝ}, a ∈ paddedWindow T pad → c ∈ paddedWindow T pad →
          e ∈ paddedWindow T pad → c ≤ e → e-c ≤ u₀ → e-c ≤ 1 →
          ∀ x : ℝ → Pos, Continuous x →
          (∫ z', ‖(∫ u in c..e, q • outForce χ ζ ε d (x u - (φ u a z').1))‖^2
            ∂(RepulsiveChaos.markLaw f a)) ≤ C*q^2*(e-c)*(1+|Real.log d|)^3 := by
  obtain ⟨B,u₀,hB,hu₀,H2⟩ := arr_weighted_two_ball (T := T) (pad := pad) (Cf := Cf) (cf := cf)
  let A := 2*(1+18432*B)
  let D := 12*RepulsiveChaos.rhoBound Cf cf*RepulsiveChaos.ballVol
  let C := max A D
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨C,u₀,hA.trans_le (le_max_left _ _),hu₀,?_⟩
  intro χ ζ hχ hζ f φ hf hφ ε d q hε hd hd₁ hq a c e ha hc he hce hl hl₁ x hx
  let L := e-c
  have hL : 0 ≤ L := sub_nonneg.mpr hce
  by_cases hlong : d ≤ e-c
  · have hrow := (arr_weighted_row_sq hχ hζ hf hφ hB (H2 hf hφ)).2
      hε hd hd₁ hq ha hc he (sub_pos.mp (hd.trans_le hlong)) hl hl₁ hlong x hx
    exact hrow.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg q)) hL)
      (by positivity))
  · have hD : 0 ≤ D := by
      have hrb := RepulsiveChaos.rhoBound_nonneg (cd := cf) hf.C_pos.le
      have hvol := RepulsiveChaos.ballVol_nonneg
      dsimp [D]
      positivity
    have hratio : L/d ≤ 1 := (div_le_one hd).mpr (le_of_lt (lt_of_not_ge hlong))
    have hg : 1 ≤ (1+|Real.log d|)^3 :=
      one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
    calc
      _ ≤ L^2 * (D*q^2/d) := arr_weighted_row_short_time hf hφ hχ hζ hε hd hq ha hc he hce x hx
      _ = (D*q^2*L)*(L/d) := by ring
      _ ≤ D*q^2*L := mul_le_of_le_one_right (by positivity) hratio
      _ ≤ C*q^2*L := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg q)) hL
      _ ≤ _ := le_mul_of_one_le_right (by positivity : 0 ≤ C*q^2*L) hg

end ChaosF.Proofs
