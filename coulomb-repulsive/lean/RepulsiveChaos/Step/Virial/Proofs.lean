module

public import RepulsiveChaos.Step.Virial.Defs
public import RepulsiveChaos.Infra.Flow
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set Filter Topology Classical
open scoped ENNReal

/-- Rational saturating test. Unlike the sign, it is C¹ at zero. -/
noncomputable def virialSat (a x : ℝ) : ℝ := x/(a+|x|)

noncomputable def virialSatDeriv (a x : ℝ) : ℝ := a/(a+|x|)^2

theorem virialSat_deriv {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (virialSat a) (virialSatDeriv a x) x := by
  rcases lt_trichotomy x 0 with hn | hz | hp
  · have hd := (hasDerivAt_const x a).add (hasDerivAt_abs_neg hn)
    have h := (hasDerivAt_id x).div hd (show a+|x| ≠ 0 by positivity)
    convert h using 1
    · rfl
    · simp [virialSatDeriv,abs_of_neg hn]
  · subst x
    rw [hasDerivAt_iff_tendsto_slope]
    have hcont : ContinuousAt (fun y : ℝ => (a+|y|)⁻¹) 0 := by
      apply ContinuousAt.inv₀
      · exact (continuous_const.add continuous_abs).continuousAt
      · simpa using ha.ne'
    have h : Tendsto (fun y : ℝ => (a+|y|)⁻¹) (𝓝[≠] 0) (𝓝 (a+|0|)⁻¹) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    have heq : (slope (virialSat a) 0) =ᶠ[𝓝[≠] (0:ℝ)] fun y => (a+|y|)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy0 : y ≠ 0 := hy
      rw [slope_def_field]
      simp only [virialSat,abs_zero,add_zero,zero_div,sub_zero]
      field_simp
    have hx := h.congr' heq.symm
    have he : a / a^2 = a⁻¹ := by field_simp
    simpa [virialSatDeriv,he] using hx
  · have hd := (hasDerivAt_const x a).add (hasDerivAt_abs_pos hp)
    have h := (hasDerivAt_id x).div hd (show a+|x| ≠ 0 by positivity)
    convert h using 1
    · rfl
    · simp [virialSatDeriv,abs_of_pos hp]

theorem virialSat_odd (a x : ℝ) : virialSat a (-x) = -virialSat a x := by
  simp [virialSat,abs_neg,neg_div]

theorem virialSat_bound {a : ℝ} (ha : 0 < a) (x : ℝ) : |virialSat a x| ≤ 1 := by
  rw [virialSat,abs_div,abs_of_pos (show 0 < a+|x| by positivity)]
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem virialSat_monotone {a : ℝ} (ha : 0 < a) : Monotone (virialSat a) := by
  exact (strictMono_of_deriv_pos (fun x => by
    rw [(virialSat_deriv ha x).deriv]
    dsimp [virialSatDeriv]; positivity)).monotone

/-- The derivative of U*sat_U is globally Lipschitz with constant 2/U.
Prove by the reciprocal difference formula (including x=0). -/
theorem virialSatDeriv_lip {U : ℝ} (hU : 0 < U) (x y : ℝ) :
    |U*virialSatDeriv U x-U*virialSatDeriv U y| ≤ 2/U*|x-y| := by
  let A := U+|x|
  let B := U+|y|
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hA0 : U ≤ A := by dsimp [A]; linarith [abs_nonneg x]
  have hB0 : U ≤ B := by dsimp [B]; linarith [abs_nonneg y]
  have h1 : |A-B| ≤ |x-y| := by
    dsimp [A,B]; rw [add_sub_add_left_eq_sub]; exact abs_abs_sub_abs_le_abs_sub x y
  change |U*(U/A^2)-U*(U/B^2)| ≤ _
  rw [show U*(U/A^2)-U*(U/B^2) = (U^2*(B-A)*(B+A))/(A^2*B^2)
      by field_simp; ring,abs_div,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ U^2 by positivity),
    abs_of_pos (show 0 < B+A by positivity),abs_sub_comm B A,abs_of_nonneg (show 0 ≤ A^2*B^2 by positivity)]
  rw [div_le_iff₀ (by positivity)]
  have hcoef : U^2*(B+A) ≤ (2/U)*(A^2*B^2) := by
    rw [show 2/U*(A^2*B^2) = 2*(A^2*B^2)/U by ring,le_div_iff₀ hU]
    have hA3 : U^3 ≤ A^3 := pow_le_pow_left₀ hU.le hA0 _
    have hB3 : U^3 ≤ B^3 := pow_le_pow_left₀ hU.le hB0 _
    have hAB : U^3 ≤ A*B^2 := by
      calc U^3 = U*U^2 := by ring
        _ ≤ A*B^2 := mul_le_mul hA0 (pow_le_pow_left₀ hU.le hB0 _) (by positivity) hA.le
    have hBA : U^3 ≤ B*A^2 := by
      calc U^3 = U*U^2 := by ring
        _ ≤ B*A^2 := mul_le_mul hB0 (pow_le_pow_left₀ hU.le hA0 _) (by positivity) hB.le
    have hh1 := mul_le_mul_of_nonneg_right hAB hA.le
    have hh2 := mul_le_mul_of_nonneg_right hBA hB.le
    nlinarith
  calc U^2*|A-B| *(B+A) = (U^2*(B+A))*|A-B| := by ring
    _ ≤ ((2/U)*(A^2*B^2))*|x-y| := mul_le_mul hcoef h1 (abs_nonneg _) (by positivity)
    _ = _ := by ring

noncomputable def virialPhi (η ε y : ℝ) : ℝ := virialSat η y+virialSat ε y
noncomputable def virialPhiD (η ε y : ℝ) : ℝ := virialSatDeriv η y+virialSatDeriv ε y
noncomputable def virialPsi (U u : ℝ) : ℝ := U*virialSat U u
noncomputable def virialPsiD (U u : ℝ) : ℝ := U*virialSatDeriv U u

theorem virialPhi_deriv {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (y : ℝ) :
    HasDerivAt (virialPhi η ε) (virialPhiD η ε y) y :=
  (virialSat_deriv hη y).add (virialSat_deriv hε y)

theorem virialPsi_deriv {U : ℝ} (hU : 0 < U) (u : ℝ) :
    HasDerivAt (virialPsi U) (virialPsiD U u) u :=
  (virialSat_deriv hU u).const_mul U

theorem virialPhi_odd (η ε y : ℝ) :
    virialPhi η ε (-y) = -virialPhi η ε y := by
  simp [virialPhi,virialSat_odd]; ring

theorem virialPsiD_even (U u : ℝ) : virialPsiD U (-u) = virialPsiD U u := by
  simp [virialPsiD,virialSatDeriv]

theorem virialPhi_bound {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (y : ℝ) :
    |virialPhi η ε y| ≤ 2 := by
  exact (abs_add_le _ _).trans (by linarith [virialSat_bound hη y,virialSat_bound hε y])

theorem virialPsi_bound {U : ℝ} (hU : 0 < U) (u : ℝ) : |virialPsi U u| ≤ U := by
  rw [virialPsi,abs_mul,abs_of_pos hU]
  exact mul_le_of_le_one_right hU.le (virialSat_bound hU u)

theorem virialPhi_monotone {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    Monotone (virialPhi η ε) := (virialSat_monotone hη).add (virialSat_monotone hε)

theorem virialPsiD_bounds {U : ℝ} (hU : 0 < U) (u : ℝ) :
    0 ≤ virialPsiD U u ∧ virialPsiD U u ≤ 1 := by
  unfold virialPsiD virialSatDeriv
  refine ⟨by positivity,?_⟩
  rw [mul_div_assoc',div_le_one (by positivity)]
  nlinarith [abs_nonneg u]

theorem virialPsiD_slow {U : ℝ} (hU : 0 < U) (u : ℝ) (hu : |u| ≤ U) :
    1/4 ≤ virialPsiD U u := by
  unfold virialPsiD virialSatDeriv
  rw [mul_div_assoc',le_div_iff₀ (by positivity)]
  have h := pow_le_pow_left₀ (show 0 ≤ U+|u| by positivity) (show U+|u| ≤ 2*U by linarith) 2
  nlinarith

/-- Ordered pair algebra; it is useful to include diagonal terms, which vanish
for the odd observable and odd internal force. -/
theorem virial_accel_swap {ι : Type*} (S : Finset ι)
    (H G : ι → ι → ℝ) (e : ι → ℝ)
    (hH : ∀ i j, H j i = -H i j) (hG : ∀ i j, G j i = -G i j) :
    (∑ i ∈ S, ∑ j ∈ S, H i j *
      ((∑ l ∈ S, G i l)+e i-((∑ l ∈ S, G j l)+e j))) =
      (∑ i ∈ S, ∑ l ∈ S, G i l * (∑ j ∈ S, (H i j-H l j))) +
      2*(∑ i ∈ S, ∑ j ∈ S, H i j * e i) := by
  let a := fun i => (∑ l ∈ S, G i l)+e i
  have h1 : (∑ i ∈ S, ∑ j ∈ S, H i j*a j) =
      -(∑ i ∈ S, ∑ j ∈ S, H i j*a i) := by
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hH j i,neg_mul]
  have h2 : (∑ i ∈ S, ∑ l ∈ S, G i l * (∑ j ∈ S, H l j)) =
      -(∑ i ∈ S, ∑ l ∈ S, G i l*(∑ j ∈ S, H i j)) := by
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hG l i,neg_mul]
  have h3 : (∑ i ∈ S, ∑ l ∈ S, G i l * (∑ j ∈ S, (H i j-H l j))) =
      2*(∑ i ∈ S, ∑ l ∈ S, G i l*(∑ j ∈ S, H i j)) := by
    simp_rw [Finset.sum_sub_distrib,mul_sub,Finset.sum_sub_distrib]
    rw [h2]
    ring
  have heq : (∑ i ∈ S, ∑ j ∈ S, H i j*a i) =
      (∑ i ∈ S, ∑ l ∈ S, G i l*(∑ j ∈ S, H i j)) +
      (∑ i ∈ S, ∑ j ∈ S, H i j*e i) := by
    simp only [a,mul_add,Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  change (∑ i ∈ S,∑ j ∈ S,H i j*(a i-a j)) = _
  rw [h3]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [h1,heq]
  ring

theorem virial_coordinate_force_lower {ι : Type*} (S : Finset ι)
    (x v e : ι → ℝ) (F R : ι → ι → ℝ) (η ε U : ℝ)
    (hη : 0 < η) (hε : 0 < ε) (hU : 0 < U)
    (hF : ∀ i j, 0 ≤ F i j) (hFs : ∀ i j, F i j = F j i)
    (hR : ∀ i j, |x i-x j| ≤ R i j) (hRs : ∀ i j, R i j = R j i) :
    let G := fun i j => (F i j/R i j)*(x i-x j)
    let H := fun i j => virialPhi η ε (x i-x j)*virialPsiD U (v i-v j)
    (∑ i ∈ S, ∑ j ∈ S, H i j *
      ((∑ l ∈ S, G i l)+e i-((∑ l ∈ S, G j l)+e j))) ≥
      (∑ i ∈ S, ∑ l ∈ S, G i l * H i l) -
        (4*(S.card : ℝ)/U)*(∑ i ∈ S, ∑ l ∈ S, F i l*|v i-v l|) -
        4*(S.card : ℝ)*(∑ i ∈ S, |e i|) := by
  classical
  let G := fun i j => (F i j/R i j)*(x i-x j)
  let H := fun i j => virialPhi η ε (x i-x j)*virialPsiD U (v i-v j)
  change _ ≥ (∑ i ∈ S,∑ l ∈ S,G i l*H i l) -
    (4*(S.card : ℝ)/U)*(∑ i ∈ S,∑ l ∈ S,F i l*|v i-v l|) -
    4*(S.card : ℝ)*(∑ i ∈ S,|e i|)
  have hGsk : ∀ i j, G j i = -G i j := by
    intro i j; dsimp [G]; rw [← hFs i j,← hRs i j]; ring
  have hHsk : ∀ i j, H j i = -H i j := by
    intro i j; dsimp [H]
    rw [show x j-x i = -(x i-x j) by ring,show v j-v i = -(v i-v j) by ring,
      virialPhi_odd,virialPsiD_even,neg_mul]
  have hGabs : ∀ i j, |G i j| ≤ F i j := by
    intro i j
    have hR0 := (abs_nonneg (x i-x j)).trans (hR i j)
    dsimp [G]
    rw [abs_mul,abs_of_nonneg (div_nonneg (hF i j) hR0)]
    by_cases hz : R i j=0
    · simp [hz,hF i j]
    · have hr := lt_of_le_of_ne hR0 (Ne.symm hz)
      rw [div_mul_eq_mul_div, div_le_iff₀ hr]
      exact mul_le_mul_of_nonneg_left (hR i j) (hF i j)
  have hHabs : ∀ i j, |H i j| ≤ 2 := by
    intro i j
    dsimp [H]
    rw [abs_mul,abs_of_nonneg (virialPsiD_bounds hU _).1]
    calc |virialPhi η ε (x i-x j)| *virialPsiD U (v i-v j) ≤
        2*virialPsiD U (v i-v j) := mul_le_mul_of_nonneg_right (virialPhi_bound hη hε _) (virialPsiD_bounds hU _).1
      _ ≤ 2 := by linarith [(virialPsiD_bounds hU (v i-v j)).2]
  have hthird : ∀ i l j, (if j=l then G i l*H i l else 0) -
      4/U*F i l*|v i-v l| ≤ G i l*(H i j-H l j) := by
    intro i l j
    have he0 : 0 ≤ 4/U*F i l*|v i-v l| := by have := hF i l; positivity
    by_cases he : j=l
    · subst j
      have hz : H l l = 0 := by simp [H,virialPhi,virialSat]
      rw [ite_eq_left rfl,hz,sub_zero]
      linarith
    · rw [ite_eq_right he,zero_sub]
      let A := virialPhi η ε (x i-x j)
      let B := virialPhi η ε (x l-x j)
      let P := virialPsiD U (v i-v j)
      let Q := virialPsiD U (v l-v j)
      have heq : G i l*(H i j-H l j) =
          G i l*(A-B)*P+G i l*B*(P-Q) := by dsimp [H,A,B,P,Q]; ring
      have hmon : 0 ≤ G i l*(A-B)*P := by
        have hR0 : 0 ≤ R i l := (abs_nonneg _).trans (hR i l)
        have hK : 0 ≤ F i l/R i l := div_nonneg (hF i l) hR0
        have h1 : 0 ≤ (x i-x l)*(A-B) := by
          by_cases h : x l ≤ x i
          · exact mul_nonneg (sub_nonneg.mpr h)
              (sub_nonneg.mpr (virialPhi_monotone hη hε (sub_le_sub_right h _)))
          · have h' : x i ≤ x l := le_of_lt (lt_of_not_ge h)
            exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h')
              (sub_nonpos.mpr (virialPhi_monotone hη hε (sub_le_sub_right h' _)))
        dsimp [G]
        rw [mul_assoc (F i l/R i l) (x i-x l) (A-B)]
        exact mul_nonneg (mul_nonneg hK h1) (virialPsiD_bounds hU _).1
      have hPQ : |P-Q| ≤ 2/U*|v i-v l| := by
        have hh := virialSatDeriv_lip hU (v i-v j) (v l-v j)
        rw [show v i-v j-(v l-v j)=v i-v l by ring] at hh
        exact hh
      have hB := virialPhi_bound hη hε (x l-x j)
      have hErr : |G i l*B*(P-Q)| ≤ 4/U*F i l*|v i-v l| := by
        rw [abs_mul,abs_mul]
        have hm := mul_le_mul (mul_le_mul (hGabs i l) hB (abs_nonneg _) (hF i l)) hPQ
          (abs_nonneg _) (show 0 ≤ F i l*2 by have := hF i l; positivity)
        calc |G i l| *|B| *|P-Q| ≤ F i l*2*(2/U*|v i-v l|) := hm
          _ = _ := by ring
      rw [heq]
      linarith [(abs_le.mp hErr).1]
  have hsum : ∀ i ∈ S, ∀ l ∈ S,
      G i l*(∑ j ∈ S, (H i j-H l j)) ≥
        G i l*H i l - (S.card : ℝ)*(4/U*F i l*|v i-v l|) := by
    intro i hi l hl
    have hh := Finset.sum_le_sum (fun j (_hj : j ∈ S) => hthird i l j)
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_ite_eq' _ _,
      ite_eq_left hl,← Finset.mul_sum] at hh
    exact hh
  have hsum2 : (∑ i ∈ S,∑ l ∈ S,G i l*(∑ j ∈ S,(H i j-H l j))) ≥
      (∑ i ∈ S,∑ l ∈ S,G i l*H i l) -
        (4*(S.card : ℝ)/U)*(∑ i ∈ S,∑ l ∈ S,F i l*|v i-v l|) := by
    have hh := Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun l hl => hsum i hi l hl))
    simp only [Finset.sum_sub_distrib] at hh
    have heq : (∑ i ∈ S, ∑ l ∈ S, (S.card : ℝ)*(4/U*F i l*|v i-v l|)) =
        (4*(S.card : ℝ)/U)*(∑ i ∈ S,∑ l ∈ S,F i l*|v i-v l|) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [heq] at hh
    simpa only [Finset.sum_sub_distrib] using hh
  have hext : -(2*(S.card : ℝ)*(∑ i ∈ S, |e i|)) ≤
      ∑ i ∈ S,∑ j ∈ S,H i j*e i := by
    have hbound : ∀ i j, -(2*|e i|) ≤ H i j*e i := by
      intro i j
      have hh : |H i j*e i| ≤ 2*|e i| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hHabs i j) (abs_nonneg _)
      exact (abs_le.mp hh).1
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ S) =>
      Finset.sum_le_sum (fun j (_ : j ∈ S) => hbound i j))
    simp only [Finset.sum_neg_distrib,Finset.sum_const,nsmul_eq_mul] at hh
    rw [show (∑ i ∈ S,(S.card : ℝ)*(2*|e i|)) =
      2*(S.card : ℝ)*(∑ i ∈ S,|e i|) by simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)] at hh
    exact hh
  rw [virial_accel_swap S H G e hHsk hGsk]
  linarith

theorem coord_abs_le_norm (X : Pos) (j : Fin 3) : |X j| ≤ ‖X‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le X j

theorem virialPair_lower (η ε U s F : ℝ) (X W : Pos)
    (hη : 0 < η) (hε : 0 < ε) (hs : 0 < s) (hU : s ≤ U)
    (hF : 0 ≤ F) (hR : η ≤ ‖X‖)
    (hcap : F ≤ 4*s^2*ε/(ε+‖X‖)^2) :
    (1/16 : ℝ)*F*(1+‖W‖/s) ≤
      ∑ j : Fin 3, (virialPhiD η ε (X j)*W j*virialPsi U (W j) +
        ((F/‖X‖)*(X j))*(virialPhi η ε (X j)*virialPsiD U (W j))) := by
  have hU0 := hs.trans_le hU
  have hR0 := hη.trans_le hR
  have hW0 : 0 ≤ ‖W‖ := norm_nonneg _
  let A := fun j : Fin 3 => virialPhiD η ε (X j)*W j*virialPsi U (W j)
  let B := fun j : Fin 3 => ((F/‖X‖)*(X j))*(virialPhi η ε (X j)*virialPsiD U (W j))
  have hnormX : (∑ j : Fin 3, (X j)^2) = ‖X‖^2 := (EuclideanSpace.real_norm_sq_eq X).symm
  have hnormW : (∑ j : Fin 3, (W j)^2) = ‖W‖^2 := (EuclideanSpace.real_norm_sq_eq W).symm
  have hXD : ∀ j, ε/(ε+‖X‖)^2 ≤ virialPhiD η ε (X j) := by
    intro j; dsimp [virialPhiD,virialSatDeriv]
    have h := div_le_div_of_nonneg_left hε.le
      (show 0 < (ε+|X j|)^2 by positivity)
      (pow_le_pow_left₀ (by positivity)
        (add_le_add_right (coord_abs_le_norm X j) ε) 2)
    linarith [show 0 ≤ η/(η+|X j|)^2 by positivity]
  have htransport : ∀ j, (ε/(ε+‖X‖)^2)*(U/(U+‖W‖))*(W j)^2 ≤ A j := by
    intro j
    have h := div_le_div_of_nonneg_left hU0.le
      (show 0 < U+|W j| by positivity) (add_le_add_right (coord_abs_le_norm W j) U)
    have hh := mul_le_mul (hXD j) h (by positivity)
      (show 0 ≤ virialPhiD η ε (X j) by
        dsimp [virialPhiD,virialSatDeriv]; positivity)
    have hh2 := mul_le_mul_of_nonneg_right hh (sq_nonneg (W j))
    convert hh2 using 1
    dsimp [A,virialPsi,virialSat]
    ring
  have hA : (ε/(ε+‖X‖)^2)*(U/(U+‖W‖))*‖W‖^2 ≤ ∑ j,A j := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3)))=>htransport j)
    rw [← Finset.mul_sum,hnormW] at h
    exact h
  have hPhiX : ∀ j, (X j)^2/(2*‖X‖) ≤ X j*virialPhi η ε (X j) := by
    intro j; dsimp [virialPhi,virialSat]
    have h1 := div_le_div_of_nonneg_left (sq_nonneg (X j)) (show 0 < η+|X j| by positivity)
      (show η+|X j| ≤ 2*‖X‖ by linarith [coord_abs_le_norm X j])
    have h2 : 0 ≤ (X j)^2/(ε+|X j|) := by positivity
    calc (X j)^2/(2*‖X‖) ≤ (X j)^2/(η+|X j|) := h1
      _ ≤ (X j)^2/(η+|X j|)+(X j)^2/(ε+|X j|) := le_add_of_nonneg_right h2
      _ = _ := by ring
  have hB0 : ∀ j, 0 ≤ B j := by
    intro j
    have h1 : 0 ≤ X j*virialPhi η ε (X j) :=
      (show 0 ≤ (X j)^2/(2*‖X‖) by positivity).trans (hPhiX j)
    dsimp [B]
    rw [show F/‖X‖*X j*(virialPhi η ε (X j)*virialPsiD U (W j)) =
      (F/‖X‖)*(X j*virialPhi η ε (X j))*virialPsiD U (W j) by ring]
    exact mul_nonneg (mul_nonneg (div_nonneg hF hR0.le) h1) (virialPsiD_bounds hU0 _).1
  change _ ≤ ∑ j, (A j+B j)
  rw [Finset.sum_add_distrib]
  by_cases hslow : ‖W‖ ≤ s
  · have hB : F/8 ≤ ∑ j, B j := by
      have hPt : ∀ j, (F/(8*‖X‖^2))*(X j)^2 ≤ B j := by
        intro j
        have hp := virialPsiD_slow hU0 (W j) ((coord_abs_le_norm W j).trans (hslow.trans hU))
        have hx := hPhiX j
        have hh := mul_le_mul hx hp (by norm_num) (show 0 ≤ X j*virialPhi η ε (X j) from
          (show 0 ≤ (X j)^2/(2*‖X‖) by positivity).trans hx)
        have hmul := mul_le_mul_of_nonneg_left hh (div_nonneg hF hR0.le)
        convert hmul using 1 <;> dsimp [B] <;> field_simp <;> ring
      have h := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => hPt j)
      rw [← Finset.mul_sum,hnormX] at h
      have he : F/(8*‖X‖^2)*‖X‖^2 = F/8 := by field_simp
      rwa [he] at h
    have hload : 1+‖W‖/s ≤ 2 := by linarith [(div_le_one hs).mpr hslow]
    have hsmall : (1/16 : ℝ)*F*(1+‖W‖/s) ≤ F/8 := by
      have h := mul_le_mul_of_nonneg_left hload (show 0 ≤ (1/16:ℝ)*F by positivity)
      nlinarith
    have hA0 : 0 ≤ ∑ j,A j := (show 0 ≤ (ε/(ε+‖X‖)^2)*(U/(U+‖W‖))*‖W‖^2 by positivity).trans hA
    linarith
  · have hspeed : s ≤ ‖W‖ := (lt_of_not_ge hslow).le
    have hUhalf : s/2 ≤ U/(U+‖W‖)*‖W‖ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hspeed hU0.le,mul_le_mul_of_nonneg_right hU hW0]
    have hA1 : ε/(ε+‖X‖)^2*(s/2)*‖W‖ ≤ ∑ j,A j := by
      refine le_trans ?_ hA
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUhalf
        (show 0 ≤ ε/(ε+‖X‖)^2 by positivity)) hW0
      nlinarith
    have hAF : F*‖W‖/(8*s) ≤ ε/(ε+‖X‖)^2*(s/2)*‖W‖ := by
      have hh := mul_le_mul_of_nonneg_right hcap (show 0 ≤ ‖W‖/(8*s) by positivity)
      convert hh using 1 <;> field_simp <;> ring
    have hload : (1:ℝ) ≤ ‖W‖/s := (le_div_iff₀ hs).mpr (by simpa using hspeed)
    have hgoal : (1/16:ℝ)*F*(1+‖W‖/s) ≤ F*‖W‖/(8*s) := by
      have hh := mul_le_mul_of_nonneg_left hload hF
      calc (1/16:ℝ)*F*(1+‖W‖/s) ≤ (1/8:ℝ)*F*(‖W‖/s) := by nlinarith
        _ = _ := by ring
    have hBsum : 0 ≤ ∑ j,B j := Finset.sum_nonneg (fun j _ => hB0 j)
    linarith [hgoal.trans (hAF.trans hA1)]

noncomputable def virialPairRate (η ε U : ℝ) (X W A : Pos) : ℝ :=
  ∑ j : Fin 3, (virialPhiD η ε (X j)*W j*virialPsi U (W j) +
    virialPhi η ε (X j)*virialPsiD U (W j)*A j)

theorem virial_array_rate {ι : Type*} (S : Finset ι)
    (X V Acc ext : ι → Pos) (F : ι → ι → ℝ) (η ε U s : ℝ)
    (hη : 0 < η) (hε : 0 < ε) (hs : 0 < s) (hU : s ≤ U)
    (hF : ∀ i l, 0 ≤ F i l) (hFs : ∀ i l, F i l = F l i) (hFd : ∀ i, F i i = 0)
    (hsep : ∀ i l, i ≠ l → η ≤ ‖X i-X l‖)
    (hcap : ∀ i l, F i l ≤ 4*s^2*ε/(ε+‖X i-X l‖)^2)
    (hacc : ∀ i, Acc i = (∑ l ∈ S, (F i l/‖X i-X l‖) • (X i-X l))+ext i) :
    (1/16:ℝ)*(∑ i ∈ S,∑ l ∈ S,F i l*(1+‖V i-V l‖/s)) ≤
      (∑ i ∈ S,∑ l ∈ S,virialPairRate η ε U (X i-X l) (V i-V l) (Acc i-Acc l)) +
      (12*(S.card : ℝ)/U)*(∑ i ∈ S,∑ l ∈ S,F i l*‖V i-V l‖) +
      12*(S.card : ℝ)*(∑ i ∈ S, ‖ext i‖) := by
  classical
  have hUpos := hs.trans_le hU
  let R := fun i l => ‖X i-X l‖
  let A := fun i l (j : Fin 3) =>
    virialPhiD η ε ((X i-X l) j)*(V i-V l) j*virialPsi U ((V i-V l) j)
  let B := fun i l (j : Fin 3) =>
    (F i l/R i l)*((X i-X l) j)*
      (virialPhi η ε ((X i-X l) j)*virialPsiD U ((V i-V l) j))
  let C := fun i l (j : Fin 3) =>
      virialPhi η ε ((X i-X l) j)*virialPsiD U ((V i-V l) j)*((Acc i-Acc l) j)
  have hforce : ∀ j : Fin 3,
      (∑ i ∈ S,∑ l ∈ S,B i l j) -
        (4*(S.card : ℝ)/U)*(∑ i ∈ S,∑ l ∈ S,F i l*‖V i-V l‖) -
        4*(S.card : ℝ)*(∑ i ∈ S,‖ext i‖) ≤
      ∑ i ∈ S,∑ l ∈ S,C i l j := by
    intro j
    have hR : ∀ i l, |X i j-X l j| ≤ R i l := by
      intro i l; exact coord_abs_le_norm (X i-X l) j
    have hRs : ∀ i l, R i l = R l i := fun i l => norm_sub_rev _ _
    have hf := virial_coordinate_force_lower S (fun i => X i j) (fun i => V i j)
      (fun i => ext i j) F R η ε U hη hε hUpos hF hFs hR hRs
    dsimp only at hf
    have haccj : ∀ i, Acc i j = (∑ l ∈ S, (F i l/R i l)*(X i j-X l j))+ext i j := by
      intro i
      rw [hacc i]
      simp [R,PiLp.add_apply,Finset.sum_apply]
    have hf' : (∑ i ∈ S,∑ l ∈ S,B i l j) -
        (4*(S.card : ℝ)/U)*(∑ i ∈ S,∑ l ∈ S,F i l*|V i j-V l j|) -
        4*(S.card : ℝ)*(∑ i ∈ S,|ext i j|) ≤
      ∑ i ∈ S,∑ l ∈ S,C i l j := by
      simp only [B,C,PiLp.sub_apply]
      simp_rw [haccj]
      exact hf
    have h1 : (∑ i ∈ S,∑ l ∈ S,F i l*|V i j-V l j|) ≤
        ∑ i ∈ S,∑ l ∈ S,F i l*‖V i-V l‖ :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun l _ =>
        mul_le_mul_of_nonneg_left (coord_abs_le_norm (V i-V l) j) (hF i l)))
    have h2 : (∑ i ∈ S, |ext i j|) ≤ ∑ i ∈ S, ‖ext i‖ :=
      Finset.sum_le_sum (fun i _ => coord_abs_le_norm (ext i) j)
    have h1' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*(S.card : ℝ)/U by positivity)
    have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4*(S.card : ℝ) by positivity)
    linarith
  have hsum : (∑ j : Fin 3, ∑ i ∈ S,∑ l ∈ S,B i l j) -
        (12*(S.card : ℝ)/U)*(∑ i ∈ S,∑ l ∈ S,F i l*‖V i-V l‖) -
        12*(S.card : ℝ)*(∑ i ∈ S,‖ext i‖) ≤
      ∑ j : Fin 3,∑ i ∈ S,∑ l ∈ S,C i l j := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => hforce j)
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
    ring_nf at h ⊢
    exact h
  have hpair : ∀ i l, (1/16:ℝ)*F i l*(1+‖V i-V l‖/s) ≤
      ∑ j : Fin 3,(A i l j+B i l j) := by
    intro i l
    by_cases h : i=l
    · subst l
      simp [A,B,hFd,virialPhi,virialPsi,virialSat]
    · exact virialPair_lower η ε U s (F i l) (X i-X l) (V i-V l)
        hη hε hs hU (hF i l) (hsep i l h) (hcap i l)
  have hsumPair := Finset.sum_le_sum (fun i (_ : i ∈ S) =>
    Finset.sum_le_sum (fun l (_ : l ∈ S) => hpair i l))
  simp only [Finset.sum_add_distrib] at hsumPair
  have hrw : (∑ i ∈ S,∑ l ∈ S,(1/16:ℝ)*F i l*(1+‖V i-V l‖/s)) =
      (1/16:ℝ)*(∑ i ∈ S,∑ l ∈ S,F i l*(1+‖V i-V l‖/s)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => by ring))
  rw [hrw] at hsumPair
  have hsum_order (D : ι → ι → Fin 3 → ℝ) :
      (∑ j : Fin 3, ∑ i ∈ S,∑ l ∈ S,D i l j) = ∑ i ∈ S,∑ l ∈ S,∑ j : Fin 3,D i l j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hsum_order B,hsum_order C] at hsum
  have hrate : (∑ i ∈ S,∑ l ∈ S,virialPairRate η ε U (X i-X l) (V i-V l) (Acc i-Acc l)) =
      (∑ i ∈ S,∑ l ∈ S,∑ j,A i l j) + ∑ i ∈ S,∑ l ∈ S,∑ j,C i l j := by
    simp only [virialPairRate,Finset.sum_add_distrib,A,C]
  rw [hrate]
  linarith

/-- The radial core is parallel to displacement, with a nonnegative coefficient. -/
theorem virial_core_radial {ε σ : ℝ} (hε : 0 < ε) (x : Pos) :
    coreForce ε σ x = (‖coreForce ε σ x‖/‖x‖) • x := by
  by_cases hz : x=0
  · subst x; simp [coreForce]
  · have hn := norm_pos_iff.mpr hz
    have hreal : ∃ a : ℝ, 0 ≤ a ∧ coreForce ε σ x = a • x := by
      by_cases h : ε ≤ ‖x‖
      · refine ⟨(‖x‖^3)⁻¹, by positivity,?_⟩
        simp [coreForce,h,hz,CoulombCutoff.coulombKernel]
      · refine ⟨ε^(-3:ℝ)*(‖x‖/ε)^(-σ),by positivity,?_⟩
        simp [coreForce,h,hz]
    obtain ⟨a,ha,he⟩ := hreal
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,mul_div_cancel_right₀ _ hn.ne']

theorem virial_core_cap {ε σ : ℝ} (hε : 0 < ε) (hσ : σ < 1) (x : Pos) :
    ‖coreForce ε σ x‖ ≤ 4/(ε+‖x‖)^2 := by
  by_cases hz : x=0
  · subst x; simp [coreForce]; positivity
  have hn := norm_pos_iff.mpr hz
  by_cases h : ε ≤ ‖x‖
  · rw [coreForce,ite_eq_right hz,ite_eq_left h,CoulombCutoff.coulombKernel,one_mul,norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have he : (‖x‖^3)⁻¹*‖x‖ = (‖x‖^2)⁻¹ := by field_simp
    rw [he,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have hh := pow_le_pow_left₀ (show 0 ≤ ε+‖x‖ by positivity)
      (show ε+‖x‖ ≤ 2*‖x‖ by linarith) 2
    nlinarith
  · have h' := lt_of_not_ge h
    rw [coreForce,ite_eq_right hz,ite_eq_right h,norm_smul,Real.norm_of_nonneg (by positivity)]
    have hE : ε^(-3:ℝ)*ε = ε^(-2:ℝ) := by
      calc ε^(-3:ℝ)*ε = ε^(-3:ℝ)*ε^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hε]; norm_num
    have he : ε^(-3:ℝ)*(‖x‖/ε)^(-σ)*‖x‖ =
        ε^(-2:ℝ)*(‖x‖/ε)^(1-σ) := by
      calc _ = ε^(-3:ℝ)*ε*((‖x‖/ε)^(-σ)*(‖x‖/ε)) := by field_simp
        _ = _ := by
          rw [hE]
          congr 1
          calc _ = (‖x‖/ε)^(-σ)*(‖x‖/ε)^(1:ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add (div_pos hn hε)]; congr 1; ring
    rw [he]
    have hh := Real.rpow_le_rpow (div_nonneg hn.le hε.le)
      ((div_le_one hε).mpr h'.le) (show 0 ≤ 1-σ by linarith)
    rw [Real.one_rpow] at hh
    calc ε^(-2:ℝ)*(‖x‖/ε)^(1-σ) ≤ ε^(-2:ℝ) := mul_le_of_le_one_right (by positivity) hh
      _ ≤ _ := by
        rw [Real.rpow_neg hε.le,Real.rpow_two,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_le_pow_left₀ (show 0 ≤ ε+‖x‖ by positivity) (show ε+‖x‖ ≤ 2*ε by linarith) 2]

theorem virial_core_odd (ε σ : ℝ) (x : Pos) :
    coreForce ε σ (-x) = -(coreForce ε σ x) := by
  by_cases hx : x=0
  · subst x; simp [coreForce]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    by_cases h : ε ≤ ‖x‖ <;> simp [coreForce,hx,hnx,h,CoulombCutoff.coulombKernel]

theorem virial_core_measurable (ε σ : ℝ) : Measurable (coreForce ε σ) := by
  unfold coreForce
  apply Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
  apply Measurable.ite (measurableSet_le measurable_const measurable_norm)
  · unfold CoulombCutoff.coulombKernel
    fun_prop
  · fun_prop

theorem virial_actual_trajectory {N : ℕ} {δ σ : ℝ} {Z : Config N} (hZ : Z ∈ goodInitial δ σ) :
    IsEntireTrajectory δ σ Z (fun t => particleFlow δ σ t Z) := by
  unfold particleFlow
  simp only [dite_eq_left hZ]
  exact Classical.choose_spec hZ

noncomputable def virialPairTest (η ε U : ℝ) (X W : Pos) : ℝ :=
  ∑ j : Fin 3, virialPhi η ε (X j)*virialPsi U (W j)

theorem virialPairTest_bound {η ε U : ℝ} (hη : 0 < η) (hε : 0 < ε) (hU : 0 < U)
    (X W : Pos) : |virialPairTest η ε U X W| ≤ 6*U := by
  unfold virialPairTest
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ j : Fin 3, ‖virialPhi η ε (X j)*virialPsi U (W j)‖) ≤ (∑ _j : Fin 3, 2*U) := by
      apply Finset.sum_le_sum
      intro j _
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (virialPhi_bound hη hε _) (virialPsi_bound hU _) (abs_nonneg _) (by norm_num)
    _ = _ := by simp; ring

theorem virialPairTest_deriv {η ε U : ℝ} (hη : 0 < η) (hε : 0 < ε) (hU : 0 < U)
    (X W A : ℝ → Pos) (t : ℝ) (hX : HasDerivAt X (W t) t) (hW : HasDerivAt W (A t) t) :
    HasDerivAt (fun u => virialPairTest η ε U (X u) (W u))
      (virialPairRate η ε U (X t) (W t) (A t)) t := by
  unfold virialPairTest virialPairRate
  apply HasDerivAt.fun_sum
  intro j _
  have hx := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hX
  have hw := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hW
  have hφ := (virialPhi_deriv hη hε (X t j)).comp t hx
  have hψ := (virialPsi_deriv hU (W t j)).comp t hw
  convert hφ.mul hψ using 1
  · rfl
  · simp [Function.comp_def]; ring

/-- Integrating the ordered active-pair derivatives charges precisely one
start and one end value per pair, including simultaneous entry times. -/
theorem virial_active_integral_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (entry : ι → ℝ) (a b : ℝ) (hab : a ≤ b) (U : ℝ) (hU : 0 ≤ U)
    (P D : ι → ι → ℝ → ℝ)
    (hD : ∀ i j t, HasDerivAt (P i j) (D i j t) t)
    (hDi : ∀ i j, IntegrableOn (D i j) (Icc a b))
    (hP : ∀ i j, ∀ t ∈ Icc a b, |P i j t| ≤ 6*U) :
    let S := fun t => Finset.univ.filter (fun i => entry i ≤ t)
    (∫ t in Icc a b, ∑ i ∈ S t,∑ j ∈ S t,D i j t) ≤
      12*U*((S b).card : ℝ)^2 := by
  classical
  let S := fun t => Finset.univ.filter (fun i => entry i ≤ t)
  let Q := S b
  let start := fun i j => max (entry i) (entry j)
  let G := fun i j => (Ici (start i j)).indicator (D i j)
  change (∫ t in Icc a b, ∑ i ∈ S t,∑ j ∈ S t,D i j t) ≤ 12*U*(Q.card : ℝ)^2
  have hpoint : ∀ t ∈ Icc a b,
      (∑ i ∈ S t,∑ j ∈ S t,D i j t) = ∑ i ∈ Q,∑ j ∈ Q,G i j t := by
    intro t ht
    have heq : S t = Q.filter (fun i => entry i ≤ t) := by ext i; simp [S,Q]; exact fun h => h.trans ht.2
    rw [heq]
    simp only [Finset.sum_filter, G, Set.indicator_apply, mem_Ici, start, max_le_iff]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : entry i ≤ t
    · simp [h]
    · simp [h]
  rw [setIntegral_congr_fun measurableSet_Icc hpoint]
  have hGi : ∀ i j, IntegrableOn (G i j) (Icc a b) :=
    fun i j => (hDi i j).indicator measurableSet_Ici
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hGi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hGi _ j)]
  have hpair : ∀ i ∈ Q, ∀ j ∈ Q, (∫ t in Icc a b,G i j t) ≤ 12*U := by
    intro i hi j hj
    let c := max a (start i j)
    have hi' : entry i ≤ b := (Finset.mem_filter.mp hi).2
    have hj' : entry j ≤ b := (Finset.mem_filter.mp hj).2
    have hc : c ≤ b := max_le hab (max_le hi' hj')
    have hca : a ≤ c := le_max_left _ _
    have heq : (Ici (start i j)) ∩ Icc a b = Icc c b := by
      ext t; simp [c,Icc, Ici, max_le_iff]; tauto
    have hbound := hDi i j
    have hint : IntervalIntegrable (D i j) volume c b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hc).mpr
        (hbound.mono_set (Icc_subset_Icc_left hca))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD i j t) hint
    rw [intervalIntegral.integral_of_le hc,← integral_Icc_eq_integral_Ioc] at hFTC
    change (∫ t in Icc a b, (Ici (start i j)).indicator (D i j) t) ≤ 12*U
    rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
      heq,hFTC]
    have h1 := hP i j c ⟨hca,hc⟩
    have h2 := hP i j b ⟨hab,le_rfl⟩
    linarith [(abs_le.mp h1).1,(abs_le.mp h2).2]
  calc (∑ i ∈ Q,∑ j ∈ Q,∫ t in Icc a b,G i j t) ≤ ∑ i ∈ Q,∑ j ∈ Q,12*U :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hpair i hi j hj))
    _ = _ := by simp; ring

/-- Any finite active double sum of continuous pair functions is integrable on
compact time intervals, by the entry-time indicators. -/
theorem virial_active_integrable {N : ℕ} (entry : Fin N → ℝ) (a b : ℝ)
    (g : Fin N → Fin N → ℝ → ℝ) (hg : ∀ i j, Continuous (g i j)) :
    IntegrableOn (fun t => ∑ i ∈ activeLabels entry t,∑ j ∈ activeLabels entry t,g i j t) (Icc a b) := by
  classical
  have heq : (fun t => ∑ i ∈ activeLabels entry t,∑ j ∈ activeLabels entry t,g i j t) =
    fun t => ∑ i,∑ j,(Ici (max (entry i) (entry j))).indicator (g i j) t := by
    funext t
    simp only [activeLabels,Finset.sum_filter,Set.indicator_apply,mem_Ici,max_le_iff]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : entry i ≤ t <;> simp [h]
  rw [heq]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    ((hg i j).continuousOn.integrableOn_compact isCompact_Icc).indicator measurableSet_Ici))

theorem virial_exterior_integrable {N : ℕ} (entry : Fin N → ℝ) (a b : ℝ)
    (g : Fin N → Fin N → ℝ → ℝ) (hg : ∀ i j, Continuous (g i j)) :
    IntegrableOn (fun t => ∑ i ∈ activeLabels entry t,
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ activeLabels entry t),g i j t) (Icc a b) := by
  classical
  have heq : (fun t => ∑ i ∈ activeLabels entry t,
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ activeLabels entry t),g i j t) =
    fun t => ∑ i,∑ j,(Ico (entry i) (entry j)).indicator (g i j) t := by
    funext t
    simp only [activeLabels,Finset.sum_filter,Set.indicator_apply,mem_Ico,Finset.mem_univ,true_and,not_le]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : entry i ≤ t <;> simp [h,Finset.sum_filter]
  rw [heq]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    ((hg i j).continuousOn.integrableOn_compact isCompact_Icc).indicator measurableSet_Ico))

/-- On a compact collision-free path there is a positive common minimum pair
separation (if the system has no distinct pair, any positive number works). -/
theorem virial_uniform_separation {N : ℕ} (X : ℝ → Fin N → Pos) (a b : ℝ)
    (hab : a ≤ b) (hX : ∀ i, Continuous fun t => X t i)
    (hsep : ∀ t ∈ Icc a b, ∀ i j, i ≠ j → X t i ≠ X t j) :
    ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Icc a b, ∀ i j, i ≠ j → η ≤ ‖X t i-X t j‖ := by
  classical
  have hI : (Icc a b).Nonempty := ⟨a,le_rfl,hab⟩
  have hpos : ∀ i j : Fin N, ∃ c > 0, ∀ t ∈ Icc a b, i ≠ j → c ≤ ‖X t i-X t j‖ := by
    intro i j
    by_cases h : i=j
    · exact ⟨1,one_pos,fun t ht hne => False.elim (hne h)⟩
    · obtain ⟨t,ht,htmin⟩ := isCompact_Icc.exists_isMinOn hI
        ((hX i).sub (hX j)).norm.continuousOn
      exact ⟨‖X t i-X t j‖,norm_pos_iff.mpr (sub_ne_zero.mpr (hsep t ht i j h)),
        fun u hu _ => htmin hu⟩
  choose c hc hcb using hpos
  let D := (Finset.univ : Finset (Fin N × Fin N)).image (fun p => c p.1 p.2)
  have hD : (insert 1 D).Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let η := (insert 1 D).min' hD
  have hη : 0 < η := by
    dsimp [η]
    have h := Finset.min'_mem _ hD
    rcases Finset.mem_insert.mp h with he | he
    · rw [he]; exact one_pos
    · obtain ⟨p,_,hp⟩ := Finset.mem_image.mp he
      rw [← hp]; exact hc _ _
  refine ⟨η,hη,?_⟩
  intro t ht i j hne
  have hh : c i j ∈ insert 1 D := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)
  exact (Finset.min'_le _ _ hh).trans (hcb i j t ht hne)

set_option maxHeartbeats 2000000 in
theorem projected_virial_proof (δ σ : ℝ) (_hδ : 0 < δ) (_hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ Z : Config N, Z ∈ goodInitial δ σ →
    ∀ a b : ℝ, a ≤ b → ∀ k : ℕ, 1 ≤ k →
    ∀ entry : Fin N → ℝ, (∀ t ∈ Icc a b, (activeLabels entry t).card ≤ k) →
      physicalWeightedWork δ σ (fun t => particleFlow δ σ t Z) (activeLabels entry) a b ≤
        C*((k:ℝ)^3*scatterS δ N +
          k*physicalExterior δ σ (fun t => particleFlow δ σ t Z) (activeLabels entry) a b) := by
  classical
  refine ⟨200000,by norm_num,?_⟩
  intro N hN Z hZ a b hab k hk entry hcard
  let ε := coreRadius δ N
  let q := charge N
  let s := scatterS δ N
  let U := 512*(k:ℝ)*s
  let γ := fun t => particleFlow δ σ t Z
  let S := activeLabels entry
  let X := fun t i => (γ t i).1
  let V := fun t i => (γ t i).2
  let K := fun t i j => q • coreForce ε σ (X t i-X t j)
  let F := fun t i j => q*‖coreForce ε σ (X t i-X t j)‖
  let Acc := fun t i => ∑ j, K t i j
  let ext := fun t i => ∑ j ∈ Finset.univ.filter (fun j => j ∉ S t), K t i j
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hε : 0 < ε := by dsimp [ε,coreRadius]; positivity
  have hq : 0 < q := by dsimp [q,charge]; positivity
  have hs : 0 < s := by dsimp [s,scatterS]; exact Real.sqrt_pos.mpr (div_pos hq hε)
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hsq : s^2 = q/ε := Real.sq_sqrt (by positivity)
  have hqeq : q = s^2*ε := by rw [hsq]; field_simp
  have hU : 0 < U := by dsimp [U]; positivity
  have hsU : s ≤ U := by dsimp [U]; nlinarith
  have hγ := virial_actual_trajectory hZ
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ.2.2 t).continuousAt
  have hXc : ∀ i, Continuous (fun t => X t i) := fun i =>
    continuous_fst.comp ((continuous_apply i).comp hγc)
  have hVc : ∀ i, Continuous (fun t => V t i) := fun i =>
    continuous_snd.comp ((continuous_apply i).comp hγc)
  have hKc : ∀ i j, Continuous (fun t => K t i j) := fun i j =>
    ((coreForce_bound hε hσ hσ').1.comp ((hXc i).sub (hXc j))).const_smul q
  have hFc : ∀ i j, Continuous (fun t => F t i j) := fun i j =>
    continuous_const.mul (((coreForce_bound hε hσ hσ').1.comp ((hXc i).sub (hXc j))).norm)
  have hAc : ∀ i, Continuous (fun t => Acc t i) := fun i =>
    continuous_finsetSum _ (fun j _ => hKc i j)
  have hforce : ∀ t i, (field δ σ (γ t) i).2 = Acc t i := by
    intro t i
    change (N:ℝ)⁻¹ • (∑ j ∈ Finset.univ.erase i,coreForce ε σ (X t i-X t j)) =
      ∑ j, q • coreForce ε σ (X t i-X t j)
    rw [← Finset.smul_sum]
    congr 1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp [coreForce]
  have hXd : ∀ i t, HasDerivAt (fun t => X t i) (V t i) t := by
    intro i t
    have hh := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N => Phase) i).hasFDerivAt.comp_hasDerivAt t (hγ.2.2 t)
    exact (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t hh
  have hVd : ∀ i t, HasDerivAt (fun t => V t i) (Acc t i) t := by
    intro i t
    have hh := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N => Phase) i).hasFDerivAt.comp_hasDerivAt t (hγ.2.2 t)
    have h := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t hh
    change HasDerivAt (fun t => V t i) (field δ σ (γ t) i).2 t at h
    rwa [hforce] at h
  obtain ⟨η,hη,hsep⟩ := virial_uniform_separation X a b hab hXc
    (fun t _ i j hne => hγ.2.1 t i j hne)
  have hF0 : ∀ t i j, 0 ≤ F t i j := fun t i j => mul_nonneg hq.le (norm_nonneg _)
  have hFs : ∀ t i j, F t i j = F t j i := by
    intro t i j; dsimp [F]
    rw [show X t i-X t j = -(X t j-X t i) by abel, virial_core_odd,norm_neg]
  have hFd : ∀ t i, F t i i = 0 := by simp [F,coreForce]
  have hcap : ∀ t i j, F t i j ≤ 4*s^2*ε/(ε+‖X t i-X t j‖)^2 := by
    intro t i j
    have h := mul_le_mul_of_nonneg_left (virial_core_cap hε hσ' (X t i-X t j)) hq.le
    change q*‖coreForce ε σ (X t i-X t j)‖ ≤ _
    calc _ ≤ q*(4/(ε+‖X t i-X t j‖)^2) := h
      _ = _ := by rw [hqeq]; ring
  have hKrad : ∀ t i j, K t i j = (F t i j/‖X t i-X t j‖) • (X t i-X t j) := by
    intro t i j
    dsimp [K,F]
    calc q • coreForce ε σ (X t i-X t j) =
        q • ((‖coreForce ε σ (X t i-X t j)‖/‖X t i-X t j‖) • (X t i-X t j)) :=
          congrArg (fun z : Pos => q • z) (virial_core_radial hε _)
      _ = _ := by rw [smul_smul]; congr 1; ring
  have hacc : ∀ t i, Acc t i =
      (∑ l ∈ S t,(F t i l/‖X t i-X t l‖) • (X t i-X t l))+ext t i := by
    intro t i
    dsimp [Acc,ext,S,activeLabels]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun l => entry l ≤ t) (f := K t i)]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => hKrad t i j
    · congr 1; ext j; simp
  have hExt : ∀ t i, ‖ext t i‖ ≤
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ S t),F t i j := by
    intro t i
    dsimp [ext]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => by dsimp [K,F]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos hq])
  let W := fun t => ∑ i ∈ S t,∑ j ∈ S t,F t i j*(1+‖V t i-V t j‖/s)
  let E := fun t => ∑ i ∈ S t,∑ j ∈ Finset.univ.filter (fun j => j ∉ S t),F t i j
  let D := fun i j t => virialPairRate η ε U (X t i-X t j) (V t i-V t j) (Acc t i-Acc t j)
  let R := fun t => ∑ i ∈ S t,∑ j ∈ S t,D i j t
  have hpoint : ∀ t ∈ Icc a b, (1/32:ℝ)*W t ≤ R t+12*k*E t := by
    intro t ht
    have h := virial_array_rate (S t) (X t) (V t) (Acc t) (ext t) (F t) η ε U s
      hη hε hs hsU (hF0 t) (hFs t) (hFd t)
      (fun i j hne => hsep t ht i j hne) (hcap t) (hacc t)
    have hkc : ((S t).card : ℝ) ≤ k := by exact_mod_cast hcard t ht
    let speed := ∑ i ∈ S t,∑ j ∈ S t,F t i j*‖V t i-V t j‖
    have hspeed : speed ≤ s*W t := by
      dsimp [speed,W]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      have hnn := mul_nonneg hs.le (hF0 t i j)
      calc F t i j*‖V t i-V t j‖ =
          s*(F t i j*(‖V t i-V t j‖/s)) := by field_simp
        _ ≤ _ := by
          have h1 : F t i j*(‖V t i-V t j‖/s) ≤ F t i j*(1+‖V t i-V t j‖/s) :=
            mul_le_mul_of_nonneg_left (by linarith) (hF0 t i j)
          exact mul_le_mul_of_nonneg_left h1 hs.le
    have hcoef : 12*((S t).card : ℝ)/U ≤ 1/(32*s) := by
      rw [div_le_div_iff₀ hU (by positivity)]
      dsimp [U]; nlinarith [mul_le_mul_of_nonneg_right hkc hs.le]
    have hspeed0 : 0 ≤ speed := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hF0 t i j) (norm_nonneg _)
    have hS : 12*((S t).card : ℝ)/U * speed ≤ (1/32:ℝ)*W t := by
      calc _ ≤ (1/(32*s))*speed := mul_le_mul_of_nonneg_right hcoef hspeed0
        _ ≤ (1/(32*s))*(s*W t) := mul_le_mul_of_nonneg_left hspeed (by positivity)
        _ = _ := by field_simp
    have hE : ∑ i ∈ S t,‖ext t i‖ ≤ E t :=
      Finset.sum_le_sum (fun i _ => hExt t i)
    have hE0 : 0 ≤ E t := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hF0 t i j
    have hEk := mul_le_mul (show 12*((S t).card : ℝ) ≤ 12*k by linarith) hE
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    change (1/16:ℝ)*W t ≤ R t + (12*((S t).card : ℝ)/U)*speed +
      12*((S t).card : ℝ)*(∑ i ∈ S t,‖ext t i‖) at h
    linarith
  have hWc : ∀ i j, Continuous (fun t => F t i j*(1+‖V t i-V t j‖/s)) := fun i j =>
    (hFc i j).mul (continuous_const.add (((hVc i).sub (hVc j)).norm.div_const _))
  have hDc : ∀ i j, Continuous (D i j) := by
    intro i j
    unfold D virialPairRate
    dsimp [virialPhiD,virialPhi,virialPsi,virialPsiD,virialSatDeriv,virialSat]
    fun_prop (disch := first | positivity | (intro t; positivity))
  have hWi : IntegrableOn W (Icc a b) := virial_active_integrable entry a b _ hWc
  have hEi : IntegrableOn E (Icc a b) := virial_exterior_integrable entry a b _ hFc
  have hRi : IntegrableOn R (Icc a b) := virial_active_integrable entry a b D hDc
  have hInt : (1/32:ℝ)*(∫ t in Icc a b,W t) ≤
      (∫ t in Icc a b,R t)+12*k*(∫ t in Icc a b,E t) := by
    have h := setIntegral_mono_on (hWi.const_mul (1/32:ℝ))
      (hRi.add (hEi.const_mul (12*(k:ℝ)))) measurableSet_Icc hpoint
    change (∫ t in Icc a b, (1/32:ℝ)*W t) ≤ (∫ t in Icc a b, R t+12*k*E t) at h
    rw [integral_const_mul,integral_add hRi (hEi.const_mul _),integral_const_mul] at h
    exact h
  have hrate : (∫ t in Icc a b,R t) ≤ 12*U*(k:ℝ)^2 := by
    have h := virial_active_integral_bound entry a b hab U hU.le
      (fun i j t => virialPairTest η ε U (X t i-X t j) (V t i-V t j)) D
      (fun i j t => virialPairTest_deriv hη hε hU (fun t => X t i-X t j) (fun t => V t i-V t j)
        (fun t => Acc t i-Acc t j) t ((hXd i t).sub (hXd j t)) ((hVd i t).sub (hVd j t)))
      (fun i j => (hDc i j).continuousOn.integrableOn_compact isCompact_Icc)
      (fun i j t _ => virialPairTest_bound hη hε hU _ _)
    have hkc : ((S b).card : ℝ) ≤ k := by exact_mod_cast hcard b ⟨hab,le_rfl⟩
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkc _) (by positivity))
  have hordered : physicalWeightedWork δ σ γ S a b ≤ ∫ t in Icc a b,W t := by
    -- Restrict the ordered nonnegative sum to the i<j pairs.
    have hm : ∀ i j, IntegrableOn ((Ici (max (entry i) (entry j))).indicator
        (fun t => F t i j*(1+‖V t i-V t j‖/s))) (Icc a b) :=
      fun i j => ((hWc i j).continuousOn.integrableOn_compact isCompact_Icc).indicator measurableSet_Ici
    have hi : IntegrableOn (fun t => ∑ i ∈ S t,∑ j ∈ (S t).filter (fun j => i<j),
        F t i j*(1+‖V t i-V t j‖/s)) (Icc a b) := by
      have heq : (fun t => ∑ i ∈ S t,∑ j ∈ (S t).filter (fun j => i<j),
          F t i j*(1+‖V t i-V t j‖/s)) =
          fun t => ∑ i,∑ j,if i<j then (Ici (max (entry i) (entry j))).indicator
            (fun t => F t i j*(1+‖V t i-V t j‖/s)) t else 0 := by
        funext t
        simp only [S,activeLabels,Finset.filter_filter,Finset.sum_filter,Set.indicator_apply,mem_Ici,max_le_iff]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : entry i ≤ t
        · simp only [h,ite_true,true_and]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h1 : entry j ≤ t <;> by_cases h2 : i<j <;> simp [h1,h2]
        · simp [h]
      rw [heq]
      apply integrable_finsetSum
      intro i _
      apply integrable_finsetSum
      intro j _
      by_cases h : i<j
      · simp only [h,ite_true]
        exact hm i j
      · simp [h]
    change (∫ t in Icc a b, ∑ i ∈ S t,∑ j ∈ (S t).filter (fun j => i<j),
        F t i j*(1+‖V t i-V t j‖/s)) ≤ _
    apply setIntegral_mono_on hi hWi measurableSet_Icc
    intro t _
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun j _ _ => mul_nonneg (hF0 t i j) (by positivity)))
  have hE0 : 0 ≤ ∫ t in Icc a b,E t :=
    setIntegral_nonneg measurableSet_Icc (fun t _ =>
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hF0 t i j)))
  change physicalWeightedWork δ σ γ S a b ≤ _
  have hEeq : physicalExterior δ σ γ S a b = ∫ t in Icc a b,E t := rfl
  rw [hEeq]
  dsimp [U] at hrate
  change _ ≤ 200000*((k:ℝ)^3*s+k*(∫ t in Icc a b,E t))
  nlinarith [mul_nonneg (show 0 ≤ (k:ℝ) by positivity) hE0,
    mul_nonneg (show 0 ≤ (k:ℝ)^3 by positivity) hs.le]

end RepulsiveChaos
