module

public import VPFPChaos.Tracking.Interface.R1
public import VPFPChaos.Tracking.A1.All
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Block R1: basic mollifier and radius estimates

This file starts the deterministic proof of the frozen interface `trkR1Sample`.
It contains the elementary facts about the R1 mollifier, the stopping radii
`trkR1Radius`, the inverse-distance weights `trkR1Lambda`, and the quantity
`trkR1U` which are shared by the later R1 files.  No statement from the frozen
interface is changed.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R1

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1

/-- The R1 mollifier predicate implies the A1 mollifier predicate. -/
lemma trkR1_to_A1_mollifier {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    trkA1_Mollifier φ := by
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := hφ.1.of_le le_top
  refine ⟨hsm, hφ.2.1, hφ.2.2.2.2, ?_, hφ.2.2.1⟩
  intro x hx
  by_contra hle
  exact hx (hφ.2.2.2.1 x (lt_of_not_ge hle))

/-- The R1 rescaling agrees with the A1 rescaling. -/
lemma trkR1_mollify_eq_phiA (φ : Pos → ℝ) (a : ℝ) :
    trkR1Mollify φ a = trkA1_phiA φ a := rfl

/-- The R1 convolution agrees with the A1 convolution of the rescaled mollifier. -/
lemma trkR1_convK_eq_A1_convK (φ : Pos → ℝ) (a : ℝ) :
    trkR1ConvK φ a = trkA1_convK (trkA1_phiA φ a) := rfl

/-- A uniform bound for the fixed mollifier `φ`. -/
lemma trkR1_mollifier_bound {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : Pos, φ x ≤ B := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  obtain ⟨C, hC⟩ :=
    (trkA1_mollifier_continuous hA1).bounded_above_of_compact_support
      (trkA1_mollifier_hasCompactSupport hA1)
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun x => ?_⟩
  have hx_nonneg : 0 ≤ φ x := hφ.2.1 x
  have hnorm : ‖φ x‖ ≤ C := hC x
  have habs : ‖φ x‖ = |φ x| := Real.norm_eq_abs (φ x)
  have hnonneg_abs : |φ x| = φ x := abs_of_nonneg hx_nonneg
  calc φ x = ‖φ x‖ := by rw [habs, hnonneg_abs]
    _ ≤ C := hnorm
    _ ≤ max C 1 := le_max_left C 1

/-- The set defining the stopping radius of particle `i`. -/
def trkR1_radiusSet (M : ℝ) (N : ℕ) (X : Fin N → Pos) (i : Fin N) : Set ℝ :=
  {r : ℝ | ∃ (z : Pos) (h : ℝ), 0 < h ∧
    (N : ℝ)⁻¹ * ((Finset.univ.filter fun j : Fin N => ‖X j - z‖ < h).card : ℝ) >
      M * h ^ 3 ∧ r = h - ‖X i - z‖ / 4}

/-- The radius set is bounded above when `M > 0` and `N ≥ 1`. -/
lemma trkR1_radiusSet_bddAbove {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N)
    (X : Fin N → Pos) (i : Fin N) :
    BddAbove (trkR1_radiusSet M N X i) := by
  refine ⟨max 1 M⁻¹, ?_⟩
  rintro r ⟨z, h, hhpos, hcount, rfl⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_le : ((Finset.univ.filter fun j : Fin N => ‖X j - z‖ < h).card : ℝ) ≤ (N : ℝ) := by
    simpa using Finset.card_le_univ (Finset.univ.filter fun j : Fin N => ‖X j - z‖ < h)
  have hfrac : (N : ℝ)⁻¹ * ((Finset.univ.filter fun j : Fin N => ‖X j - z‖ < h).card : ℝ) ≤ 1 := by
    have h1 : (N : ℝ)⁻¹ * ((Finset.univ.filter fun j : Fin N => ‖X j - z‖ < h).card : ℝ) ≤
        (N : ℝ)⁻¹ * (N : ℝ) := by
      exact mul_le_mul_of_nonneg_left hcard_le (inv_nonneg.mpr hNpos.le)
    rwa [inv_mul_cancel₀ hNpos.ne'] at h1
  have hMh3 : M * h ^ 3 < 1 := lt_of_lt_of_le (lt_of_le_of_lt le_rfl hcount) hfrac
  have hh_le : h ≤ max 1 M⁻¹ := by
    by_cases hle1 : h ≤ 1
    · exact le_trans hle1 (le_max_left 1 M⁻¹)
    · have hgt1 : 1 < h := lt_of_not_ge hle1
      have hpow : h ≤ h ^ 3 := by
        calc h = h * 1 := (mul_one h).symm
          _ ≤ h * h ^ 2 := by
            exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg h]) hhpos.le
          _ = h ^ 3 := by ring
      have hMh : M * h < 1 := by
        calc M * h ≤ M * h ^ 3 := mul_le_mul_of_nonneg_left hpow hM.le
          _ < 1 := hMh3
      have hh_lt : h < M⁻¹ := by
        have h2 : M⁻¹ * (M * h) < M⁻¹ * 1 := by
          exact mul_lt_mul_of_pos_left hMh (inv_pos.mpr hM)
        have h3 : M⁻¹ * (M * h) = h := by field_simp [hM.ne']
        rw [mul_one] at h2
        linarith
      exact le_trans hh_lt.le (le_max_right 1 M⁻¹)
  have hr_le_h : h - ‖X i - z‖ / 4 ≤ h := by
    have : 0 ≤ ‖X i - z‖ / 4 := by positivity
    linarith
  exact le_trans hr_le_h hh_le

/-- The radius set is nonempty for `N ≥ 1` and `M > 0`. -/
lemma trkR1_radiusSet_nonempty {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N)
    (X : Fin N → Pos) (i : Fin N) :
    (trkR1_radiusSet M N X i).Nonempty := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let h : ℝ := min 1 (2 * M * (N : ℝ))⁻¹
  have hhpos : 0 < h := by
    dsimp [h]
    positivity
  have hh_le1 : h ≤ 1 := min_le_left _ _
  have hh_le_inv : h ≤ (2 * M * (N : ℝ))⁻¹ := min_le_right _ _
  have hh3_le : h ^ 3 ≤ h := by
    have hsq : h ^ 2 ≤ 1 := by nlinarith [hhpos, hh_le1]
    calc h ^ 3 = h * h ^ 2 := by ring
      _ ≤ h * 1 := mul_le_mul_of_nonneg_left hsq hhpos.le
      _ = h := mul_one h
  have hMh3 : M * h ^ 3 < (N : ℝ)⁻¹ := by
    have hMh : M * h ≤ (2 * (N : ℝ))⁻¹ := by
      have h1 : M * h ≤ M * (2 * M * (N : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left hh_le_inv hM.le
      have hMne : M ≠ 0 := hM.ne'
      have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
      calc M * h ≤ M * (2 * M * (N : ℝ))⁻¹ := h1
        _ = (2 * (N : ℝ))⁻¹ := by field_simp [hMne, hNne]
    calc M * h ^ 3 ≤ M * h := mul_le_mul_of_nonneg_left hh3_le hM.le
      _ ≤ (2 * (N : ℝ))⁻¹ := hMh
      _ < (N : ℝ)⁻¹ := by
        rw [inv_lt_inv₀ (by positivity) hNpos]
        linarith
  have hmem : i ∈ Finset.univ.filter (fun j : Fin N => ‖X j - X i‖ < h) := by
    simp [hhpos]
  have hcard_ge_one : 1 ≤ (Finset.univ.filter fun j : Fin N => ‖X j - X i‖ < h).card := by
    exact Finset.card_pos.mpr ⟨i, hmem⟩
  refine ⟨h - ‖X i - X i‖ / 4, X i, h, hhpos, ?_, rfl⟩
  have hcast : (1 : ℝ) ≤ ((Finset.univ.filter fun j : Fin N => ‖X j - X i‖ < h).card : ℝ) := by
    exact_mod_cast hcard_ge_one
  have hfrac : (N : ℝ)⁻¹ ≤
      (N : ℝ)⁻¹ * ((Finset.univ.filter fun j : Fin N => ‖X j - X i‖ < h).card : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hcast (inv_nonneg.mpr hNpos.le)
  exact lt_of_lt_of_le (by simpa using hMh3) hfrac

/-- Every stopping radius is at least `ℓ`. -/
lemma trkR1_radius_ge_ell (M : ℝ) (N : ℕ) (X : Fin N → Pos) (i : Fin N) :
    trkR1Ell N ≤ trkR1Radius M (trkR1Ell N) N X i := by
  unfold trkR1Radius
  exact le_max_left _ _

/-- The stopping radius is positive when `N ≥ 1`. -/
lemma trkR1_radius_pos {M : ℝ} {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos) (i : Fin N) :
    0 < trkR1Radius M (trkR1Ell N) N X i := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hell : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  exact lt_of_lt_of_le hell (trkR1_radius_ge_ell M N X i)

/-- The stopping radii are `1/4`-Lipschitz in the particle positions. -/
lemma trkR1_radius_lipschitz {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N)
    (X : Fin N → Pos) (i j : Fin N) :
    |trkR1Radius M (trkR1Ell N) N X i - trkR1Radius M (trkR1Ell N) N X j| ≤
      ‖X i - X j‖ / 4 := by
  let S : Fin N → Set ℝ := fun l => trkR1_radiusSet M N X l
  have hBdd : ∀ l, BddAbove (S l) := fun l => trkR1_radiusSet_bddAbove hM hN X l
  have hnon: ∀ l, (S l).Nonempty := fun l => trkR1_radiusSet_nonempty hM hN X l
  have hsup_le : ∀ l k, sSup (S l) ≤ sSup (S k) + ‖X l - X k‖ / 4 := by
    intro l k
    refine csSup_le (hnon l) ?_
    rintro r ⟨z, h, hhpos, hcount, rfl⟩
    let r' : ℝ := h - ‖X k - z‖ / 4
    have hr'mem : r' ∈ S k := ⟨z, h, hhpos, hcount, rfl⟩
    have hr'_le : r' ≤ sSup (S k) := le_csSup (hBdd k) hr'mem
    have hnorm_diff : ‖X k - z‖ - ‖X l - z‖ ≤ ‖X l - X k‖ := by
      have h1 : ‖X k - z‖ ≤ ‖X k - X l‖ + ‖X l - z‖ := by
        have heq : X k - z = (X k - X l) + (X l - z) := by abel
        rw [heq]
        exact norm_add_le _ _
      rw [norm_sub_rev (X k) (X l)] at h1
      linarith
    have hstep : h - ‖X l - z‖ / 4 ≤ r' + ‖X l - X k‖ / 4 := by
      dsimp [r']
      linarith
    have hstep2 : r' + ‖X l - X k‖ / 4 ≤ sSup (S k) + ‖X l - X k‖ / 4 := by
      linarith
    exact le_trans hstep hstep2
  have hdiff : sSup (S i) - sSup (S j) ≤ ‖X i - X j‖ / 4 := by
    have := hsup_le i j
    linarith
  have hdiff' : sSup (S j) - sSup (S i) ≤ ‖X i - X j‖ / 4 := by
    have h := hsup_le j i
    rw [norm_sub_rev] at h
    linarith
  have habs_sup : |sSup (S i) - sSup (S j)| ≤ ‖X i - X j‖ / 4 := by
    rw [abs_le]
    constructor <;> linarith
  have hmax_abs := abs_max_sub_max_le_abs (sSup (S i)) (sSup (S j)) (trkR1Ell N)
  have hmax_abs' : |max (trkR1Ell N) (sSup (S i)) - max (trkR1Ell N) (sSup (S j))| ≤
      |sSup (S i) - sSup (S j)| := by
    simpa [max_comm] using hmax_abs
  change |trkR1Radius M (trkR1Ell N) N X i - trkR1Radius M (trkR1Ell N) N X j| ≤
      ‖X i - X j‖ / 4
  exact le_trans hmax_abs' habs_sup

/-- If `h` is strictly bigger than the stopping radius of particle `i`, then the number of
particles in the ball of radius `h` around `X i` is at most `M N h^3`. -/
lemma trkR1_count_le_of_radius_lt {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N)
    (X : Fin N → Pos) (i : Fin N) {h : ℝ}
    (hh : trkR1Radius M (trkR1Ell N) N X i < h) :
    ((Finset.univ.filter fun j : Fin N => ‖X j - X i‖ < h).card : ℝ) ≤
      M * (N : ℝ) * h ^ 3 := by
  by_contra hnot
  push Not at hnot
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhpos : 0 < h := lt_of_le_of_lt (by
    have hell : 0 < trkR1Ell N := by
      unfold trkR1Ell
      exact Real.rpow_pos_of_pos hNpos _
    exact le_trans hell.le (trkR1_radius_ge_ell M N X i)) hh
  have hcount : (N : ℝ)⁻¹ * ((Finset.univ.filter fun j : Fin N => ‖X j - X i‖ < h).card : ℝ) >
      M * h ^ 3 := by
    have h1 : (N : ℝ)⁻¹ * (M * (N : ℝ) * h ^ 3) = M * h ^ 3 := by
      field_simp [hNpos.ne']
    have := mul_lt_mul_of_pos_left hnot (inv_pos.mpr hNpos)
    rwa [h1] at this
  have hmem : h - ‖X i - X i‖ / 4 ∈ trkR1_radiusSet M N X i :=
    ⟨X i, h, hhpos, hcount, rfl⟩
  have hle : h - ‖X i - X i‖ / 4 ≤ trkR1Radius M (trkR1Ell N) N X i := by
    unfold trkR1Radius
    have hBdd := trkR1_radiusSet_bddAbove hM hN X i
    have hsup : h - ‖X i - X i‖ / 4 ≤ sSup (trkR1_radiusSet M N X i) :=
      le_csSup hBdd hmem
    exact le_trans hsup (le_max_right _ _)
  simp only [sub_self, norm_zero, zero_div, sub_zero] at hle
  exact not_lt_of_ge hle hh

end VPFPChaos.Tracking.R1

end
