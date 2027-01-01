module

public import VPFPChaos.Tracking.R1.Basic
public import VPFPChaos.Tracking.R1.ConvBound
public import VPFPChaos.Tracking.R1.PN
public import VPFPChaos.Tracking.A1.All

/-!
# Block R1: comparing the empirical force with the two-ball average

This file relates the point force `forceC N X i` to the average of the field
`K * η_X` against the adapted mollifier `η_i`.  The error is bounded by the
near-collision weight `trkR1Lambda` plus the geometric term `8 M r_i^3 / ℓ^2`,
which will later be absorbed by `trkR1U`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R1

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.A2

/-- The two-ball average of `K` using the R1 notation. -/
lemma trkR1_twoBall_theta {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c d : Pos) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      (∫ x : Pos, trkR1Mollify φ a (x - c) •
          trkR1ConvK φ b (x - d)) = θ • kC (c - d) := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  obtain ⟨θ, h0, h1, heq⟩ := trkA1_twoBall_theta hA1 ha hb c d
  refine ⟨θ, h0, h1, ?_⟩
  have hfun : (fun x : Pos => trkR1Mollify φ a (x - c) •
        trkR1ConvK φ b (x - d)) =
      fun x : Pos => trkA1_phiA φ a (x - c) •
        trkA1_convK (fun y => trkA1_phiA φ b (y - d)) x := by
    funext x
    rw [trkR1_mollify_eq_phiA, trkR1_convK_shift]
  rw [hfun]
  exact heq

/-- The two-ball average equals the point force for disjoint balls. -/
lemma trkR1_twoBall_disjoint {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c d : Pos)
    (hdis : a / 2 + b / 2 ≤ ‖c - d‖) :
    (∫ x : Pos, trkR1Mollify φ a (x - c) •
        trkR1ConvK φ b (x - d)) = kC (c - d) := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  have hfun : (fun x : Pos => trkR1Mollify φ a (x - c) •
        trkR1ConvK φ b (x - d)) =
      fun x : Pos => trkA1_phiA φ a (x - c) •
        trkA1_convK (fun y => trkA1_phiA φ b (y - d)) x := by
    funext x
    rw [trkR1_mollify_eq_phiA, trkR1_convK_shift]
  rw [hfun]
  exact trkA1_twoBall_disjoint hA1 ha hb c d hdis

/-- The averaged force obtained by integrating `K * η_X` against the mollifier `η_i`. -/
noncomputable def trkR1_G {N : ℕ} (φ : Pos → ℝ) (M : ℝ) (X : Fin N → Pos)
    (i : Fin N) : Pos :=
  (N : ℝ)⁻¹ • ∑ j : Fin N,
    ∫ x : Pos,
      trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
        trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j)

/-- `trkR1Lambda` is finite when there is no collision. -/
lemma trkR1_lambda_ne_top {N : ℕ} (hN : 1 ≤ N) (ℓ : ℝ) (X : Fin N → Pos)
    (hnoColl : ∀ i j : Fin N, i ≠ j → X i ≠ X j) (i : Fin N) :
    trkR1Lambda ℓ N X i ≠ ⊤ := by
  unfold trkR1Lambda
  have hNfin : (N : ℝ≥0∞)⁻¹ ≠ ⊤ := by
    rw [ENNReal.inv_ne_top]
    exact_mod_cast (by omega : N ≠ 0)
  refine ENNReal.mul_ne_top hNfin ?_
  rw [ENNReal.sum_ne_top]
  intro j hj
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hne : X i ≠ X j := hnoColl i j (Ne.symm hji)
  by_cases hd : ‖X i - X j‖ < ℓ
  · simp [hd, hne]
  · simp [hd]

/-- Under no collision, the extended nonnegative `trkR1Lambda` has the expected real
value of the inverse-square near sum. -/
lemma trkR1_lambda_toReal_eq {N : ℕ} (_hN : 1 ≤ N) (ℓ : ℝ) (X : Fin N → Pos)
    (hnoColl : ∀ i j : Fin N, i ≠ j → X i ≠ X j) (i : Fin N) :
    (trkR1Lambda ℓ N X i).toReal =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        if ‖X i - X j‖ < ℓ then (‖X i - X j‖ ^ 2)⁻¹ else 0 := by
  unfold trkR1Lambda
  rw [ENNReal.toReal_mul]
  have hNinv : ((N : ℝ≥0∞)⁻¹).toReal = (N : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [hNinv]
  congr 1
  have hterm_ne : ∀ j ∈ Finset.univ.erase i,
      (if ‖X i - X j‖ < ℓ then
        (if X i = X j then (⊤ : ℝ≥0∞) else ENNReal.ofReal ((‖X i - X j‖ ^ 2)⁻¹))
        else 0) ≠ ⊤ := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hne : X i ≠ X j := hnoColl i j (Ne.symm hji)
    by_cases hd : ‖X i - X j‖ < ℓ
    · simp [hd, hne]
    · simp [hd]
  rw [ENNReal.toReal_sum hterm_ne]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hne : X i ≠ X j := hnoColl i j (Ne.symm hji)
  by_cases hd : ‖X i - X j‖ < ℓ
  · simp [hd, hne, ENNReal.toReal_ofReal (by positivity :
      (0 : ℝ) ≤ (‖X i - X j‖ ^ 2)⁻¹)]
  · simp [hd]

/-- Pointwise comparison of the empirical force with the averaged force. -/
lemma trkR1_force_sub_G_norm_le {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos)
    (hnoColl : ∀ i j : Fin N, i ≠ j → X i ≠ X j) (i : Fin N) :
    ENNReal.ofReal ‖forceC N (fun j => (X j, (0 : Pos))) i - trkR1_G φ M X i‖ ≤
      trkR1Lambda (trkR1Ell N) N X i +
        ENNReal.ofReal (8 * M * (trkR1Radius M (trkR1Ell N) N X i) ^ 3 /
          (trkR1Ell N) ^ 2) := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  let ℓ : ℝ := trkR1Ell N
  let r : Fin N → ℝ := fun j => trkR1Radius M ℓ N X j
  let d : Fin N → ℝ := fun j => ‖X i - X j‖
  let Cij : Fin N → Pos := fun j =>
    ∫ x : Pos, trkR1Mollify φ (r i / 4) (x - X i) •
      trkR1ConvK φ (r j / 4) (x - X j)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hellpos : 0 < ℓ := by
    dsimp [ℓ, trkR1Ell]
    exact Real.rpow_pos_of_pos hNpos _
  have hripos : 0 < r i := by
    dsimp [r]
    exact trkR1_radius_pos (M := M) hN X i
  have hrjpos : ∀ j, 0 < r j := by
    intro j
    dsimp [r]
    exact trkR1_radius_pos (M := M) hN X j
  have hpair : ∀ j : Fin N, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ Cij j = θ • kC (X i - X j) := by
    intro j
    have ha : 0 < r i / 4 := by linarith
    have hb : 0 < r j / 4 := by linarith [hrjpos j]
    simpa [Cij, r] using trkR1_twoBall_theta hφ ha hb (X i) (X j)
  choose θ hθ0 hθ1 hθeq using hpair
  have hterm_le : ∀ j : Fin N, j ≠ i → ∀ hjmem : j ∈ Finset.univ.erase i,
      ‖kC (X i - X j) - Cij j‖ ≤
        (if d j < ℓ then (d j ^ 2)⁻¹ else 0) +
          (if ℓ ≤ d j ∧ ¬ ((r i + r j) / 8 ≤ d j) then (ℓ ^ 2)⁻¹ else 0) := by
    intro j hji hjmem
    have hdpos : 0 < d j := by
      dsimp [d]
      apply norm_pos_iff.mpr
      apply sub_ne_zero.mpr
      exact hnoColl i j (Ne.symm hji)
    have hθbound : ‖kC (X i - X j) - Cij j‖ ≤ (d j ^ 2)⁻¹ := by
      rw [hθeq j]
      have hsub : kC (X i - X j) - θ j • kC (X i - X j) =
          (1 - θ j) • kC (X i - X j) := by
        rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have hnonneg : 0 ≤ 1 - θ j := by linarith [hθ1 j]
      rw [abs_of_nonneg hnonneg, trkA2_kC_norm]
      have hle : 1 - θ j ≤ 1 := by linarith [hθ0 j]
      have hpow_nonneg : 0 ≤ ‖X i - X j‖ ^ (-(2 : ℝ)) :=
        Real.rpow_nonneg (norm_nonneg _) _
      calc (1 - θ j) * ‖X i - X j‖ ^ (-(2 : ℝ))
          ≤ 1 * ‖X i - X j‖ ^ (-(2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hle hpow_nonneg
        _ = ‖X i - X j‖ ^ (-(2 : ℝ)) := one_mul _
        _ = (d j ^ 2)⁻¹ := by
            dsimp [d]
            rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    by_cases hsmall : d j < ℓ
    · have hnotlarge : ¬ ℓ ≤ d j := not_le_of_gt hsmall
      have hnonneg_far : 0 ≤ (if ℓ ≤ d j ∧ ¬ ((r i + r j) / 8 ≤ d j) then
          (ℓ ^ 2)⁻¹ else 0) := by
        split_ifs <;> positivity
      simp [hsmall, hnotlarge]
      linarith
    · have hlarge : ℓ ≤ d j := le_of_not_gt hsmall
      by_cases hdis : (r i + r j) / 8 ≤ d j
      · have hCeq : Cij j = kC (X i - X j) := by
          have ha : 0 < r i / 4 := by linarith
          have hb : 0 < r j / 4 := by linarith [hrjpos j]
          have hdis' : (r i / 4) / 2 + (r j / 4) / 2 ≤ ‖X i - X j‖ := by
            dsimp [d] at hdis
            linarith
          simpa [Cij, r] using trkR1_twoBall_disjoint hφ ha hb (X i) (X j) hdis'
        have hzero : ‖kC (X i - X j) - Cij j‖ = 0 := by rw [hCeq, sub_self, norm_zero]
        have hnotsmall : ¬ d j < ℓ := hsmall
        simp [hnotsmall, hdis, hzero]
      · have hbound : (d j ^ 2)⁻¹ ≤ (ℓ ^ 2)⁻¹ := by
          have hpow : ℓ ^ 2 ≤ d j ^ 2 := pow_le_pow_left₀ hellpos.le hlarge 2
          exact inv_anti₀ (pow_pos hellpos 2) hpow
        have hnotsmall : ¬ d j < ℓ := hsmall
        have hcond : ℓ ≤ d j ∧ ¬ ((r i + r j) / 8 ≤ d j) := ⟨hlarge, hdis⟩
        simp [hnotsmall, hcond]
        exact le_trans hθbound hbound
  have hCii : Cij i = 0 := by
    have ha : 0 < r i / 4 := by linarith
    obtain ⟨θ0, hθ00, hθ01, heq⟩ := trkR1_twoBall_theta hφ ha ha (X i) (X i)
    have h0 : Cij i = θ0 • kC (X i - X i) := by
      simpa [Cij, r] using heq
    rw [h0]
    simp [kC]
  have hsum_univ : (∑ j : Fin N, Cij j) =
      ∑ j ∈ Finset.univ.erase i, Cij j := by
    rw [← Finset.sum_erase_add Finset.univ Cij (Finset.mem_univ i)]
    simp [hCii]
  have hF_eq : forceC N (fun j => (X j, (0 : Pos))) i =
      (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, kC (X i - X j) := by
    rfl
  have hG_eq : trkR1_G φ M X i = (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, Cij j := by
    unfold trkR1_G
    rw [hsum_univ]
  have hdiff : forceC N (fun j => (X j, (0 : Pos))) i - trkR1_G φ M X i =
      (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, (kC (X i - X j) - Cij j) := by
    rw [hF_eq, hG_eq, ← smul_sub, ← Finset.sum_sub_distrib]
  have hnorm_diff : ‖forceC N (fun j => (X j, (0 : Pos))) i - trkR1_G φ M X i‖ ≤
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, ‖kC (X i - X j) - Cij j‖ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
    exact norm_sum_le _ _
  have hsum_bound : (∑ j ∈ Finset.univ.erase i, ‖kC (X i - X j) - Cij j‖) ≤
      (∑ j ∈ Finset.univ.erase i,
        (if d j < ℓ then (d j ^ 2)⁻¹ else 0)) +
      (∑ j ∈ Finset.univ.erase i,
        (if ℓ ≤ d j ∧ ¬ ((r i + r j) / 8 ≤ d j) then (ℓ ^ 2)⁻¹ else 0)) := by
    have h := Finset.sum_le_sum fun j hj => hterm_le j (Finset.mem_erase.mp hj).1 hj
    calc (∑ j ∈ Finset.univ.erase i, ‖kC (X i - X j) - Cij j‖)
        ≤ ∑ j ∈ Finset.univ.erase i,
            ((if d j < ℓ then (d j ^ 2)⁻¹ else 0) +
              (if ℓ ≤ d j ∧ ¬ ((r i + r j) / 8 ≤ d j) then (ℓ ^ 2)⁻¹ else 0)) := h
      _ = _ := Finset.sum_add_distrib
  let Far : Finset (Fin N) :=
    (Finset.univ.erase i).filter fun j => ℓ ≤ d j ∧ ¬ ((r i + r j) / 8 ≤ d j)
  have hfar_sum : (∑ j ∈ Finset.univ.erase i,
      (if ℓ ≤ d j ∧ ¬ ((r i + r j) / 8 ≤ d j) then (ℓ ^ 2)⁻¹ else 0)) =
      (Far.card : ℝ) * (ℓ ^ 2)⁻¹ := by
    dsimp [Far]
    rw [← Finset.sum_filter (s := Finset.univ.erase i)
      (p := fun j => ℓ ≤ d j ∧ ¬ ((r i + r j) / 8 ≤ d j)) (f := fun _ => (ℓ ^ 2)⁻¹)]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hfar_card : (Far.card : ℝ) ≤ 8 * M * (N : ℝ) * (r i) ^ 3 := by
    let Big : Finset (Fin N) :=
      Finset.univ.filter fun j : Fin N => ‖X j - X i‖ < 2 * r i
    have hFar_sub : Far ⊆ Big := by
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj'.1).1
      have hlj : ℓ ≤ d j := hj'.2.1
      have hnotdis : ¬ ((r i + r j) / 8 ≤ d j) := hj'.2.2
      have hd_lt : d j < (r i + r j) / 8 := lt_of_not_ge hnotdis
      have hlip : |r i - r j| ≤ d j / 4 := by
        have h := trkR1_radius_lipschitz hM hN X i j
        simpa [r, d] using h
      have hrj_le : r j ≤ r i + d j / 4 := by
        have hlow : -(d j / 4) ≤ r i - r j := (abs_le.mp hlip).1
        linarith
      have hd_lt_ri : d j < r i := by
        have hdjpos : 0 < d j := by
          apply norm_pos_iff.mpr
          apply sub_ne_zero.mpr
          exact hnoColl i j (Ne.symm hji)
        linarith
      have hd_lt_2ri : d j < 2 * r i := by linarith
      have : ‖X j - X i‖ < 2 * r i := by
        simpa [d, norm_sub_rev] using hd_lt_2ri
      simpa [Big] using this
    have hcard_le : Far.card ≤ Big.card := Finset.card_le_card hFar_sub
    have hcard_real : (Far.card : ℝ) ≤ (Big.card : ℝ) := by exact_mod_cast hcard_le
    have hcount := trkR1_count_le_of_radius_lt hM hN X i (h := 2 * r i) (by
      dsimp [r]
      linarith [hripos])
    have hcount' : (Big.card : ℝ) ≤ M * (N : ℝ) * (2 * r i) ^ 3 := by
      simpa [Big, r] using hcount
    calc (Far.card : ℝ) ≤ (Big.card : ℝ) := hcard_real
      _ ≤ M * (N : ℝ) * (2 * r i) ^ 3 := hcount'
      _ = 8 * M * (N : ℝ) * (r i) ^ 3 := by ring
  have hfar_bound : (N : ℝ)⁻¹ *
      (∑ j ∈ Finset.univ.erase i,
        (if ℓ ≤ d j ∧ ¬ ((r i + r j) / 8 ≤ d j) then (ℓ ^ 2)⁻¹ else 0)) ≤
      8 * M * (r i) ^ 3 / ℓ ^ 2 := by
    rw [hfar_sum]
    have hnonneg_inv : 0 ≤ (ℓ ^ 2)⁻¹ := by positivity
    calc (N : ℝ)⁻¹ * ((Far.card : ℝ) * (ℓ ^ 2)⁻¹)
        ≤ (N : ℝ)⁻¹ * ((8 * M * (N : ℝ) * (r i) ^ 3) * (ℓ ^ 2)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
          exact mul_le_mul_of_nonneg_right hfar_card hnonneg_inv
      _ = 8 * M * (r i) ^ 3 / ℓ ^ 2 := by
          field_simp [hNne, hellpos.ne']
  have hnear_bound : (N : ℝ)⁻¹ *
      (∑ j ∈ Finset.univ.erase i,
        (if d j < ℓ then (d j ^ 2)⁻¹ else 0)) =
      (trkR1Lambda ℓ N X i).toReal := by
    rw [trkR1_lambda_toReal_eq hN ℓ X hnoColl i]
  have hreal_le : ‖forceC N (fun j => (X j, (0 : Pos))) i - trkR1_G φ M X i‖ ≤
      (trkR1Lambda ℓ N X i).toReal + 8 * M * (r i) ^ 3 / ℓ ^ 2 := by
    calc ‖forceC N (fun j => (X j, (0 : Pos))) i - trkR1_G φ M X i‖
        ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, ‖kC (X i - X j) - Cij j‖ := hnorm_diff
      _ ≤ (N : ℝ)⁻¹ *
          ((∑ j ∈ Finset.univ.erase i,
              (if d j < ℓ then (d j ^ 2)⁻¹ else 0)) +
            (∑ j ∈ Finset.univ.erase i,
              (if ℓ ≤ d j ∧ ¬ ((r i + r j) / 8 ≤ d j) then (ℓ ^ 2)⁻¹ else 0))) := by
          exact mul_le_mul_of_nonneg_left hsum_bound (inv_nonneg.mpr hNpos.le)
      _ = (N : ℝ)⁻¹ *
            (∑ j ∈ Finset.univ.erase i,
              (if d j < ℓ then (d j ^ 2)⁻¹ else 0)) +
          (N : ℝ)⁻¹ *
            (∑ j ∈ Finset.univ.erase i,
              (if ℓ ≤ d j ∧ ¬ ((r i + r j) / 8 ≤ d j) then (ℓ ^ 2)⁻¹ else 0)) := by
          rw [mul_add]
      _ ≤ (trkR1Lambda ℓ N X i).toReal + 8 * M * (r i) ^ 3 / ℓ ^ 2 := by
          rw [hnear_bound]
          exact add_le_add le_rfl hfar_bound
  have hlam_fin : trkR1Lambda ℓ N X i ≠ ⊤ := trkR1_lambda_ne_top hN ℓ X hnoColl i
  have hlam_ofReal : ENNReal.ofReal (trkR1Lambda ℓ N X i).toReal =
      trkR1Lambda ℓ N X i := ENNReal.ofReal_toReal hlam_fin
  calc ENNReal.ofReal ‖forceC N (fun j => (X j, (0 : Pos))) i - trkR1_G φ M X i‖
      ≤ ENNReal.ofReal ((trkR1Lambda ℓ N X i).toReal + 8 * M * (r i) ^ 3 / ℓ ^ 2) :=
        ENNReal.ofReal_le_ofReal hreal_le
    _ = ENNReal.ofReal (trkR1Lambda ℓ N X i).toReal +
          ENNReal.ofReal (8 * M * (r i) ^ 3 / ℓ ^ 2) := by
        rw [ENNReal.ofReal_add (ENNReal.toReal_nonneg) (by positivity)]
    _ = trkR1Lambda (trkR1Ell N) N X i +
          ENNReal.ofReal (8 * M * (r i) ^ 3 / ℓ ^ 2) := by
        rw [hlam_ofReal]

end VPFPChaos.Tracking.R1

end
