module

public import ChaosF.Section7.Proofs.MkrMeanTool
public import ChaosF.Section7.Proofs.SignedIncrGateMap
public import ChaosF.Section6.Proofs.FrozenMeanConditionalForce
public import ChaosF.Section6.Proofs.FrozenMeanConcreteScore
public import ChaosF.Section6.Proofs.FrozenMeanIntegrand
public import ChaosF.Section6.Proofs.FrozenProbe

/-! Tools for the conditional mean of the marker. -/

@[expose] public section

namespace ChaosF.S7

open Set Metric MeasureTheory ChaosF.Proofs S6
open CoulombCutoff (Pos)
open scoped ContDiff NNReal

theorem mkr_radial_lip {φ : ℝ → ℝ} (h : RepulsiveChaos.RadialCutoff φ) : ∃ K : ℝ≥0, LipschitzWith K φ := by
  obtain ⟨C, hC⟩ := mkr_radial_jets h 1
  have hs : ContDiff ℝ ∞ φ := h.smooth
  refine ⟨Real.toNNReal C, lipschitzWith_of_nnnorm_fderiv_le (hs.differentiable (by simp)) fun x => ?_⟩
  refine NNReal.coe_le_coe.mp ?_
  rw [coe_nnnorm, ← norm_iteratedFDeriv_one]
  exact (hC x).trans (Real.le_coe_toNNReal C)

/-- The correction of `i` does not depend on the partner. -/
theorem mkr_corr_congr {N : ℕ} (F : Pred) (s : ℝ) (Z Z' : Config N) (i j : Fin N) (hij : i ≠ j)
    (hZ : ∀ k ≠ j, Z k = Z' k) (t : ℝ) : F.corr s Z i j t = F.corr s Z' i j t := by
  have hi := hZ i hij
  have hp (u : ℝ) : F.path s Z i u = F.path s Z' i u := by simp only [Pred.path, hi]
  have hr (k : Fin N) (hk : k ≠ j) (u : ℝ) : F.rel s Z i k u = F.rel s Z' i k u := by
    simp only [Pred.rel, Pred.path, hi, hZ k hk]
  have ha (u : ℝ) : F.acc s Z i j u = F.acc s Z' i j u := by
    unfold Pred.acc
    have he : (∑ k ∈ (Finset.univ.erase i).erase j, F.KR (F.rel s Z i k u).1) =
        ∑ k ∈ (Finset.univ.erase i).erase j, F.KR (F.rel s Z' i k u).1 :=
      Finset.sum_congr rfl fun k hk => by rw [hr k (Finset.mem_erase.mp hk).1]
    rw [he, hp]
  unfold Pred.corr
  simp_rw [ha]

/-- Jets of the bump times the amplitude. -/
theorem mkr_bump_jets (ψ W : Pos → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hW : ContDiff ℝ ∞ W) (x : Pos) (J K : ℝ)
    (hJ : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m ψ x‖ ≤ J) (hK : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m W x‖ ≤ K) :
    ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun y => ψ y * W y) x‖ ≤ 256 * J * K := by
  intro m hm
  have le_inf : ((m:ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (m:ℕ∞) ≤ ⊤)
  have hJ0 : 0 ≤ J := (norm_nonneg _).trans (hJ 0 (by norm_num))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by norm_num))
  refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) hψ hW x (n := m) le_inf).trans ?_
  have hterm : ∀ a ∈ Finset.range (m + 1), (m.choose a : ℝ) * ‖iteratedFDeriv ℝ a ψ x‖ *
      ‖iteratedFDeriv ℝ (m - a) W x‖ ≤ (m.choose a : ℝ) * (J * K) := by
    intro a ha
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hJ a (by omega)) (hK _ (by omega))
      (norm_nonneg _) hJ0) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) = 2 ^ m := by exact_mod_cast Nat.sum_range_choose m
  rw [hsum]
  have h7 : (2:ℝ) ^ m ≤ 256 := (pow_le_pow_right₀ (by norm_num) hm).trans_eq (by norm_num)
  exact (mul_le_mul_of_nonneg_right h7 (mul_nonneg hJ0 hK0)).trans_eq (by ring)

/-- The signed and the absolute force integrals of the unguarded left predictor, for a general amplitude. -/
theorem mkr_force (J : ℝ) (hJ : 2 ≤ J) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Pred} {N : ℕ} {Bs : ℕ → ℝ} (Z W : Pos → Pos) (b ψ : Pos → ℝ) (η Λ : ℝ) (z : Pos),
      0 ≤ η → Cutoff F.E.ζ → 0 < F.E.ε N → F.E.ε N ≤ scRho N → IsSmoothed Bs (F.E.K N) (scRho N) F.Kt →
      0 < scRf N → 0 < Λ →
      let φ := frozenNormalize (scRf N) Z
      let χ := frozenNormalize (scRf N) W
      (∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ φ x) → ContDiffOn ℝ ∞ χ (ball (0:Pos) 3) →
      (∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ φ x - ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) →
      (∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ χ x - ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) →
      (∀ x ∈ ball (0:Pos) 3, dist (φ x) (χ x) ≤ η) →
      (∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ φ x - fderiv ℝ χ x‖ ≤ η) →
      (∀ x ∈ ball (0:Pos) 3, ∀ j, 1 ≤ j → j ≤ 9 → ‖iteratedFDeriv ℝ j χ x‖ ≤ J) →
      ContDiff ℝ ∞ b → (∀ x, 1 < ‖x‖ → b x = 0) → (∀ x ∈ ball (0:Pos) 3, ∀ j ≤ 8, ‖iteratedFDeriv ℝ j b x‖ ≤ Λ) →
      (∀ x, 0 ≤ ψ x) → (∀ x, ψ x ≤ J) → (∀ x, 1 < ‖x‖ → ψ x = 0) →
      let L := (4 * Real.pi * (2 + max 0 (Bs 0))) * scRho N * K * scRf N ^ (-(3:ℝ))
      ‖∫ x, b x • fineK F.E F.Kt N (Z x - z)‖ ≤ Λ * L * ((scRho N / scRf N) ^ 8 + η) ∧
      (∫ x, ψ x * ‖fineK F.E F.Kt N (Z x - z)‖) ≤ L := by
  obtain ⟨K₁, hK₁, hcancel⟩ := frozen_actual_spatial_cancel J (by linarith only [hJ])
  obtain ⟨K₂, hK₂, habs⟩ := frozen_mean_absolute_density
  have hJ0 : 0 ≤ J := by linarith only [hJ]
  have hKJ : 0 ≤ K₂ * J := mul_nonneg hK₂.le hJ0
  set K := 1 + K₁ + K₂ * J with hKd
  have hK : 0 < K := by linarith only [hKd, hK₁, hKJ]
  have hKn : K₁ ≤ K := by linarith only [hKd, hKJ]
  have hKa : K₂ * J ≤ K := by linarith only [hKd, hK₁]
  clear_value K
  refine ⟨K, hK, ?_⟩
  intro F N Bs Z W b ψ η Λ z hη hcut he heρ hsm hr hΛ φ χ hφd hχ hφn hχn hclose hclose' hχj hb hb0 hbj
    hψ0 hψJ hψs L
  set G := fineK F.E F.Kt N with hG
  set m := 4 * Real.pi * (2 + max 0 (Bs 0)) with hm
  have hm0 : 0 ≤ m := by positivity
  have hρ := he.trans_le heρ
  have le_inf : ∀ k : ℕ, ((k:ℕ) : WithTop ℕ∞) ≤ ∞ := fun k => WithTop.coe_le_coe.mpr (le_top : (k:ℕ∞) ≤ ⊤)
  constructor
  · set b' : Pos → ℝ := fun x => Λ⁻¹ * b x with hb'
    have hb's : ContDiff ℝ ∞ b' := contDiff_const.mul hb
    have hb'0 : ∀ x, 1 < ‖x‖ → b' x = 0 := fun x hx => by simp only [hb', hb0 x hx, mul_zero]
    have hb'j : ∀ x ∈ ball (0:Pos) 3, ∀ j ≤ 8, ‖iteratedFDeriv ℝ j b' x‖ ≤ J := by
      intro x hx j hj
      have he' : iteratedFDeriv ℝ j b' x = Λ⁻¹ • iteratedFDeriv ℝ j b x :=
        iteratedFDeriv_const_smul_apply' (a := Λ⁻¹) (hb.of_le (le_inf j)).contDiffAt
      rw [he', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΛ.le)]
      refine (mul_le_mul_of_nonneg_left (hbj x hx j hj) (inv_nonneg.mpr hΛ.le)).trans ?_
      rw [inv_mul_cancel₀ hΛ.ne']
      linarith only [hJ]
    have h1 := hcancel hcut he heρ hsm hr Z W b' η z hη hφd hχ hb's.contDiffOn hb'0 hφn hχn hclose hclose' hχj hb'j
    have h2 : (∫ x, b x • G (Z x - z)) = Λ • ∫ x, b' x • G (Z x - z) := by
      rw [← integral_smul]
      congr 1
      funext x
      rw [hb', smul_smul, mul_inv_cancel_left₀ hΛ.ne']
    rw [h2, norm_smul, Real.norm_of_nonneg hΛ.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) hΛ.le
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (pow_nonneg (div_nonneg hρ.le hr.le) _) hη)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKn (mul_nonneg hm0 hρ.le))
      (Real.rpow_nonneg hr.le _)
  · obtain ⟨hi, _, hmass, _⟩ := frozen_fine_mean_kernel hcut he heρ hsm
    have hg (x : Pos) : Z x - z = (Z 0 - z) - scRf N • φ x := by
      rw [show Z x = Z 0 + (-scRf N) • φ x from frozen_normalize_unnormalize (scRf N) hr.ne' Z x, neg_smul]
      abel
    rw [show (fun x => ψ x * ‖G (Z x - z)‖) = fun x => ψ x * ‖G ((Z 0 - z) - scRf N • φ x)‖ from
      funext fun x => by rw [← hg x]]
    have hAbsB := habs φ ψ J hJ0 (frozen_normalize_zero _ Z) hφd hφn hψ0 (fun x _ => hψJ x) hψs
      (Z 0 - z) (scRf N) hr (fun x => ‖G x‖) (fun _ => norm_nonneg _) hi.norm
    refine hAbsB.trans ?_
    have h3 := mul_le_mul_of_nonneg_left hmass (mul_nonneg hKJ (Real.rpow_nonneg hr.le (-(3:ℝ))))
    refine h3.trans ?_
    have h4 : K₂ * J * scRf N ^ (-(3:ℝ)) * (m * scRho N) = m * scRho N * (K₂ * J) * scRf N ^ (-(3:ℝ)) := by ring
    rw [h4]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKa (mul_nonneg hm0 hρ.le))
      (Real.rpow_nonneg hr.le _)

open Classical in
theorem mkr_indicator_meas (G Zc : Pos → Pos) (z : Pos) (hG : Measurable G)
    (hc : ContinuousOn Zc (closedBall (0:Pos) 1)) :
    Measurable ((closedBall (0:Pos) 1).indicator (fun x => G (Zc x - z))) := by
  have h1 : Measurable ((closedBall (0:Pos) 1).piecewise Zc (fun _ => 0)) :=
    hc.measurable_piecewise continuousOn_const measurableSet_closedBall
  have h2 : (closedBall (0:Pos) 1).indicator (fun x => G (Zc x - z)) = (closedBall (0:Pos) 1).indicator
      (fun x => G ((closedBall (0:Pos) 1).piecewise Zc (fun _ => 0) x - z)) := by
    refine indicator_congr fun x hx => ?_
    simp only [piecewise_eq_of_mem _ _ _ hx]
  rw [h2]
  exact (hG.comp (h1.sub measurable_const)).indicator measurableSet_closedBall

/-- The two smallness facts of the guard and of the map certificate. -/
theorem mkr_gate_small {N : ℕ} (Cf Λ Kden c₁ : ℝ) (hCf : 0 ≤ Cf) (hΛ0 : 0 ≤ Λ) (hKden0 : 0 ≤ Kden)
    (hc₁0 : 0 ≤ c₁) (hgz1 : 1 ≤ gz 1 N) (hgz2 : 0 < gz 2 N) (hgz3 : 0 ≤ gz (-3) N)
    (hτ : 0 < scTau N) (hτ1 : scTau N ≤ 1) (hτsmall : scTau N ≤ 1 / (128 * (1 + Cf)))
    (hg : gz 1 N * (2 * gz (-3) N + (Kden + 125000 * (32 * c₁ + 32)) * Λ / gz 2 N + 4 * Cf * scTau N ^ 2) ≤ 1) :
    gz 1 N * (2 * gz (-3) N + Kden * Λ / gz 2 N + 4 * Cf * scTau N ^ 2) ≤ 1 ∧
    ∀ B : ℝ, B ≤ 125000 / gz 2 N * Λ → B ≤ 1 ∧ 2 * scTau N + (c₁ * B + 2 * Cf * scTau N ^ 2) ≤ 1 / 16 := by
  set Kg := Kden + 125000 * (32 * c₁ + 32) with hKg
  have hKg0 : 0 ≤ Kg := by positivity
  have hX0 : 0 ≤ Kg * Λ / gz 2 N := div_nonneg (mul_nonneg hKg0 hΛ0) hgz2.le
  have hτ2 : 0 ≤ 4 * Cf * scTau N ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hCf) (sq_nonneg _)
  have hKgΛ : Kg * Λ / gz 2 N ≤ 1 := by
    have h1 : Kg * Λ / gz 2 N ≤ 2 * gz (-3) N + Kg * Λ / gz 2 N + 4 * Cf * scTau N ^ 2 := by
      linarith only [hgz3, hτ2]
    have h2 := mul_le_mul hgz1 h1 hX0 (zero_le_one.trans hgz1)
    rw [one_mul] at h2
    exact h2.trans hg
  have hKdle : Kden ≤ Kg := le_add_of_nonneg_right (by positivity)
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ hg
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hgz1)
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKdle hΛ0) hgz2.le
    linarith only [this]
  · intro B hB
    have h1 : (125000 * (32 * c₁ + 32)) * (Λ / gz 2 N) ≤ 1 := by
      refine le_trans ?_ hKgΛ
      rw [mul_div_assoc Kg]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hKden0) (div_nonneg hΛ0 hgz2.le)
    have h2 : B * (32 * c₁ + 32) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right hB (by positivity)).trans (le_trans (le_of_eq (by ring)) h1)
    have h3 : (1 + Cf) * scTau N ≤ 1 / 128 := by
      have := (le_div_iff₀ (by positivity : (0:ℝ) < 128 * (1 + Cf))).mp hτsmall
      linarith only [this]
    have h4 : scTau N ^ 2 ≤ scTau N := by
      rw [pow_two]
      exact mul_le_of_le_one_right hτ.le hτ1
    have h5 := mul_le_mul_of_nonneg_left h4 hCf
    have h6 : 0 ≤ Cf * scTau N := mul_nonneg hCf hτ.le
    by_cases hB0 : 0 ≤ B
    · have h7 : 0 ≤ c₁ * B := mul_nonneg hc₁0 hB0
      exact ⟨by linarith only [h2, h7, hB0], by linarith only [h2, h3, h5, h6, h7, hB0, hτ]⟩
    · have h7 : c₁ * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₁0 (not_le.mp hB0).le
      exact ⟨by linarith only [not_le.mp hB0], by linarith only [h3, h5, h6, h7, hτ]⟩

/-- The arithmetic of the constants. -/
theorem mkr_arith {Λ K₁ D H₀ Cf Lω J R b H w L P s0 : ℝ} (hΛ : 1 ≤ Λ) (hK₁0 : 0 ≤ K₁) (hD : 0 ≤ D) (hH₀ : 0 ≤ H₀)
    (hCf : 0 ≤ Cf) (hLω : 0 ≤ Lω) (hJ : 0 ≤ J) (hr : 0 ≤ R) (hRb : 0 ≤ R / b) (hP : 0 ≤ P) (hw : 0 ≤ w)
    (hL0 : 0 ≤ L) (hS₀ : s0 ≤ 2 * Cf * w) :
    256 * J * K₁ * Λ ^ 80 * L * (P + H₀ * R) * s0 +
      ((D * R + K₁ * Λ ^ 2 * (R + H ^ 2)) * (3 * Cf * w) + (8 * Cf + 8 * Lω * Cf) * (R / b) * w) * L ≤
      w * L * (Λ ^ 80 * (256 * J * K₁ * (2 * Cf * (1 + H₀)) + 3 * Cf * (D + K₁) + (8 * Cf + 8 * Lω * Cf)) *
        (P + R + R / b + H ^ 2)) := by
  set Sm := P + R + R / b + H ^ 2 with hSmd
  set Ja := 256 * J * K₁ with hJa
  have hJa0 : 0 ≤ Ja := mul_nonneg (mul_nonneg (by norm_num) hJ) hK₁0
  clear_value Ja
  have hSm0 : 0 ≤ Sm := add_nonneg (add_nonneg (add_nonneg hP hr) hRb) (sq_nonneg _)
  have hΛ80 : 1 ≤ Λ ^ 80 := one_le_pow₀ hΛ
  have h80 : Λ ^ 2 ≤ Λ ^ 80 := pow_le_pow_right₀ hΛ (by norm_num)
  have hΛa0 : 0 ≤ Ja * Λ ^ 80 := mul_nonneg hJa0 (zero_le_one.trans hΛ80)
  have hRH0 : 0 ≤ R + H ^ 2 := add_nonneg hr (sq_nonneg _)
  have a1 : R ≤ Sm := by linarith only [hSmd, hP, hRb, sq_nonneg H]
  have h1 : P + H₀ * R ≤ (1 + H₀) * Sm := by
    have b1 : P ≤ Sm := by linarith only [hSmd, hr, hRb, sq_nonneg H]
    have b3 := mul_le_mul_of_nonneg_left a1 hH₀
    linarith only [b1, b3]
  have h2 : D * R + K₁ * Λ ^ 2 * (R + H ^ 2) ≤ Λ ^ 80 * (D + K₁) * Sm := by
    have a2 : R + H ^ 2 ≤ Sm := by linarith only [hSmd, hP, hRb]
    have a3 : D * R ≤ Λ ^ 80 * D * Sm :=
      mul_le_mul (le_mul_of_one_le_left hD hΛ80) a1 hr (mul_nonneg (zero_le_one.trans hΛ80) hD)
    have a4 : K₁ * Λ ^ 2 * (R + H ^ 2) ≤ Λ ^ 80 * K₁ * Sm :=
      mul_le_mul ((mul_le_mul_of_nonneg_left h80 hK₁0).trans_eq (mul_comm _ _)) a2 hRH0
        (mul_nonneg (zero_le_one.trans hΛ80) hK₁0)
    exact (add_le_add a3 a4).trans_eq (by ring)
  have h3 : R / b ≤ Λ ^ 80 * Sm := by
    have b1 : R / b ≤ Sm := by linarith only [hSmd, hP, hr, sq_nonneg H]
    exact b1.trans (le_mul_of_one_le_left hSm0 hΛ80)
  have c1 : Ja * Λ ^ 80 * (P + H₀ * R) * (2 * Cf) ≤ Ja * Λ ^ 80 * ((1 + H₀) * Sm) * (2 * Cf) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hΛa0) (mul_nonneg (by norm_num) hCf)
  have c2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hCf)
  have c3 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 8 * Cf + 8 * Lω * Cf by positivity)
  have hcore := add_le_add (add_le_add c1 c2) c3
  have h0 : 0 ≤ Ja * Λ ^ 80 * L * (P + H₀ * R) :=
    mul_nonneg (mul_nonneg hΛa0 hL0) (add_nonneg hP (mul_nonneg hH₀ hr))
  refine (add_le_add (mul_le_mul_of_nonneg_left hS₀ h0) le_rfl).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hcore (mul_nonneg hw hL0)).trans_eq ?_)
  · ring
  · ring

/-- Pointwise comparison of the two amplitudes. -/
theorem mkr_amp_compare (p W Wt ψ : Pos → ℝ) (ε δ : ℝ) (hε : 0 ≤ ε) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψs : ∀ x : Pos, 1 < ‖x‖ → ψ x = 0) (hpb : ∀ x, |p x - ψ x| ≤ ε * ψ x)
    (h : ∀ x : Pos, ‖x‖ ≤ 1 → |W x - Wt x| ≤ δ) :
    ∀ x, |p x * W x - ψ x * Wt x| ≤ (ε + δ) * ψ x := by
  intro x
  by_cases hx : ‖x‖ ≤ 1
  · have h2 : p x * W x - ψ x * Wt x = (p x - ψ x) * W x + ψ x * (W x - Wt x) := by ring
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (p x - ψ x) (W x), abs_mul (ψ x), abs_of_nonneg (hW x).1, abs_of_nonneg (hψ0 x), add_mul]
    refine add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hW x).2).trans (hpb x)) ?_
    exact (mul_le_mul_of_nonneg_left (h x hx) (hψ0 x)).trans_eq (mul_comm _ _)
  · have h0 := hψs x (lt_of_not_ge hx)
    have hp0 : p x = 0 := by
      have := hpb x
      rw [h0, mul_zero, sub_zero] at this
      exact abs_nonpos_iff.mp this
    simp only [h0, hp0, zero_mul, sub_zero, abs_zero, mul_zero, le_refl]

/-- Where the guard is one, the relative predictor is the unguarded left predictor minus the right one. -/
theorem mkr_dz_raw {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N) (hM : IsMatching M)
    (ξ : Fin N → Pos) (Q : Finset (Fin n)) (om : Fin n → Pos × Pos) (e : Fin n) (hij : (M e).1 ≠ (M e).2)
    (x y : Pos) (hx : ‖x‖ ≤ 1) (t : ℝ)
    (g1 : F.den s (frozenArray Zh M ξ Q om e (x,y)) (M e).1 (M e).2 = 1) :
    (F.dz s (frozenArray Zh M ξ Q om e (x,y)) (M e).1 (M e).2 t).1 =
      (F.path s (frozenRawArray Zh M ξ Q om e x) (M e).1 t +
        F.corr s (frozenRawArray Zh M ξ Q om e x) (M e).1 (M e).2 t).1 -
      (F.pred s (frozenArray Zh M ξ Q om e (0,y)) (M e).2 (M e).1 t).1 := by
  set i := (M e).1 with hid
  set j := (M e).2 with hjd
  set X := frozenArray Zh M ξ Q om e (x,y) with hX
  have hSep := frozen_relative_separates (F := F) s Zh M ξ Q om e hij x y t
  change (F.dz s X i j t).1 = (F.pred s (frozenArray Zh M ξ Q om e (x,0)) i j t).1 -
    (F.pred s (frozenArray Zh M ξ Q om e (0,y)) j i t).1 at hSep
  have hpc : F.pred s (frozenArray Zh M ξ Q om e (x,0)) i j t = F.pred s X i j t :=
    frozen_pred_congr_except_partner F s _ _ i j hij (fun k hk =>
      frozen_shift_update_congr_component Zh M ξ Q om e (x,0) (x,y) k (Or.inl rfl) (Or.inr hk)) t
  have hraw : frozenRawArray Zh M ξ Q om e x = frozenArray Zh M ξ Q om e (x,0) :=
    frozen_raw_array_eq Zh M hM ξ Q om e x hx
  have hagree : ∀ k ≠ j, X k = frozenRawArray Zh M ξ Q om e x k := fun k hk => by
    rw [hraw]
    exact frozen_shift_update_congr_component Zh M ξ Q om e (x,y) (x,0) k (Or.inl rfl) (Or.inr hk)
  have hcc := mkr_corr_congr F s X _ i j hij hagree t
  have hpp : F.path s X i t = F.path s (frozenRawArray Zh M ξ Q om e x) i t := by
    unfold Pred.path; rw [hagree i hij]
  have hp : F.pred s (frozenArray Zh M ξ Q om e (x,0)) i j t =
      F.path s (frozenRawArray Zh M ξ Q om e x) i t +
        F.corr s (frozenRawArray Zh M ξ Q om e x) i j t := by
    rw [hpc]
    unfold Pred.pred
    rw [g1, inv_one, one_smul, hcc, hpp]
  rw [hSep, hp]

end ChaosF.S7
