module

public import VPFPChaos.Tracking.A2.KernelLipschitz
public import VPFPChaos.Tracking.A2.DyadicDifferentiation

/-!
# A2: an integrated Hörmander-type tail bound for `DK_a`

For `‖z - c‖ ≤ 2ρ`, the integral of `‖DK_a(y - z) - DK_a(y - c)‖` over the complement
of the ball of radius `64ρ` around `c` is bounded by a constant independent of `a`, `ρ`,
`c` and `z`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- The model tail kernel `((δ + ‖y - c‖)^4)⁻¹`. -/
noncomputable def trkA2_G (c : Pos) (δ : ℝ) (y : Pos) : ℝ :=
  ((δ + ‖y - c‖) ^ 4)⁻¹

/-- The reference integral `∫ ((1 + ‖w‖)^4)⁻¹`. -/
noncomputable def trkA2_K0 : ℝ :=
  ∫ w : Pos, ((1 + ‖w‖) ^ 4)⁻¹

/-- The model tail kernel as a real power. -/
lemma trkA2_G_eq_rpow (c : Pos) (δ : ℝ) (y : Pos) (hδ : 0 ≤ δ) :
    trkA2_G c δ y = (δ + ‖y - c‖) ^ (-(4 - (0 : ℝ))) := by
  unfold trkA2_G
  rw [Real.rpow_neg (by linarith [norm_nonneg (y - c), hδ])]
  norm_num

/-- The reference integral as a real power. -/
lemma trkA2_K0_eq_rpow :
    trkA2_K0 = ∫ w : Pos, (1 + ‖w‖) ^ (-(4 - (0 : ℝ))) := by
  unfold trkA2_K0
  congr 1
  funext w
  rw [Real.rpow_neg (by positivity)]
  norm_num

/-- Integrability of the model tail kernel. -/
lemma trkA2_integrable_G (c : Pos) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (trkA2_G c δ) (volume : Measure Pos) := by
  have h := CoulombCutoff.integrable_add_norm_rpow (α := (0 : ℝ)) (by norm_num) hδ
  refine h.comp_sub_right c |>.congr (Filter.Eventually.of_forall fun y => ?_)
  exact (trkA2_G_eq_rpow c δ y hδ.le).symm

/-- The integral of the model tail kernel. -/
lemma trkA2_integral_G (c : Pos) {δ : ℝ} (hδ : 0 < δ) :
    (∫ y : Pos, trkA2_G c δ y) = δ⁻¹ * trkA2_K0 := by
  have h := CoulombCutoff.integral_add_norm_rpow (α := (0 : ℝ)) (δ := δ) hδ
  have hshift : (∫ y : Pos, trkA2_G c δ y) =
      ∫ y : Pos, (δ + ‖y - c‖) ^ (-(4 - (0 : ℝ))) := by
    congr 1
    funext y
    exact trkA2_G_eq_rpow c δ y hδ.le
  rw [hshift]
  calc (∫ y : Pos, (δ + ‖y - c‖) ^ (-(4 - (0 : ℝ))))
      = ∫ x : Pos, (fun w : Pos => (δ + ‖w‖) ^ (-(4 - (0 : ℝ)))) (x - c) := rfl
    _ = ∫ w : Pos, (δ + ‖w‖) ^ (-(4 - (0 : ℝ))) :=
        MeasureTheory.integral_sub_right_eq_self
          (fun w : Pos => (δ + ‖w‖) ^ (-(4 - (0 : ℝ)))) c
    _ = δ ^ (0 - 1 : ℝ) * ∫ w : Pos, (1 + ‖w‖) ^ (-(4 - (0 : ℝ))) := h
    _ = δ⁻¹ * trkA2_K0 := by
        rw [trkA2_K0_eq_rpow]
        congr 1
        rw [show (0 : ℝ) - 1 = (-1 : ℝ) by ring, Real.rpow_neg_one]

/-- The reference integral is nonnegative. -/
lemma trkA2_K0_nonneg : 0 ≤ trkA2_K0 := by
  unfold trkA2_K0
  exact integral_nonneg fun w => by positivity

/-- Uniform-in-`z` integrated Hörmander tail bound for `DK_a`: there is a nonnegative
integrable majorant `H` of `y ↦ ‖DK_a(y-z)-DK_a(y-c)‖` on the complement of the ball of
radius `64ρ` around `c`, depending on `a,c,ρ` but not on `z`, with integral at most a
constant independent of `a,c,ρ,z`. -/
lemma trkA2_DKernelCLM_tail_uniform {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ (c : Pos) (ρ : ℝ), 0 < ρ →
      ∃ H : Pos → ℝ, Integrable H (volume : Measure Pos) ∧ (∀ y : Pos, 0 ≤ H y) ∧
        (∫ y : Pos, H y ∂(volume : Measure Pos)) ≤ C ∧
        ∀ (z y : Pos), ‖z - c‖ ≤ 2 * ρ → y ∈ (closedBall c (64 * ρ))ᶜ →
          ‖trkA2_DKernelCLM φ a (y - z) -
            trkA2_DKernelCLM φ a (y - c)‖ ≤ H y := by
  obtain ⟨L, hL0, hLip⟩ := trkA2_DKernelCLM_lipschitz_small hφ
  obtain ⟨Cd, hCd0, hSub⟩ := trkA2_DKernelCLM_sub_uniform hφ
  set K0 := trkA2_K0 with hK0def
  have hK0nn : 0 ≤ K0 := trkA2_K0_nonneg
  let C : ℝ := 256 * L * K0 + Cd * K0 + 1
  have hC0 : 0 ≤ C := by
    have h1 : 0 ≤ 256 * L * K0 := by positivity
    have h2 : 0 ≤ Cd * K0 := mul_nonneg hCd0 hK0nn
    dsimp [C]; linarith
  refine ⟨C, hC0, fun a ha c ρ hρ => ?_⟩
  set D : ℝ := 2 * ρ with hDdef
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have ha4rpow : a ^ (-(4 : ℝ)) = (a ^ 4)⁻¹ := by
    rw [Real.rpow_neg ha.le]
    norm_num
  by_cases hcase : 32 * ρ < 4 * a
  · -- small-`ρ` regime: majorant with scale `4a`
    have hδ : 0 < 4 * a := by positivity
    let A1 : ℝ := 4096 * L * D
    let A2 : ℝ := 16 * Cd * D
    let H : Pos → ℝ := fun y => (A1 + A2) * trkA2_G c (4 * a) y
    have hGint := trkA2_integrable_G c hδ
    have hHint : Integrable H (volume : Measure Pos) := hGint.const_mul (A1 + A2)
    have hHnn : ∀ y : Pos, 0 ≤ H y := by
      intro y
      have hGnn : 0 ≤ trkA2_G c (4 * a) y := by unfold trkA2_G; positivity
      have hA1 : 0 ≤ A1 := by dsimp [A1]; positivity
      have hA2 : 0 ≤ A2 := by dsimp [A2]; positivity
      exact mul_nonneg (add_nonneg hA1 hA2) hGnn
    have hpt : ∀ (z y : Pos), ‖z - c‖ ≤ 2 * ρ → y ∈ (closedBall c (64 * ρ))ᶜ →
        ‖trkA2_DKernelCLM φ a (y - z) -
          trkA2_DKernelCLM φ a (y - c)‖ ≤ H y := by
      intro z y hd hyS
      set d : ℝ := ‖z - c‖ with hddef
      have hd0 : 0 ≤ d := norm_nonneg _
      have hdD : d ≤ D := by dsimp [D]; linarith
      have hwnorm : 64 * ρ ≤ ‖y - c‖ := by
        have hgt : 64 * ρ < dist y c := by
          simpa [mem_closedBall] using hyS
        rw [dist_eq_norm] at hgt
        exact le_of_lt hgt
      set w : Pos := y - c with hwdef
      by_cases hwsmall : ‖w‖ < 4 * a
      · -- Lipschitz regime
        have hρlt : 64 * ρ < 4 * a := lt_of_le_of_lt hwnorm hwsmall
        have hρa : ρ < a / 16 := by linarith
        have hdlt : d < a / 8 := by linarith
        have hdecomp : y - z = w + (c - z) := by rw [hwdef]; abel
        have hw2norm : ‖y - z‖ ≤ 8 * a := by
          calc ‖y - z‖ = ‖w + (c - z)‖ := by rw [hdecomp]
            _ ≤ ‖w‖ + ‖c - z‖ := norm_add_le _ _
            _ = ‖w‖ + d := by rw [hddef, norm_sub_rev c z]
            _ ≤ 4 * a + a / 8 := by linarith
            _ ≤ 8 * a := by linarith
        have hw8 : ‖y - c‖ ≤ 8 * a := by linarith
        have hlip := hLip a ha (y - c) (y - z) hw8 hw2norm
        have hdist : ‖(y - z) - (y - c)‖ = d := by
          have heq : (y - z) - (y - c) = c - z := by abel
          rw [heq, hddef, norm_sub_rev]
        rw [hdist] at hlip
        have hsymm : ‖trkA2_DKernelCLM φ a (y - z) -
            trkA2_DKernelCLM φ a (y - c)‖ =
            ‖trkA2_DKernelCLM φ a (y - c) -
              trkA2_DKernelCLM φ a (y - z)‖ := norm_sub_rev _ _
        rw [hsymm]
        have hsum : 4 * a + ‖y - c‖ ≤ 8 * a := by dsimp [w] at hwsmall; linarith
        have hGcompare : ((8 * a) ^ 4)⁻¹ ≤ trkA2_G c (4 * a) y := by
          unfold trkA2_G
          refine inv_anti₀ (by positivity) ?_
          exact pow_le_pow_left₀ (by positivity) hsum 4
        have hDlt : D < a / 4 := by
          dsimp [D]; linarith
        have hbound1 : L * a ^ (-(4 : ℝ)) * d ≤
            A1 * trkA2_G c (4 * a) y := by
          rw [ha4rpow]
          have hstep : L * (a ^ 4)⁻¹ * d ≤ L * (a ^ 4)⁻¹ * D := by
            exact mul_le_mul_of_nonneg_left hdD (by positivity)
          calc L * (a ^ 4)⁻¹ * d
              ≤ L * (a ^ 4)⁻¹ * D := hstep
            _ = 4096 * L * D * ((8 * a) ^ 4)⁻¹ := by
                field_simp
                ring
            _ ≤ 4096 * L * D * trkA2_G c (4 * a) y := by
                have hcoef : 0 ≤ 4096 * L * D := mul_nonneg (mul_nonneg (by norm_num) hL0) hD0
                exact mul_le_mul_of_nonneg_left hGcompare hcoef
            _ = A1 * trkA2_G c (4 * a) y := by dsimp [A1]
        have hF2nn : 0 ≤ A2 * trkA2_G c (4 * a) y := by
          have : 0 ≤ trkA2_G c (4 * a) y := by unfold trkA2_G; positivity
          dsimp [A2]; positivity
        have hfinal : ‖trkA2_DKernelCLM φ a (y - c) -
              trkA2_DKernelCLM φ a (y - z)‖ ≤
            A1 * trkA2_G c (4 * a) y + A2 * trkA2_G c (4 * a) y := by
          calc ‖trkA2_DKernelCLM φ a (y - c) -
                trkA2_DKernelCLM φ a (y - z)‖
              ≤ L * a ^ (-(4 : ℝ)) * d := hlip
            _ ≤ A1 * trkA2_G c (4 * a) y := hbound1
            _ ≤ A1 * trkA2_G c (4 * a) y + A2 * trkA2_G c (4 * a) y := by linarith [hF2nn]
        simpa only [H, add_mul] using hfinal
      · -- large-`w` regime
        have hlarge : 4 * a ≤ ‖w‖ := le_of_not_gt hwsmall
        have hdist : ‖(y - z) - (y - c)‖ = d := by
          have heq : (y - z) - (y - c) = c - z := by abel
          rw [heq, hddef, norm_sub_rev]
        have hcond : 16 * ‖(y - z) - (y - c)‖ ≤ ‖y - c‖ := by
          rw [hdist, ← hwdef]
          have : 16 * d ≤ 32 * ρ := by linarith
          exact le_trans this (le_trans (by linarith) hwnorm)
        have hsub := hSub a ha (y - c) (y - z)
          (by simpa [hwdef] using hlarge) hcond
        rw [hdist] at hsub
        have hsymm : ‖trkA2_DKernelCLM φ a (y - z) -
            trkA2_DKernelCLM φ a (y - c)‖ =
            ‖trkA2_DKernelCLM φ a (y - c) -
              trkA2_DKernelCLM φ a (y - z)‖ := norm_sub_rev _ _
        rw [hsymm]
        have hsum : 4 * a + ‖y - c‖ ≤ 2 * ‖y - c‖ := by
          have : 4 * a ≤ ‖y - c‖ := by simpa [hwdef] using hlarge
          linarith
        have hGcompare : ‖y - c‖ ^ (-(4 : ℝ)) ≤
            16 * trkA2_G c (4 * a) y := by
          have hnorm4 : (‖y - c‖ ^ 4)⁻¹ = ‖y - c‖ ^ (-(4 : ℝ)) := by
            rw [Real.rpow_neg (norm_nonneg _)]; norm_num
          have hpowle : (4 * a + ‖y - c‖) ^ 4 ≤ 16 * ‖y - c‖ ^ 4 := by
            calc (4 * a + ‖y - c‖) ^ 4 ≤ (2 * ‖y - c‖) ^ 4 :=
                  pow_le_pow_left₀ (by positivity) hsum 4
              _ = 16 * ‖y - c‖ ^ 4 := by ring
          have hinv := inv_anti₀ (by positivity) hpowle
          unfold trkA2_G
          calc ‖y - c‖ ^ (-(4 : ℝ)) = (‖y - c‖ ^ 4)⁻¹ := hnorm4.symm
            _ ≤ 16 * ((4 * a + ‖y - c‖) ^ 4)⁻¹ := by
              have h16 := mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℝ) ≤ 16)
              rwa [show (16:ℝ) * (16 * ‖y - c‖ ^ 4)⁻¹ = (‖y - c‖ ^ 4)⁻¹ by
                field_simp] at h16
            _ = 16 * trkA2_G c (4 * a) y := rfl
        have hcoef : 0 ≤ Cd * d := mul_nonneg hCd0 hd0
        have hbound2 : Cd * d * ‖y - c‖ ^ (-(4 : ℝ)) ≤
            16 * Cd * D * trkA2_G c (4 * a) y := by
          have hstep : Cd * d * ‖y - c‖ ^ (-(4 : ℝ)) ≤
              Cd * D * ‖y - c‖ ^ (-(4 : ℝ)) := by
            have hpow : 0 ≤ ‖y - c‖ ^ (-(4 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdD hCd0) hpow
          calc Cd * d * ‖y - c‖ ^ (-(4 : ℝ))
              ≤ Cd * D * ‖y - c‖ ^ (-(4 : ℝ)) := hstep
            _ ≤ Cd * D * (16 * trkA2_G c (4 * a) y) :=
                mul_le_mul_of_nonneg_left hGcompare (mul_nonneg hCd0 hD0)
            _ = 16 * Cd * D * trkA2_G c (4 * a) y := by ring
        have hF1nn : 0 ≤ A1 * trkA2_G c (4 * a) y := by
          have : 0 ≤ trkA2_G c (4 * a) y := by unfold trkA2_G; positivity
          dsimp [A1]; positivity
        have hfinal : ‖trkA2_DKernelCLM φ a (y - c) -
              trkA2_DKernelCLM φ a (y - z)‖ ≤
            A1 * trkA2_G c (4 * a) y + A2 * trkA2_G c (4 * a) y := by
          calc ‖trkA2_DKernelCLM φ a (y - c) -
                trkA2_DKernelCLM φ a (y - z)‖
              ≤ Cd * d * ‖y - c‖ ^ (-(4 : ℝ)) := hsub
            _ ≤ 16 * Cd * D * trkA2_G c (4 * a) y := hbound2
            _ = A2 * trkA2_G c (4 * a) y := by dsimp [A2]
            _ ≤ A1 * trkA2_G c (4 * a) y + A2 * trkA2_G c (4 * a) y := by linarith [hF1nn]
        simpa only [H, add_mul] using hfinal
    have hHintegral : (∫ y : Pos, H y ∂(volume : Measure Pos)) ≤ C := by
      dsimp only [H]
      rw [integral_const_mul, trkA2_integral_G c hδ]
      have hratio : D * a⁻¹ ≤ 1 / 4 := by
        have hDa : D < a / 4 := by dsimp [D]; linarith
        rw [mul_inv_le_iff₀ ha]
        nlinarith
      have hδinv : ((4 * a)⁻¹) = a⁻¹ / 4 := by field_simp [ha.ne']
      rw [hδinv]
      have hcoef : (A1 + A2) * (a⁻¹ / 4 * K0) =
          (1024 * L * K0 + 4 * Cd * K0) * (D * a⁻¹) := by
        dsimp [A1, A2]; ring
      rw [hcoef]
      have h1 : 0 ≤ 1024 * L * K0 + 4 * Cd * K0 := by
        have hL : 0 ≤ 1024 * L * K0 := by positivity
        have hC : 0 ≤ 4 * Cd * K0 := by positivity
        linarith
      calc (1024 * L * K0 + 4 * Cd * K0) * (D * a⁻¹)
          ≤ (1024 * L * K0 + 4 * Cd * K0) * (1 / 4) :=
            mul_le_mul_of_nonneg_left hratio h1
        _ ≤ 256 * L * K0 + Cd * K0 := by
            have hL : 0 ≤ L * K0 := mul_nonneg hL0 hK0nn
            have hCd : 0 ≤ Cd * K0 := mul_nonneg hCd0 hK0nn
            nlinarith
        _ ≤ C := by
            dsimp [C]
            have hLK : 0 ≤ 256 * L * K0 := mul_nonneg (mul_nonneg (by norm_num) hL0) hK0nn
            linarith
    exact ⟨H, hHint, hHnn, hHintegral, hpt⟩
  · -- large-`ρ` regime: majorant with scale `32ρ`
    have hδ : 0 < 32 * ρ := by positivity
    have hlargea : 4 * a ≤ 32 * ρ := le_of_not_gt hcase
    let A2 : ℝ := 16 * Cd * D
    let H : Pos → ℝ := fun y => A2 * trkA2_G c (32 * ρ) y
    have hGint := trkA2_integrable_G c hδ
    have hHint : Integrable H (volume : Measure Pos) := hGint.const_mul A2
    have hHnn : ∀ y : Pos, 0 ≤ H y := by
      intro y
      have hGnn : 0 ≤ trkA2_G c (32 * ρ) y := by unfold trkA2_G; positivity
      have hA2 : 0 ≤ A2 := by dsimp [A2]; positivity
      exact mul_nonneg hA2 hGnn
    have hpt : ∀ (z y : Pos), ‖z - c‖ ≤ 2 * ρ → y ∈ (closedBall c (64 * ρ))ᶜ →
        ‖trkA2_DKernelCLM φ a (y - z) -
          trkA2_DKernelCLM φ a (y - c)‖ ≤ H y := by
      intro z y hd hyS
      set d : ℝ := ‖z - c‖ with hddef
      have hd0 : 0 ≤ d := norm_nonneg _
      have hdD : d ≤ D := by dsimp [D]; linarith
      have hwnorm : 64 * ρ ≤ ‖y - c‖ := by
        have hgt : 64 * ρ < dist y c := by
          simpa [mem_closedBall] using hyS
        rw [dist_eq_norm] at hgt
        exact le_of_lt hgt
      have hlarge : 4 * a ≤ ‖y - c‖ := by linarith
      have hdist : ‖(y - z) - (y - c)‖ = d := by
        have heq : (y - z) - (y - c) = c - z := by abel
        rw [heq, hddef, norm_sub_rev]
      have hcond : 16 * ‖(y - z) - (y - c)‖ ≤ ‖y - c‖ := by
        rw [hdist]; linarith
      have hsub := hSub a ha (y - c) (y - z) hlarge hcond
      rw [hdist] at hsub
      have hsymm : ‖trkA2_DKernelCLM φ a (y - z) -
          trkA2_DKernelCLM φ a (y - c)‖ =
          ‖trkA2_DKernelCLM φ a (y - c) -
            trkA2_DKernelCLM φ a (y - z)‖ := norm_sub_rev _ _
      rw [hsymm]
      have hsum : 32 * ρ + ‖y - c‖ ≤ 2 * ‖y - c‖ := by linarith
      have hGcompare : ‖y - c‖ ^ (-(4 : ℝ)) ≤
          16 * trkA2_G c (32 * ρ) y := by
        have hnorm4 : (‖y - c‖ ^ 4)⁻¹ = ‖y - c‖ ^ (-(4 : ℝ)) := by
          rw [Real.rpow_neg (norm_nonneg _)]; norm_num
        have hpowle : (32 * ρ + ‖y - c‖) ^ 4 ≤ 16 * ‖y - c‖ ^ 4 := by
          calc (32 * ρ + ‖y - c‖) ^ 4 ≤ (2 * ‖y - c‖) ^ 4 :=
                pow_le_pow_left₀ (by positivity) hsum 4
            _ = 16 * ‖y - c‖ ^ 4 := by ring
        have hinv := inv_anti₀ (by positivity) hpowle
        unfold trkA2_G
        calc ‖y - c‖ ^ (-(4 : ℝ)) = (‖y - c‖ ^ 4)⁻¹ := hnorm4.symm
          _ ≤ 16 * ((32 * ρ + ‖y - c‖) ^ 4)⁻¹ := by
            have h16 := mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℝ) ≤ 16)
            rwa [show (16:ℝ) * (16 * ‖y - c‖ ^ 4)⁻¹ = (‖y - c‖ ^ 4)⁻¹ by
              field_simp] at h16
          _ = 16 * trkA2_G c (32 * ρ) y := rfl
      have hstep : Cd * d * ‖y - c‖ ^ (-(4 : ℝ)) ≤
          Cd * D * ‖y - c‖ ^ (-(4 : ℝ)) := by
        have hpow : 0 ≤ ‖y - c‖ ^ (-(4 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdD hCd0) hpow
      calc ‖trkA2_DKernelCLM φ a (y - c) -
            trkA2_DKernelCLM φ a (y - z)‖
          ≤ Cd * d * ‖y - c‖ ^ (-(4 : ℝ)) := hsub
        _ ≤ Cd * D * ‖y - c‖ ^ (-(4 : ℝ)) := hstep
        _ ≤ Cd * D * (16 * trkA2_G c (32 * ρ) y) :=
            mul_le_mul_of_nonneg_left hGcompare (mul_nonneg hCd0 hD0)
        _ = A2 * trkA2_G c (32 * ρ) y := by dsimp [A2]; ring
        _ = H y := rfl
    have hHintegral : (∫ y : Pos, H y ∂(volume : Measure Pos)) ≤ C := by
      dsimp only [H]
      rw [integral_const_mul, trkA2_integral_G c hδ]
      have hrat : 16 * D * ((32 * ρ)⁻¹) ≤ 1 := by
        dsimp [D]
        have hpos : (0 : ℝ) < 32 * ρ := by positivity
        have hcancel : 16 * (2 * ρ) * (32 * ρ)⁻¹ = 1 := by
          field_simp [hρ.ne']
          ring
        rw [hcancel]
      have hcoef : A2 * ((32 * ρ)⁻¹ * K0) =
          Cd * (16 * D * (32 * ρ)⁻¹) * K0 := by dsimp [A2]; ring
      rw [hcoef]
      have hCdK : 0 ≤ Cd * K0 := mul_nonneg hCd0 hK0nn
      calc Cd * (16 * D * (32 * ρ)⁻¹) * K0
          ≤ Cd * 1 * K0 := by
            have h16d : 0 ≤ 16 * D * (32 * ρ)⁻¹ := by positivity
            gcongr
        _ = Cd * K0 := by ring
        _ ≤ C := by
            dsimp [C]
            have hLK : 0 ≤ 256 * L * K0 := mul_nonneg (mul_nonneg (by norm_num) hL0) hK0nn
            linarith
    exact ⟨H, hHint, hHnn, hHintegral, hpt⟩

/-- Integrated Hörmander tail bound for `DK_a` (corollary of `trkA2_DKernelCLM_tail_uniform`). -/
lemma trkA2_DKernelCLM_tail_integral {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ (c z : Pos) (ρ : ℝ), 0 < ρ →
      ‖z - c‖ ≤ 2 * ρ →
      (∫ y in (closedBall c (64 * ρ))ᶜ,
        ‖trkA2_DKernelCLM φ a (y - z) -
          trkA2_DKernelCLM φ a (y - c)‖ ∂(volume : Measure Pos)) ≤ C := by
  obtain ⟨C, hC0, h⟩ := trkA2_DKernelCLM_tail_uniform hφ
  refine ⟨C, hC0, fun a ha c z ρ hρ hd => ?_⟩
  obtain ⟨H, hHint, hHnn, hHle, hHdom⟩ := h a ha c ρ hρ
  have hcont : Continuous fun y : Pos =>
      ‖trkA2_DKernelCLM φ a (y - z) -
        trkA2_DKernelCLM φ a (y - c)‖ := by
    have hk_cont : Continuous (trkA2_DKernelCLM φ a) :=
      trkA2_DKernelCLM_continuous hφ ha
    exact (((hk_cont.comp (continuous_id.sub continuous_const)).sub
      (hk_cont.comp (continuous_id.sub continuous_const))).norm)
  have hfint : IntegrableOn (fun y : Pos =>
      ‖trkA2_DKernelCLM φ a (y - z) -
        trkA2_DKernelCLM φ a (y - c)‖) (closedBall c (64 * ρ))ᶜ (volume : Measure Pos) := by
    refine Integrable.mono' hHint.integrableOn hcont.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_closedBall.compl).mpr ?_
    exact Filter.Eventually.of_forall fun y hy => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hHdom z y hd hy
  have hmono : (∫ y in (closedBall c (64 * ρ))ᶜ,
        ‖trkA2_DKernelCLM φ a (y - z) -
          trkA2_DKernelCLM φ a (y - c)‖ ∂(volume : Measure Pos)) ≤
      ∫ y in (closedBall c (64 * ρ))ᶜ, H y ∂(volume : Measure Pos) := by
    refine setIntegral_mono_on hfint hHint.integrableOn measurableSet_closedBall.compl ?_
    intro y hy
    exact hHdom z y hd hy
  have hleall : (∫ y in (closedBall c (64 * ρ))ᶜ, H y ∂(volume : Measure Pos)) ≤
      ∫ y : Pos, H y ∂(volume : Measure Pos) :=
    setIntegral_le_integral hHint (Filter.Eventually.of_forall hHnn)
  exact hmono.trans (hleall.trans hHle)

end VPFPChaos.Tracking.A2
