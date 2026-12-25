module

public import ChaosF.Section3.Proofs.CpHessC2
public import ChaosF.Section3.Proofs.CpHessD
public import ChaosF.Section3.Proofs.CpTransB

/-! # Part F, Section 3: the velocity-Hessian estimate of one slab and `cp_t5` (FILE CpHessG, prefix `cp_`)

Smoothness of the three pieces `P1, P2, P3` of the parameter derivative of one box term in the
velocity variable (`cp_P1_contDiff` etc.), the norm identity `‖fderiv (fderiv g)‖ = ‖iteratedFDeriv 2 g‖`,
the estimate `cp_slab` of the second velocity derivative summed over the boxes of one slab, and
`cp_t5_of`: the bound of `cp_t5` with the time derivative `cp_d0` as an explicit hypothesis. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

lemma cp_P1_contDiff (ε U a w σ u : ℝ) (hU : U ≠ 0) (e : cp_Lat) (x X V v₀ : Pos) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v => cp_P1 ε U a w σ u e x X V v₀ v) := by
  unfold cp_P1
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => cp_P a w σ u v + cp_c a w e x) :=
    (cp_P a w σ u).contDiff.add contDiff_const
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ mx_be) :=
    mx_be_contDiff.fderiv_right (by simp)
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => (v - v₀, (0 : Pos))) :=
    (contDiff_id.sub contDiff_const).prodMk contDiff_const
  have h4 : ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => fderiv ℝ mx_be (cp_P a w σ u v + cp_c a w e x) (v - v₀, (0 : Pos))) :=
    (h2.comp h1).clm_apply h3
  exact (contDiff_const.mul h4).mul (cp_inner_contDiff hU _ _)

lemma cp_P2_contDiff (ε U a w σ u : ℝ) (hU : U ≠ 0) (e : cp_Lat) (x X V Xd v₀ : Pos) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v => cp_P2 ε U a w σ u e x X V Xd v₀ v) := by
  unfold cp_P2
  exact (cp_be_contDiff a w σ u e x).mul (cp_inner_contDiff hU _ _)

lemma cp_P3_contDiff (ε U a w σ u : ℝ) (hU : U ≠ 0) (e : cp_Lat) (x X V Vd : Pos) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v => cp_P3 ε U a w σ u e x X V Vd v) := by
  unfold cp_P3
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (mx_J U)) :=
    (mx_J_contDiff hU).fderiv_right (by simp)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => fderiv ℝ (mx_J U) (v - V) Vd) :=
    (h1.comp (contDiff_id.sub contDiff_const)).clm_apply contDiff_const
  exact ((cp_be_contDiff a w σ u e x).mul (ContDiff.inner ℝ contDiff_const h2)).neg

lemma cp_norm_fderiv_two (g : Pos → ℝ) (v : Pos) :
    ‖fderiv ℝ (fun v₁ => fderiv ℝ g v₁) v‖ = ‖iteratedFDeriv ℝ 2 g v‖ := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ g) (x := v), norm_iteratedFDeriv_fderiv]

theorem cp_slab : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε U a w σ u L R2 Λ Vb : ℝ) (𝒞 : Finset cp_Lat)
    (x v : Pos) (X V Xd Vd : cp_Lat → Pos),
    0 < ε → 0 < a → 0 < w → w ≤ U → 0 < U → 0 ≤ u - σ → u - σ ≤ a → 0 ≤ Vb → 1 ≤ Λ →
    1 + Real.log (1 + R2 / ε) ≤ Λ → L ^ 2 * w ≤ U / 16 →
    (∀ e ∈ 𝒞, ‖x - X e‖ ≤ R2) → (∀ e ∈ 𝒞, ‖Vd e‖ ≤ Vb) → (∀ e ∈ 𝒞, ‖Xd e - V e‖ ≤ U) →
    (∀ e ∈ 𝒞, ‖w • (mx_pt e).2 - V e‖ ≤ 8 * U) →
    ∑ e ∈ 𝒞, ‖iteratedFDeriv ℝ 2 (fun y => cp_P1 ε U a w σ u e x (X e) (V e) v y
        + cp_P2 ε U a w σ u e x (X e) (V e) (Xd e) v y
        + cp_P3 ε U a w σ u e x (X e) (V e) (Vd e) y) v‖ ≤
      C * Λ * (∑ e ∈ 𝒞, cp_be a w σ u e x v / (ε + ‖x - X e‖) / w ^ 2
        + (a⁻¹ / (U * w ^ 2) + Vb / (U ^ 2 * w ^ 2) + Real.exp (-L ^ 2 / 8) / (ε * w ^ 2))) := by
  obtain ⟨C1, hC10, hC1⟩ := cp_b2_P1
  obtain ⟨C2, hC20, hC2⟩ := cp_b2_P2
  obtain ⟨C3, hC30, hC3⟩ := cp_b2_P3
  obtain ⟨D, hD0, hD⟩ := cp_d3_sum
  obtain ⟨Kp, hKp⟩ := mx_be_pack
  have hK0 : 0 ≤ max Kp 0 := le_max_right _ _
  have hk1 : 0 ≤ 4 * C2 * D + C1 * max Kp 0 + C3 * max Kp 0 :=
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC20) hD0) (mul_nonneg hC10 hK0))
      (mul_nonneg hC30 hK0)
  have hk2 : 0 ≤ 40 * C2 + 4 * C2 * D + C3 * max Kp 0 :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) hC20) (mul_nonneg (mul_nonneg (by norm_num) hC20) hD0))
      (mul_nonneg hC30 hK0)
  have hk3 : 0 ≤ 40 * C2 + 4 * C2 * D + C1 * max Kp 0 :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) hC20) (mul_nonneg (mul_nonneg (by norm_num) hC20) hD0))
      (mul_nonneg hC10 hK0)
  have hk4 : 0 ≤ 40 * C2 + C1 * max Kp 0 + C3 * max Kp 0 :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) hC20) (mul_nonneg hC10 hK0)) (mul_nonneg hC30 hK0)
  have hCnn : 0 ≤ 40 * C2 + 4 * C2 * D + C1 * max Kp 0 + C3 * max Kp 0 := by
    linarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 40) hC20]
  refine ⟨_, hCnn, ?_⟩
  intro ε U a w σ u L R2 Λ Vb 𝒞 x v X V Xd Vd hε ha hw hwU hU hu0 hua hVb hΛ1 hΛ hL hx hVd hXd hWV
  have hUne : U ≠ 0 := hU.ne'
  have hΛ0 : 0 ≤ Λ := by linarith
  have hq1 : 0 ≤ a⁻¹ / (U * w ^ 2) := div_nonneg (inv_nonneg.2 ha.le) (mul_nonneg hU.le (sq_nonneg w))
  have hq2 : 0 ≤ Vb / (U ^ 2 * w ^ 2) := div_nonneg hVb (mul_nonneg (sq_nonneg U) (sq_nonneg w))
  have hq3 : 0 ≤ Real.exp (-L ^ 2 / 8) / (ε * w ^ 2) :=
    div_nonneg (Real.exp_pos _).le (mul_nonneg hε.le (sq_nonneg w))
  have hbe0 : ∀ e : cp_Lat, 0 ≤ cp_be a w σ u e x v := fun e => by
    rw [cp_be_eq]; exact (mx_be_pos _).le
  have hS0 : 0 ≤ ∑ e ∈ 𝒞, cp_be a w σ u e x v / (ε + ‖x - X e‖) / w ^ 2 :=
    Finset.sum_nonneg fun e _ => div_nonneg (div_nonneg (hbe0 e)
      (by linarith [norm_nonneg (x - X e)])) (sq_nonneg w)
  rcases 𝒞.eq_empty_or_nonempty with hE | ⟨e0, he0⟩
  · simp only [hE, Finset.sum_empty, zero_add]
    exact mul_nonneg (mul_nonneg (by linarith) hΛ0) (by linarith)
  · have hR2 : 0 ≤ R2 := le_trans (norm_nonneg _) (hx e0 he0)
    have hG : ∀ e ∈ 𝒞, ‖mx_G ε (x - X e)‖ ≤ Λ := by
      intro e he
      have hρ : √(ε ^ 2 + ‖x - X e‖ ^ 2) ≤ ε + R2 :=
        (mx_rho_le hε _).trans (by linarith [hx e he])
      have h1 := mx_G_norm hε (x - X e)
      have h2 := mx_log_le (ρ := √(ε ^ 2 + ‖x - X e‖ ^ 2)) (a := R2) hε hR2 (Real.sqrt_nonneg _) hρ
      linarith
    have hpack : ∑ e ∈ 𝒞, cp_be a w σ u e x v ≤ max Kp 0 := by
      have e1 : ∀ e : cp_Lat, cp_be a w σ u e x v
          = mx_be (((a * w)⁻¹ • (x - (u - σ) • v), w⁻¹ • v) - mx_pt e) := fun e => rfl
      simp only [e1]
      exact (hKp _ _).trans (le_max_left _ _)
    have hpt : ∀ e ∈ 𝒞, ‖iteratedFDeriv ℝ 2 (fun y => cp_P1 ε U a w σ u e x (X e) (V e) v y
        + cp_P2 ε U a w σ u e x (X e) (V e) (Xd e) v y
        + cp_P3 ε U a w σ u e x (X e) (V e) (Vd e) y) v‖ ≤
        C1 * ‖mx_G ε (x - X e)‖ * cp_be a w σ u e x v / (a * U * w ^ 2)
        + C2 * ‖fderiv ℝ (mx_G ε) (x - X e) (v - Xd e)‖ * cp_be a w σ u e x v / (U * w ^ 2)
        + C3 * ‖mx_G ε (x - X e)‖ * ‖Vd e‖ * cp_be a w σ u e x v / (U ^ 2 * w ^ 2) := by
      intro e he
      have c1 : ContDiffAt ℝ 2 (cp_P1 ε U a w σ u e x (X e) (V e) v) v :=
        ((cp_P1_contDiff ε U a w σ u hUne e x (X e) (V e) v).contDiffAt).of_le (by norm_num)
      have c2 : ContDiffAt ℝ 2 (cp_P2 ε U a w σ u e x (X e) (V e) (Xd e) v) v :=
        ((cp_P2_contDiff ε U a w σ u hUne e x (X e) (V e) (Xd e) v).contDiffAt).of_le (by norm_num)
      have c3 : ContDiffAt ℝ 2 (cp_P3 ε U a w σ u e x (X e) (V e) (Vd e)) v :=
        ((cp_P3_contDiff ε U a w σ u hUne e x (X e) (V e) (Vd e)).contDiffAt).of_le (by norm_num)
      have e12 : iteratedFDeriv ℝ 2 (fun y => cp_P1 ε U a w σ u e x (X e) (V e) v y
          + cp_P2 ε U a w σ u e x (X e) (V e) (Xd e) v y) v
          = iteratedFDeriv ℝ 2 (cp_P1 ε U a w σ u e x (X e) (V e) v) v
          + iteratedFDeriv ℝ 2 (cp_P2 ε U a w σ u e x (X e) (V e) (Xd e) v) v :=
        iteratedFDeriv_add_apply c1 c2
      have e123 : iteratedFDeriv ℝ 2 (fun y => cp_P1 ε U a w σ u e x (X e) (V e) v y
          + cp_P2 ε U a w σ u e x (X e) (V e) (Xd e) v y
          + cp_P3 ε U a w σ u e x (X e) (V e) (Vd e) y) v
          = iteratedFDeriv ℝ 2 (fun y => cp_P1 ε U a w σ u e x (X e) (V e) v y
              + cp_P2 ε U a w σ u e x (X e) (V e) (Xd e) v y) v
          + iteratedFDeriv ℝ 2 (cp_P3 ε U a w σ u e x (X e) (V e) (Vd e)) v :=
        iteratedFDeriv_add_apply (c1.add c2) c3
      have hn : ‖iteratedFDeriv ℝ 2 (fun y => cp_P1 ε U a w σ u e x (X e) (V e) v y
          + cp_P2 ε U a w σ u e x (X e) (V e) (Xd e) v y
          + cp_P3 ε U a w σ u e x (X e) (V e) (Vd e) y) v‖
          ≤ ‖iteratedFDeriv ℝ 2 (cp_P1 ε U a w σ u e x (X e) (V e) v) v‖
            + ‖iteratedFDeriv ℝ 2 (cp_P2 ε U a w σ u e x (X e) (V e) (Xd e) v) v‖
            + ‖iteratedFDeriv ℝ 2 (cp_P3 ε U a w σ u e x (X e) (V e) (Vd e)) v‖ := by
        rw [e123, e12]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have b1 := hC1 ε U a w σ u e x (X e) (V e) v ha hw hwU hu0 hua hε hUne
      have b2 := hC2 ε U a w σ u e x (X e) (V e) (Xd e) v ha hw hwU hu0 hua
      have b3 := hC3 ε U a w σ u e x (X e) (V e) (Vd e) v ha hw hwU hu0 hua hε hUne
      linarith
    have sA : ∑ e ∈ 𝒞, C1 * ‖mx_G ε (x - X e)‖ * cp_be a w σ u e x v / (a * U * w ^ 2)
        ≤ C1 * Λ * (a⁻¹ / (U * w ^ 2)) * max Kp 0 := by
      calc ∑ e ∈ 𝒞, C1 * ‖mx_G ε (x - X e)‖ * cp_be a w σ u e x v / (a * U * w ^ 2)
          ≤ ∑ e ∈ 𝒞, (C1 * Λ * (a⁻¹ / (U * w ^ 2))) * cp_be a w σ u e x v := by
            refine Finset.sum_le_sum fun e he => ?_
            have h0 : C1 * ‖mx_G ε (x - X e)‖ * cp_be a w σ u e x v / (a * U * w ^ 2)
                = (C1 * ‖mx_G ε (x - X e)‖ * (a⁻¹ / (U * w ^ 2))) * cp_be a w σ u e x v := by ring
            rw [h0]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG e he) hC10) hq1) (hbe0 e)
        _ = (C1 * Λ * (a⁻¹ / (U * w ^ 2))) * ∑ e ∈ 𝒞, cp_be a w σ u e x v := by rw [Finset.mul_sum]
        _ ≤ (C1 * Λ * (a⁻¹ / (U * w ^ 2))) * max Kp 0 :=
            mul_le_mul_of_nonneg_left hpack (mul_nonneg (mul_nonneg hC10 hΛ0) hq1)
    have hSeq : ∑ e ∈ 𝒞, cp_be a w σ u e x v / ((ε + ‖x - X e‖) * w ^ 2)
        = ∑ e ∈ 𝒞, cp_be a w σ u e x v / (ε + ‖x - X e‖) / w ^ 2 :=
      Finset.sum_congr rfl fun e _ => (div_div _ _ _).symm
    have hd := hD ε U w L R2 Λ (((a * w)⁻¹ • (x - (u - σ) • v), w⁻¹ • v)) 𝒞 x v X Xd V
      hε hw hwU hU hΛ hR2 hL rfl hx hXd hWV
    have hd' : ∑ e ∈ 𝒞, ‖fderiv ℝ (mx_G ε) (x - X e) (v - Xd e)‖ * cp_be a w σ u e x v / (U * w ^ 2)
        ≤ 40 * Λ * ∑ e ∈ 𝒞, cp_be a w σ u e x v / (ε + ‖x - X e‖) / w ^ 2
          + 4 * Λ / (ε * w ^ 2) * (D * Real.exp (-L ^ 2 / 8)) := by
      rw [← hSeq]
      exact hd
    have sB : ∑ e ∈ 𝒞, C2 * ‖fderiv ℝ (mx_G ε) (x - X e) (v - Xd e)‖ * cp_be a w σ u e x v / (U * w ^ 2)
        ≤ C2 * (40 * Λ * ∑ e ∈ 𝒞, cp_be a w σ u e x v / (ε + ‖x - X e‖) / w ^ 2
          + 4 * Λ / (ε * w ^ 2) * (D * Real.exp (-L ^ 2 / 8))) := by
      have h0 : ∑ e ∈ 𝒞, C2 * ‖fderiv ℝ (mx_G ε) (x - X e) (v - Xd e)‖ * cp_be a w σ u e x v / (U * w ^ 2)
          = C2 * ∑ e ∈ 𝒞, ‖fderiv ℝ (mx_G ε) (x - X e) (v - Xd e)‖ * cp_be a w σ u e x v / (U * w ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [h0]
      exact mul_le_mul_of_nonneg_left hd' hC20
    have sC : ∑ e ∈ 𝒞, C3 * ‖mx_G ε (x - X e)‖ * ‖Vd e‖ * cp_be a w σ u e x v / (U ^ 2 * w ^ 2)
        ≤ C3 * Λ * (Vb / (U ^ 2 * w ^ 2)) * max Kp 0 := by
      calc ∑ e ∈ 𝒞, C3 * ‖mx_G ε (x - X e)‖ * ‖Vd e‖ * cp_be a w σ u e x v / (U ^ 2 * w ^ 2)
          ≤ ∑ e ∈ 𝒞, (C3 * Λ * (Vb / (U ^ 2 * w ^ 2))) * cp_be a w σ u e x v := by
            refine Finset.sum_le_sum fun e he => ?_
            have h1 : C3 * ‖mx_G ε (x - X e)‖ * ‖Vd e‖ ≤ C3 * Λ * Vb :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hG e he) hC30) (hVd e he) (norm_nonneg _)
                (mul_nonneg hC30 hΛ0)
            have h2 : C3 * ‖mx_G ε (x - X e)‖ * ‖Vd e‖ * cp_be a w σ u e x v / (U ^ 2 * w ^ 2)
                ≤ C3 * Λ * Vb * cp_be a w σ u e x v / (U ^ 2 * w ^ 2) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (hbe0 e))
                (mul_nonneg (sq_nonneg U) (sq_nonneg w))
            have h3 : C3 * Λ * Vb * cp_be a w σ u e x v / (U ^ 2 * w ^ 2)
                = (C3 * Λ * (Vb / (U ^ 2 * w ^ 2))) * cp_be a w σ u e x v := by ring
            exact h2.trans (le_of_eq h3)
        _ = (C3 * Λ * (Vb / (U ^ 2 * w ^ 2))) * ∑ e ∈ 𝒞, cp_be a w σ u e x v := by rw [Finset.mul_sum]
        _ ≤ (C3 * Λ * (Vb / (U ^ 2 * w ^ 2))) * max Kp 0 :=
            mul_le_mul_of_nonneg_left hpack (mul_nonneg (mul_nonneg hC30 hΛ0) hq2)
    have hsumF : ∑ e ∈ 𝒞, ‖iteratedFDeriv ℝ 2 (fun y => cp_P1 ε U a w σ u e x (X e) (V e) v y
        + cp_P2 ε U a w σ u e x (X e) (V e) (Xd e) v y
        + cp_P3 ε U a w σ u e x (X e) (V e) (Vd e) y) v‖
        ≤ ∑ e ∈ 𝒞, (C1 * ‖mx_G ε (x - X e)‖ * cp_be a w σ u e x v / (a * U * w ^ 2)
          + C2 * ‖fderiv ℝ (mx_G ε) (x - X e) (v - Xd e)‖ * cp_be a w σ u e x v / (U * w ^ 2)
          + C3 * ‖mx_G ε (x - X e)‖ * ‖Vd e‖ * cp_be a w σ u e x v / (U ^ 2 * w ^ 2)) :=
      Finset.sum_le_sum fun e he => hpt e he
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsumF
    have hrest : 0 ≤ Λ * ((4 * C2 * D + C1 * max Kp 0 + C3 * max Kp 0)
          * ∑ e ∈ 𝒞, cp_be a w σ u e x v / (ε + ‖x - X e‖) / w ^ 2
        + (40 * C2 + 4 * C2 * D + C3 * max Kp 0) * (a⁻¹ / (U * w ^ 2))
        + (40 * C2 + 4 * C2 * D + C1 * max Kp 0) * (Vb / (U ^ 2 * w ^ 2))
        + (40 * C2 + C1 * max Kp 0 + C3 * max Kp 0) * (Real.exp (-L ^ 2 / 8) / (ε * w ^ 2))) :=
      mul_nonneg hΛ0 (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hk1 hS0)
        (mul_nonneg hk2 hq1)) (mul_nonneg hk3 hq2)) (mul_nonneg hk4 hq3))
    have key : ∀ X R H : ℝ, R - X = H → 0 ≤ H → X ≤ R := fun X R H h hH => by linarith
    refine (hsumF.trans (add_le_add (add_le_add sA sB) sC)).trans ?_
    exact key _ _ _ (by ring) hrest

lemma cp_norm_smul2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) (Y : E)
    (hc : 0 ≤ c) : ‖c • Y‖ = c * ‖Y‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

lemma cp_norm_sum_le2 {E : Type*} [NormedAddCommGroup E] {ι κ : Type*} (S : Finset ι)
    (T : ι → Finset κ) (f : ι → κ → E) :
    ‖∑ i ∈ S, ∑ j ∈ T i, f i j‖ ≤ ∑ i ∈ S, ∑ j ∈ T i, ‖f i j‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)

lemma cp_norm_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι κ : Type*}
    (c : ℝ) (hc : 0 ≤ c) (S : Finset ι) (T : ι → Finset κ) (f : ι → κ → E) (B : ℝ)
    (h : ∑ i ∈ S, ∑ j ∈ T i, ‖f i j‖ ≤ B) : ‖c • ∑ i ∈ S, ∑ j ∈ T i, f i j‖ ≤ c * B := by
  rw [cp_norm_smul2 c _ hc]
  exact mul_le_mul_of_nonneg_left ((cp_norm_sum_le2 S T f).trans h) hc

theorem cp_t5_of
    (hd0 : ∀ {ε U s w : ℝ} (_ : 0 < ε) (_ : U ≠ 0) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
      (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos) (Xd Vd : ℕ → cp_Lat → Pos)
      (u : ℝ) (x v : Pos), (∀ m ∈ M, u ≠ σ m ∧ u ≠ σ' m) →
        (∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (X m e) (Xd m e) u) →
        (∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (V m e) (Vd m e) u) →
        Work.DHg (fun u z => cp_g ε U s w M σ σ' a 𝒞 X V u z.1 z.2) u x v =
          s ^ 2 • ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m,
            fderiv ℝ (fun v₁ => fderiv ℝ (fun v₂ => cp_P1 ε U (a m) w (σ m) u e x (X m e u) (V m e u) v v₂
              + cp_P2 ε U (a m) w (σ m) u e x (X m e u) (V m e u) (Xd m e) v v₂
              + cp_P3 ε U (a m) w (σ m) u e x (X m e u) (V m e u) (Vd m e) v₂) v₁) v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε U w s Vb Λ R2 L : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
      (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos) (Xd Vd : ℕ → cp_Lat → Pos)
      (u : ℝ) (x v : Pos), cp_Slabs ε U w M σ σ' a → 0 ≤ Vb → 1 ≤ Λ →
        1 + Real.log (1 + R2 / ε) ≤ Λ → L ^ 2 * w ≤ U / 16 →
        (∀ m ∈ M, u ≠ σ m ∧ u ≠ σ' m) →
        (∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (X m e) (Xd m e) u) →
        (∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (V m e) (Vd m e) u) →
        (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖x - X m e u‖ ≤ R2) →
        (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖Vd m e‖ ≤ Vb) →
        (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖Xd m e - V m e u‖ ≤ U) →
        (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖w • (mx_pt e).2 - V m e u‖ ≤ 8 * U) →
        ‖Work.DHg (fun u z => cp_g ε U s w M σ σ' a 𝒞 X V u z.1 z.2) u x v‖ ≤
          C * Λ * (cp_Qp ε s w M σ σ' a 𝒞 X u x v / w ^ 2 + s ^ 2 *
            ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)),
              ((a m)⁻¹ / (U * w ^ 2) + Vb / (U ^ 2 * w ^ 2) + Real.exp (-L ^ 2 / 8) / (ε * w ^ 2))) := by
  obtain ⟨C, hC0, hC⟩ := cp_slab
  refine ⟨C, hC0, fun ε U w s Vb Λ R2 L M σ σ' a 𝒞 X V Xd Vd u x v hS hVb hΛ1 hΛ hL hu hX hV' hx hVd hXd hWV => ?_⟩
  obtain ⟨hε, hw, hwU, hU⟩ := hS.pos
  have hUne : U ≠ 0 := hU.ne'
  rw [hd0 (ε := ε) (U := U) (s := s) (w := w) hε hUne M σ σ' a 𝒞 X V Xd Vd u x v hu hX hV']
  have hslab : ∀ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)),
      ∑ e ∈ 𝒞 m, ‖fderiv ℝ (fun v₁ => fderiv ℝ (fun v₂ => cp_P1 ε U (a m) w (σ m) u e x (X m e u) (V m e u) v v₂
            + cp_P2 ε U (a m) w (σ m) u e x (X m e u) (V m e u) (Xd m e) v v₂
            + cp_P3 ε U (a m) w (σ m) u e x (X m e u) (V m e u) (Vd m e) v₂) v₁) v‖
        ≤ C * Λ * (∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x v / (ε + ‖x - X m e u‖) / w ^ 2
          + ((a m)⁻¹ / (U * w ^ 2) + Vb / (U ^ 2 * w ^ 2) + Real.exp (-L ^ 2 / 8) / (ε * w ^ 2))) := by
    intro m hm
    obtain ⟨hmM, hum⟩ := Finset.mem_filter.1 hm
    obtain ⟨-, hσa, ha⟩ := hS.slab m hmM
    have hcS := hC ε U (a m) w (σ m) u L R2 Λ Vb (𝒞 m) x v (fun e => X m e u) (fun e => V m e u)
      (Xd m) (Vd m) hε ha hw hwU hU (by linarith [hum.1]) (by linarith [hum.2]) hVb hΛ1 hΛ hL
      (fun e he => hx m hmM e he) (fun e he => hVd m hmM e he) (fun e he => hXd m hmM e he)
      (fun e he => hWV m hmM e he)
    have hF : ∑ e ∈ 𝒞 m, ‖fderiv ℝ (fun v₁ => fderiv ℝ (fun v₂ => cp_P1 ε U (a m) w (σ m) u e x (X m e u) (V m e u) v v₂
            + cp_P2 ε U (a m) w (σ m) u e x (X m e u) (V m e u) (Xd m e) v v₂
            + cp_P3 ε U (a m) w (σ m) u e x (X m e u) (V m e u) (Vd m e) v₂) v₁) v‖
        = ∑ e ∈ 𝒞 m, ‖iteratedFDeriv ℝ 2 (fun y => cp_P1 ε U (a m) w (σ m) u e x (X m e u) (V m e u) v y
            + cp_P2 ε U (a m) w (σ m) u e x (X m e u) (V m e u) (Xd m e) v y
            + cp_P3 ε U (a m) w (σ m) u e x (X m e u) (V m e u) (Vd m e) y) v‖ :=
      Finset.sum_congr rfl fun e _ => cp_norm_fderiv_two _ _
    rw [hF]
    exact hcS
  have hQ : cp_Qp ε s w M σ σ' a 𝒞 X u x v / w ^ 2 = s ^ 2 * ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)),
      ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x v / (ε + ‖x - X m e u‖) / w ^ 2 := by
    unfold cp_Qp
    simp only [Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  have h1 : ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)),
      C * Λ * (∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x v / (ε + ‖x - X m e u‖) / w ^ 2
        + ((a m)⁻¹ / (U * w ^ 2) + Vb / (U ^ 2 * w ^ 2) + Real.exp (-L ^ 2 / 8) / (ε * w ^ 2)))
      = C * Λ * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m,
            cp_be (a m) w (σ m) u e x v / (ε + ‖x - X m e u‖) / w ^ 2
          + ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)),
            ((a m)⁻¹ / (U * w ^ 2) + Vb / (U ^ 2 * w ^ 2) + Real.exp (-L ^ 2 / 8) / (ε * w ^ 2))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_add]
  have hsum' := Finset.sum_le_sum hslab
  have hc := cp_norm_chain (E := Pos →L[ℝ] Pos →L[ℝ] ℝ) (ι := ℕ) (κ := cp_Lat) (s ^ 2) (sq_nonneg s) _ _ _ _ hsum'
  refine le_trans hc (le_of_eq ?_)
  rw [h1, hQ]
  ring

end ChaosF.Proofs
