module

public import RieszChaos.Proofs.TbEncFlow

/-! # Kinematic bounds restricted to the observation horizon -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- Velocity of the frame flow is `C_E`-Lipschitz in time on `[0,t]`. -/
private theorem dense_encounter_vel_lip_on {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {t : ℝ}
    (hΦ : ∀ z : Phase, ∀ s∈Icc 0 t,
      HasDerivWithinAt (fun r=>Φ r 0 z) (vlasovField 2 f s (Φ s 0 z)) (Icc 0 t) s)
    {CE : ℝ} (hCE : ∀ u ∈ Icc 0 t, ∀ x : Pos, ‖rieszField 2 f u x‖ ≤ CE)
    (z : Phase) {u σ : ℝ} (hu : u ∈ Icc 0 t) (hσ : σ ∈ Icc 0 t) :
    ‖(Φ u 0 z).2 - (Φ σ 0 z).2‖ ≤ CE * ‖u - σ‖ := by
  have hd : ∀ r ∈ Icc 0 t, HasDerivWithinAt (fun r => (Φ r 0 z).2)
      (rieszField 2 f r (position (Φ r 0 z))) (Icc 0 t) r := by
    intro r hr
    exact tb_snd_hasDerivWithinAt (hΦ z r hr)
  exact tb_mv hd (fun r hr => hCE r hr _) hσ hu

/-- Position of the frame flow is Lipschitz in time with the velocity bound. -/
private theorem dense_encounter_pos_lip_on {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {t : ℝ}
    (hΦ : ∀ z : Phase, ∀ s∈Icc 0 t,
      HasDerivWithinAt (fun r=>Φ r 0 z) (vlasovField 2 f s (Φ s 0 z)) (Icc 0 t) s)
    (z : Phase) {B : ℝ} (hB : ∀ r ∈ Icc 0 t, ‖(Φ r 0 z).2‖ ≤ B) {u σ : ℝ}
    (hu : u ∈ Icc 0 t) (hσ : σ ∈ Icc 0 t) :
    ‖(Φ u 0 z).1 - (Φ σ 0 z).1‖ ≤ B * ‖u - σ‖ := by
  have hd : ∀ r ∈ Icc 0 t, HasDerivWithinAt (fun r => (Φ r 0 z).1)
      ((Φ r 0 z).2) (Icc 0 t) r := by
    intro r hr
    exact tb_fst_hasDerivWithinAt (hΦ z r hr)
  exact tb_mv hd (fun r hr => hB r hr) hσ hu

/-- Trajectory bound: for `s, σ ∈ [0,t]` with `t ≤ 1` and `‖(Φ_{σ,0} z).2‖ ≤ R`,
the phase displacement `Φ_{s,0} z - Φ_{σ,0} z` has norm at most `(R + C_E) t`. -/
theorem dense_encounter_traj_dist_on {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {t : ℝ}
    (hΦ : ∀ z : Phase, ∀ s∈Icc 0 t,
      HasDerivWithinAt (fun r=>Φ r 0 z) (vlasovField 2 f s (Φ s 0 z)) (Icc 0 t) s) (ht1 : t ≤ 1)
    {CE : ℝ} (hCE0 : 0 ≤ CE)
    (hCE : ∀ u ∈ Icc 0 t, ∀ x : Pos, ‖rieszField 2 f u x‖ ≤ CE)
    (z : Phase) {σ R : ℝ} (hR0 : 0 ≤ R) (hR : ‖(Φ σ 0 z).2‖ ≤ R) {s : ℝ}
    (hs : s ∈ Icc 0 t) (hσ : σ ∈ Icc 0 t) :
    ‖Φ s 0 z - Φ σ 0 z‖ ≤ (R + CE) * t := by
  have ht0 : 0 ≤ t := le_trans hσ.1 hσ.2
  have hdist : ∀ r ∈ Icc 0 t, ‖r - σ‖ ≤ t := by
    intro r hr
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hr.1, hr.2, hσ.1, hσ.2]
  have hB : ∀ r ∈ Icc 0 t, ‖(Φ r 0 z).2‖ ≤ R + CE * t := by
    intro r hr
    have h1 := dense_encounter_vel_lip_on hΦ hCE z hr hσ
    have h2 : CE * ‖r - σ‖ ≤ CE * t := mul_le_mul_of_nonneg_left (hdist r hr) hCE0
    have h3 : ‖(Φ r 0 z).2‖ ≤ ‖(Φ r 0 z).2 - (Φ σ 0 z).2‖ + ‖(Φ σ 0 z).2‖ := by
      have := norm_add_le ((Φ r 0 z).2 - (Φ σ 0 z).2) ((Φ σ 0 z).2)
      simpa using this
    linarith
  have hpos := dense_encounter_pos_lip_on hΦ z hB hs hσ
  have hvel := dense_encounter_vel_lip_on hΦ hCE z hs hσ
  have hst := hdist s hs
  have ha0 : 0 ≤ ‖s - σ‖ := norm_nonneg _
  have hBt : 0 ≤ R + CE * t := by positivity
  rw [Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub]
  apply max_le
  · have e1 : (R + CE * t) * ‖s - σ‖ ≤ (R + CE * t) * t :=
      mul_le_mul_of_nonneg_left hst hBt
    have e2 : (R + CE * t) * t ≤ (R + CE) * t := by
      nlinarith [mul_nonneg hCE0 ht0, mul_nonneg (mul_nonneg hCE0 ht0) (sub_nonneg.mpr ht1)]
    linarith
  · have e1 : CE * ‖s - σ‖ ≤ CE * t := mul_le_mul_of_nonneg_left hst hCE0
    have e2 : CE * t ≤ (R + CE) * t := by nlinarith
    linarith

/-- The model separation: `Y(s) = X_s - X'_s` stays close to `r e + (s-σ) w`. -/
theorem dense_encounter_model_error_on {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {t : ℝ}
    (hΦ : ∀ z : Phase, ∀ s∈Icc 0 t,
      HasDerivWithinAt (fun r=>Φ r 0 z) (vlasovField 2 f s (Φ s 0 z)) (Icc 0 t) s)
    {CE : ℝ} (hCE0 : 0 ≤ CE)
    (hCE : ∀ u ∈ Icc 0 t, ∀ x : Pos, ‖rieszField 2 f u x‖ ≤ CE)
    (z z' : Phase) {σ δ r : ℝ} (v v' e : Pos)
    (hv : ‖(Φ σ 0 z).2 - v‖ ≤ δ) (hv' : ‖(Φ σ 0 z').2 - v'‖ ≤ δ)
    (hY : ‖(Φ σ 0 z).1 - (Φ σ 0 z').1 - r • e‖ ≤ δ * r)
    {s : ℝ} (hs : s ∈ Icc 0 t) (hσ : σ ∈ Icc 0 t) :
    ‖(Φ s 0 z).1 - (Φ s 0 z').1 - (r • e + (s - σ) • (v - v'))‖ ≤
      δ * r + (2 * δ + 2 * CE * t) * ‖s - σ‖ := by
  set G : ℝ → Pos := fun u => (Φ u 0 z).1 - (Φ u 0 z').1 - (u - σ) • (v - v') with hGdef
  have hG : ∀ u ∈ Icc 0 t, HasDerivWithinAt G ((Φ u 0 z).2 - (Φ u 0 z').2 - (v - v')) (Icc 0 t) u := by
    intro u hu
    have h1 : HasDerivWithinAt (fun r => (Φ r 0 z).1) ((Φ u 0 z).2) (Icc 0 t) u :=
      tb_fst_hasDerivWithinAt (hΦ z u hu)
    have h1' : HasDerivWithinAt (fun r => (Φ r 0 z').1) ((Φ u 0 z').2) (Icc 0 t) u :=
      tb_fst_hasDerivWithinAt (hΦ z' u hu)
    have h2 : HasDerivWithinAt (fun r : ℝ => (r - σ) • (v - v')) (v - v') (Icc 0 t) u := by
      have := ((hasDerivWithinAt_id u (Icc 0 t)).sub_const σ).smul_const (v - v')
      simpa using this
    exact (h1.sub h1').sub h2
  have hbd : ∀ u ∈ Icc 0 t, ‖(Φ u 0 z).2 - (Φ u 0 z').2 - (v - v')‖ ≤ 2 * δ + 2 * CE * t := by
    intro u hu
    have e : (Φ u 0 z).2 - (Φ u 0 z').2 - (v - v') =
        ((Φ u 0 z).2 - (Φ σ 0 z).2) + ((Φ σ 0 z).2 - v) - ((Φ u 0 z').2 - (Φ σ 0 z').2)
          - ((Φ σ 0 z').2 - v') := by abel
    have a1 := dense_encounter_vel_lip_on hΦ hCE z hu hσ
    have a2 := dense_encounter_vel_lip_on hΦ hCE z' hu hσ
    have a3 : CE * ‖u - σ‖ ≤ CE * t := mul_le_mul_of_nonneg_left (tb_abs_sub_le hu hσ) hCE0
    rw [e]
    have n1 := norm_add_le ((Φ u 0 z).2 - (Φ σ 0 z).2) ((Φ σ 0 z).2 - v)
    have n2 := norm_sub_le (((Φ u 0 z).2 - (Φ σ 0 z).2) + ((Φ σ 0 z).2 - v))
      ((Φ u 0 z').2 - (Φ σ 0 z').2)
    have n3 := norm_sub_le ((((Φ u 0 z).2 - (Φ σ 0 z).2) + ((Φ σ 0 z).2 - v))
      - ((Φ u 0 z').2 - (Φ σ 0 z').2)) ((Φ σ 0 z').2 - v')
    have a4 : ‖(Φ u 0 z').2 - (Φ σ 0 z').2‖ ≤ CE * t := le_trans (a2) a3
    linarith
  have key := tb_mv hG (fun u hu => hbd u hu) hσ hs
  have e2 : (Φ s 0 z).1 - (Φ s 0 z').1 - (r • e + (s - σ) • (v - v')) =
      (G s - G σ) + ((Φ σ 0 z).1 - (Φ σ 0 z').1 - r • e) := by
    simp only [hGdef, sub_self, zero_smul, sub_zero]
    abel
  rw [e2]
  have n := norm_add_le (G s - G σ) ((Φ σ 0 z).1 - (Φ σ 0 z').1 - r • e)
  nlinarith [key, hY, n]

end RieszChaos.ProofsB
