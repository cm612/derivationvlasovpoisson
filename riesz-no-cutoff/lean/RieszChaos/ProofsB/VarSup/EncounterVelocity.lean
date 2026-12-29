module

public import RieszChaos.Setting.Linearised
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

open scoped InnerProduct

namespace RieszChaos.ProofsB

set_option maxHeartbeats 200000 in
/-- Two bounded velocity centers have opposite cosine phases at arbitrarily large
frequency, and their difference lies close to the transverse velocity. -/
theorem varSup_encounter_velocity {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) (L₀ : ℝ) :
    ∃ (L δ : ℝ) (v v' e w : Pos),
      L₀ ≤ L ∧ 1 ≤ L ∧ 0 < δ ∧ δ ≤ θ / 16 ∧
      ‖e‖ = 1 ∧ ‖w‖ = 2 ∧ inner ℝ e w = 0 ∧
      e = EuclideanSpace.single 0 (1 : ℝ) ∧ ‖v‖ ≤ 2 ∧ ‖v'‖ ≤ 2 ∧
      ‖v - v' - w‖ ≤ θ / 4 ∧
      (∀ u : Pos, ‖u - v‖ ≤ 4 * δ → |Real.cos (L * u 0) - 1| ≤ θ / 4) ∧
      (∀ u : Pos, ‖u - v'‖ ≤ 4 * δ → |Real.cos (L * u 0) + 1| ≤ θ / 4) := by
  let L : ℝ := max L₀ (max 1 (Real.pi / (θ / 4)))
  have hL₀ : L₀ ≤ L := le_max_left _ _
  have hL : 1 ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hθquarter : 0 < θ / 4 := by positivity
  have hshift : Real.pi / L ≤ θ / 4 := by
    have h : Real.pi / (θ / 4) ≤ L :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h' := (div_le_iff₀ hθquarter).mp h
    exact (div_le_iff₀ hLpos).mpr (by simpa only [mul_comm] using h')
  let e : Pos := EuclideanSpace.single 0 (1 : ℝ)
  let v : Pos := EuclideanSpace.single 1 (1 : ℝ)
  let w : Pos := (2 : ℝ) • v
  let shift : Pos := (Real.pi / L) • e
  let v' : Pos := shift - v
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  have hw : ‖w‖ = 2 := by norm_num [w, norm_smul, hv]
  have hv₀ : v 0 = 0 := by simp [v]
  have he₀ : e 0 = 1 := by simp [e]
  have hw₀ : w 0 = 0 := by simp [w, PiLp.smul_apply, hv₀]
  have horth : inner ℝ e w = 0 := by
    change inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) w = 0
    rw [EuclideanSpace.inner_single_left, hw₀, mul_zero]
  have hshiftNorm : ‖shift‖ ≤ θ / 4 := by
    change ‖(Real.pi / L) • e‖ ≤ θ / 4
    rw [norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg Real.pi_pos.le hLpos.le)]
    exact hshift
  have hv' : ‖v'‖ ≤ 2 := by
    calc
      ‖v'‖ ≤ ‖shift‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [hv]; linarith
  have hdiff : ‖v - v' - w‖ ≤ θ / 4 := by
    have h : v - v' - w = -shift := by
      dsimp [v', w]
      rw [two_smul]
      abel
    simpa only [h, norm_neg] using hshiftNorm
  have hv'₀ : v' 0 = Real.pi / L := by
    simp [v', shift, PiLp.sub_apply, PiLp.smul_apply, he₀, hv₀]
  let phase : Pos → ℝ := fun u => Real.cos (L * u 0)
  have hphase : Continuous phase := by
    have hcoord : Continuous (fun u : Pos => u 0) :=
      PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) 0
    exact Real.continuous_cos.comp (continuous_const.mul hcoord)
  have hphase_v : phase v = 1 := by simp [phase, hv₀]
  have hphase_v' : phase v' = -1 := by
    simp [phase, hv'₀, mul_div_cancel₀, hLpos.ne']
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp
    (hphase.continuousAt (x := v)) (θ / 4) hθquarter
  obtain ⟨r', hr', hball'⟩ := Metric.continuousAt_iff.mp
    (hphase.continuousAt (x := v')) (θ / 4) hθquarter
  let δ : ℝ := min (θ / 16) (min r r' / 8)
  have hδ : 0 < δ := lt_min (by positivity) (div_pos (lt_min hr hr') (by norm_num))
  have hδr : 4 * δ < r := by
    have h := (min_le_right (θ / 16) (min r r' / 8)).trans
      (div_le_div_of_nonneg_right (min_le_left r r') (by norm_num))
    change δ ≤ r / 8 at h
    linarith
  have hδr' : 4 * δ < r' := by
    have h := (min_le_right (θ / 16) (min r r' / 8)).trans
      (div_le_div_of_nonneg_right (min_le_right r r') (by norm_num))
    change δ ≤ r' / 8 at h
    linarith
  refine ⟨L, δ, v, v', e, w, hL₀, hL, hδ, min_le_left _ _, he, hw, horth, rfl,
    by rw [hv]; norm_num, hv', hdiff, ?_, ?_⟩
  · intro u hu
    have h := hball (x := u) (by rw [dist_eq_norm]; exact hu.trans_lt hδr)
    simpa only [Real.dist_eq, hphase_v, phase] using h.le
  · intro u hu
    have h := hball' (x := u) (by rw [dist_eq_norm]; exact hu.trans_lt hδr')
    simpa only [Real.dist_eq, hphase_v', sub_neg_eq_add, phase] using h.le

end RieszChaos.ProofsB
