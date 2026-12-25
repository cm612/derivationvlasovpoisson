module

public import RepulsiveChaos.Infra.ProfilePlateau
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-! # The Part F profile `g = zeta r^(1-sigma) + (1-zeta) r^(-2)` (G1-F)

`CutoffData zeta` has exactly the fields of `Cutoff zeta` of `ChaosF.Setting.Basic` except monotonicity (which is not needed).
This file does not import `ChaosF`; `ChaosF` obtains `CutoffData` from `Cutoff` and `coreProfile zeta = cutG zeta sigmaStar`
is definitional. -/

@[expose] public section
namespace RepulsiveChaos
open Set
open scoped ContDiff

/-- The cut-off hypotheses on `zeta` (the fields of `ChaosF.Cutoff` apart from monotonicity). -/
structure CutoffData (ζ : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ ζ (Ici 0)
  mem_Icc : ∀ r, 0 ≤ r → ζ r ∈ Icc (0 : ℝ) 1
  one_of_le : ∀ r, 0 ≤ r → r ≤ 3 / 4 → ζ r = 1
  zero_of_ge : ∀ r, 1 ≤ r → ζ r = 0

/-- `g(r) = zeta(r) r^(1-sigma) + (1-zeta(r)) r^(-2)`. -/
noncomputable def cutG (ζ : ℝ → ℝ) (σ r : ℝ) : ℝ :=
  ζ r * r ^ (1 - σ) + (1 - ζ r) * r ^ (-2 : ℝ)

theorem CutoffData.lipschitz {ζ : ℝ → ℝ} (h : CutoffData ζ) :
    ∃ Lζ : ℝ, 0 ≤ Lζ ∧ ∀ p q : ℝ, 3 / 4 ≤ p → p ≤ q → q ≤ 1 → |ζ p - ζ q| ≤ Lζ * (q - p) := by
  have hopen : ContDiffOn ℝ ∞ ζ (Ioi 0) := h.smooth.mono Ioi_subset_Ici_self
  have hc : ContinuousOn (deriv ζ) (Icc (3 / 4 : ℝ) 1) :=
    (hopen.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)).mono
      (fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max B 0, le_max_right _ _, fun p q hp hpq hq => ?_⟩
  have hdiff : ∀ x ∈ Icc (3 / 4 : ℝ) 1, DifferentiableAt ℝ ζ x := fun x hx =>
    ((hopen.contDiffAt (isOpen_Ioi.mem_nhds (lt_of_lt_of_le (by norm_num) hx.1))).differentiableAt
      (by simp))
  have := (convex_Icc (3 / 4 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le hdiff
    (fun x hx => (hB x hx).trans (le_max_left B 0)) (x := p) (y := q) ⟨hp, hpq.trans hq⟩ ⟨hpq.trans' hp, hq⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hpq)] at this
  rwa [abs_sub_comm]

theorem cutG_continuousOn {ζ : ℝ → ℝ} (h : CutoffData ζ) (σ : ℝ) :
    ContinuousOn (cutG ζ σ) (Ioi 0) := by
  have hz : ContinuousOn ζ (Ioi 0) := h.smooth.continuousOn.mono Ioi_subset_Ici_self
  have h1 : ContinuousOn (fun r : ℝ => r ^ (1 - σ)) (Ioi 0) :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx))
  have h2 : ContinuousOn (fun r : ℝ => r ^ (-2 : ℝ)) (Ioi 0) :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx))
  unfold cutG
  exact (hz.mul h1).add ((continuousOn_const.sub hz).mul h2)

theorem cutG_nonneg {ζ : ℝ → ℝ} (h : CutoffData ζ) (σ r : ℝ) (hr : 0 ≤ r) : 0 ≤ cutG ζ σ r := by
  obtain ⟨z0, z1⟩ := h.mem_Icc r hr
  unfold cutG
  exact add_nonneg (mul_nonneg z0 (Real.rpow_nonneg hr _))
    (mul_nonneg (by linarith) (Real.rpow_nonneg hr _))

theorem cutG_spec {ζ : ℝ → ℝ} (h : CutoffData ζ) (Lζ : ℝ) (hL : 0 ≤ Lζ)
    (hLip : ∀ p q : ℝ, 3 / 4 ≤ p → p ≤ q → q ≤ 1 → |ζ p - ζ q| ≤ Lζ * (q - p))
    (σ : ℝ) (hs : 0 < σ) (hs1 : σ < 1) :
    IsRadialProfile σ (plateauCg (12 + 2 * Lζ) (3 / 4) (16 / 9)) (cutG ζ σ) := by
  have hcont : ContinuousOn (cutG ζ σ) (Ioi 0) := cutG_continuousOn h σ
  have hin : ∀ r : ℝ, 0 < r → r ≤ 3 / 4 → cutG ζ σ r = r ^ (1 - σ) := by
    intro r hr h1
    unfold cutG
    rw [h.one_of_le r hr.le h1]; ring
  have hout : ∀ r : ℝ, 1 ≤ r → cutG ζ σ r = r ^ (-2 : ℝ) := by
    intro r hr
    unfold cutG
    rw [h.zero_of_ge r hr]; ring
  -- bounds on the transition region
  have hb3 : (3 / 4 : ℝ) ^ (-3 : ℝ) = 64 / 27 := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, rpow_neg_natish _ (by norm_num)]
    norm_num
  have hb2 : (3 / 4 : ℝ) ^ (-2 : ℝ) = 16 / 9 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg_natish _ (by norm_num)]
    norm_num
  have hmid : ∀ r : ℝ, 3 / 4 ≤ r → r ≤ 1 →
      3 / 4 ≤ r ^ (1 - σ) ∧ r ^ (1 - σ) ≤ 1 ∧ 1 ≤ r ^ (-2 : ℝ) ∧ r ^ (-2 : ℝ) ≤ 16 / 9 := by
    intro r h1 h2
    have hr : 0 < r := by linarith
    refine ⟨?_, Real.rpow_le_one hr.le h2 (by linarith), ?_, ?_⟩
    · have : r ^ (1 : ℝ) ≤ r ^ (1 - σ) :=
        Real.rpow_le_rpow_of_exponent_ge hr h2 (by linarith)
      rw [Real.rpow_one] at this
      linarith
    · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr h2 (by norm_num)
    · rw [← hb2]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by norm_num)
  have hgmid : ∀ r : ℝ, 3 / 4 ≤ r → r ≤ 1 → 3 / 4 ≤ cutG ζ σ r ∧ cutG ζ σ r ≤ 16 / 9 := by
    intro r h1 h2
    obtain ⟨a1, a2, b1, b2⟩ := hmid r h1 h2
    obtain ⟨z0, z1⟩ := h.mem_Icc r (by linarith)
    unfold cutG
    constructor <;> nlinarith
  have hlip : ∀ p q : ℝ, 3 / 4 ≤ p → p ≤ q → q ≤ 1 →
      |cutG ζ σ p - cutG ζ σ q| ≤ (12 + 2 * Lζ) * (q - p) := by
    intro p q hp hpq hq
    have hp0 : 0 < p := by linarith
    have hq0 : 0 < q := by linarith
    have hd : 0 ≤ q - p := by linarith
    have hb : |p ^ (-2 : ℝ) - q ^ (-2 : ℝ)| ≤ 5 * (q - p) := by
      have := rpow_diff_le (-2) (3 / 4) p q (by norm_num) (by norm_num) hp hpq
      have e : -(-2 : ℝ) * (3 / 4 : ℝ) ^ ((-2 : ℝ) - 1) = 128 / 27 := by
        rw [show (-2 : ℝ) - 1 = -3 by norm_num, hb3]; norm_num
      rw [e] at this
      nlinarith
    have ha : |p ^ (1 - σ) - q ^ (1 - σ)| ≤ 2 * (q - p) := by
      have := rpow_diff_le_pos (1 - σ) (3 / 4) p q (by linarith) (by linarith) (by norm_num) hp hpq
      have e1 : (3 / 4 : ℝ) ^ ((1 - σ) - 1) ≤ 4 / 3 := by
        have h1 : (3 / 4 : ℝ) ^ ((1 - σ) - 1) ≤ (3 / 4 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        rw [Real.rpow_neg_one] at h1
        linarith
      have hpos : 0 ≤ (3 / 4 : ℝ) ^ ((1 - σ) - 1) := Real.rpow_nonneg (by norm_num) _
      have hc : (1 - σ) * (3 / 4 : ℝ) ^ ((1 - σ) - 1) ≤ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hc hd]
    have hz := hLip p q hp hpq hq
    obtain ⟨a1, a2, b1, b2⟩ := hmid p hp (hpq.trans hq)
    obtain ⟨z0, z1⟩ := h.mem_Icc q hq0.le
    have hz0 : |ζ q| ≤ 1 := by rw [abs_of_nonneg z0]; exact z1
    have hab : |p ^ (1 - σ) - p ^ (-2 : ℝ)| ≤ 16 / 9 := by
      rw [abs_le]; constructor <;> linarith
    have e : cutG ζ σ p - cutG ζ σ q = (p ^ (-2 : ℝ) - q ^ (-2 : ℝ))
        + (ζ p - ζ q) * (p ^ (1 - σ) - p ^ (-2 : ℝ))
        + ζ q * ((p ^ (1 - σ) - q ^ (1 - σ)) - (p ^ (-2 : ℝ) - q ^ (-2 : ℝ))) := by
      unfold cutG; ring
    rw [e]
    have t2 : |(ζ p - ζ q) * (p ^ (1 - σ) - p ^ (-2 : ℝ))| ≤ Lζ * (q - p) * (16 / 9) := by
      rw [abs_mul]
      exact mul_le_mul hz hab (abs_nonneg _) (mul_nonneg hL hd)
    have t3 : |ζ q * ((p ^ (1 - σ) - q ^ (1 - σ)) - (p ^ (-2 : ℝ) - q ^ (-2 : ℝ)))| ≤ 7 * (q - p) := by
      rw [abs_mul]
      have := abs_sub (p ^ (1 - σ) - q ^ (1 - σ)) (p ^ (-2 : ℝ) - q ^ (-2 : ℝ))
      calc |ζ q| * |(p ^ (1 - σ) - q ^ (1 - σ)) - (p ^ (-2 : ℝ) - q ^ (-2 : ℝ))|
          ≤ 1 * (7 * (q - p)) := mul_le_mul hz0 (by linarith) (abs_nonneg _) (by norm_num)
        _ = 7 * (q - p) := by ring
    have := abs_add_le (p ^ (-2 : ℝ) - q ^ (-2 : ℝ) + (ζ p - ζ q) * (p ^ (1 - σ) - p ^ (-2 : ℝ)))
      (ζ q * ((p ^ (1 - σ) - q ^ (1 - σ)) - (p ^ (-2 : ℝ) - q ^ (-2 : ℝ))))
    have := abs_add_le (p ^ (-2 : ℝ) - q ^ (-2 : ℝ)) ((ζ p - ζ q) * (p ^ (1 - σ) - p ^ (-2 : ℝ)))
    nlinarith [mul_nonneg hL hd]
  exact isRadialProfile_of_plateau σ hs hs1 (cutG ζ σ) hcont hin hout (12 + 2 * Lζ) (3 / 4) (16 / 9)
    (by norm_num) (by linarith)
    (fun r h1 h2 => (hgmid r h1 h2).1) (fun r h1 h2 => (hgmid r h1 h2).2) hlip

/-- A bound on the first derivative of `ζ` on `[0,∞)` (the case `j = 1` of `ChaosF.CutoffBound`)
is a Lipschitz bound on the transition region. -/
theorem CutoffData.lipschitz_of_bound {ζ : ℝ → ℝ} (h : CutoffData ζ) (Cz : ℝ)
    (hz : ∀ r : ℝ, 0 ≤ r → ‖iteratedDerivWithin 1 ζ (Ici 0) r‖ ≤ Cz) :
    ∀ p q : ℝ, 3 / 4 ≤ p → p ≤ q → q ≤ 1 → |ζ p - ζ q| ≤ max Cz 0 * (q - p) := by
  intro p q hp hpq hq
  have hopen : ContDiffOn ℝ ∞ ζ (Ioi 0) := h.smooth.mono Ioi_subset_Ici_self
  have hdiff : ∀ x ∈ Icc (3 / 4 : ℝ) 1, DifferentiableAt ℝ ζ x := fun x hx =>
    ((hopen.contDiffAt (isOpen_Ioi.mem_nhds (lt_of_lt_of_le (by norm_num) hx.1))).differentiableAt
      (by simp))
  have hbd : ∀ x ∈ Icc (3 / 4 : ℝ) 1, ‖deriv ζ x‖ ≤ max Cz 0 := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx.1
    have h1 := hz x hx0.le
    rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds (Ici_mem_nhds hx0)] at h1
    exact h1.trans (le_max_left _ _)
  have := (convex_Icc (3 / 4 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le hdiff hbd
    (x := p) (y := q) ⟨hp, hpq.trans hq⟩ ⟨hpq.trans' hp, hq⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hpq)] at this
  rwa [abs_sub_comm]

/-- The Part F profile family: one cut-off `ζ N` for each `N`, with a common derivative bound `Cz`.
The constant `Cg` depends on `Cz` only. -/
@[instance_reducible] noncomputable def cutFamily (ζ : ℕ → ℝ → ℝ) (h : ∀ ν, CutoffData (ζ ν))
    (Cz : ℝ) (hz : ∀ ν r, 0 ≤ r → ‖iteratedDerivWithin 1 (ζ ν) (Ici 0) r‖ ≤ Cz) :
    ProfileFamily where
  g := fun ν => cutG (ζ ν)
  Cg := plateauCg (12 + 2 * max Cz 0) (3 / 4) (16 / 9)
  one_le := by
    unfold plateauCg
    have := le_max_right Cz 0
    norm_num
    nlinarith
  spec := fun ν σ hs hs1 =>
    cutG_spec (h ν) _ (le_max_right _ _) ((h ν).lipschitz_of_bound Cz (hz ν)) σ hs hs1
  nonneg := fun ν => cutG_nonneg (h ν)
  zero := fun ν σ hσ => by
    have h : (1 - σ) ≠ 0 := sub_ne_zero.2 (Ne.symm hσ)
    unfold cutG
    rw [Real.zero_rpow h, Real.zero_rpow (by norm_num)]; simp
  cont := fun ν => cutG_continuousOn (h ν)

end RepulsiveChaos
