module

public import ChaosF.Final.Proofs.ThpLoc1

/-! # Job T2c, part 1: the far kernel `thpKf` is Lipschitz, and `K - ω thpKf` is supported in the unit ball. -/

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Filter Topology Metric

/-- Far part of the Coulomb kernel: `u ↦ u / max(1, |u|)^3` (globally Lipschitz). -/
noncomputable def thpKf (u : Pos) : Pos := ((max 1 ‖u‖) ^ 3)⁻¹ • u

theorem thp_inv_cube {x : ℝ} (hx : 1 ≤ x) :
    0 < (x ^ 3)⁻¹ ∧ (x ^ 3)⁻¹ ≤ 1 ∧ 1 - (x ^ 3)⁻¹ ≤ 3 * (x - 1) := by
  have hx0 : 0 < x := by linarith
  have h3 : 0 < x ^ 3 := by positivity
  have h1 : 1 ≤ x ^ 3 := one_le_pow₀ hx
  set t := (x ^ 3)⁻¹ with ht_def
  have ht : 0 < t := inv_pos.2 h3
  have htx : t * x ^ 3 = 1 := inv_mul_cancel₀ h3.ne'
  refine ⟨ht, inv_le_one_of_one_le₀ h1, ?_⟩
  have e : 1 - t = t * ((x - 1) * (x ^ 2 + x + 1)) := by
    have : x ^ 3 - 1 = (x - 1) * (x ^ 2 + x + 1) := by ring
    nlinarith [this]
  have hq : t * (x ^ 2 + x + 1) ≤ 3 := by
    have hp : 0 ≤ 3 * x ^ 3 - (x ^ 2 + x + 1) := by nlinarith
    nlinarith [mul_nonneg ht.le hp]
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.2 hx)]

theorem thp_scal_both {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    s * |(r ^ 3)⁻¹ - (s ^ 3)⁻¹| ≤ 3 * |r - s| := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have key : (r ^ 3)⁻¹ - (s ^ 3)⁻¹ = (s ^ 3 - r ^ 3) * ((r ^ 3)⁻¹ * (s ^ 3)⁻¹) := by
    field_simp
  have hpos : 0 < (r ^ 3)⁻¹ * (s ^ 3)⁻¹ := by positivity
  have hfac : s ^ 3 - r ^ 3 = (s - r) * (s ^ 2 + s * r + r ^ 2) := by ring
  have hq : 0 ≤ s ^ 2 + s * r + r ^ 2 := by positivity
  have hbd : s * (s ^ 2 + s * r + r ^ 2) * ((r ^ 3)⁻¹ * (s ^ 3)⁻¹) ≤ 3 := by
    have e : s * (s ^ 2 + s * r + r ^ 2) * ((r ^ 3)⁻¹ * (s ^ 3)⁻¹) =
        (s ^ 2 + s * r + r ^ 2) / (r ^ 3 * s ^ 2) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have a1 : r ^ 2 * s ^ 2 ≤ r ^ 3 * s ^ 2 := by
      have : r ^ 2 ≤ r ^ 3 := by nlinarith
      nlinarith [sq_nonneg s]
    have hrs : 1 ≤ r * s := by nlinarith
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    have hs2 : 1 ≤ s ^ 2 := by nlinarith
    have a2 : s * r ≤ r ^ 2 * s ^ 2 := by nlinarith
    have a3 : s ^ 2 ≤ r ^ 2 * s ^ 2 := by nlinarith
    have a4 : r ^ 2 ≤ r ^ 2 * s ^ 2 := by nlinarith
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hbd (abs_nonneg (s - r))
  have hc := abs_sub_comm r s
  rw [key, abs_mul, abs_of_pos hpos, hfac, abs_mul, abs_of_nonneg hq]
  nlinarith [hm, hc]

theorem thp_scal {r s : ℝ} (_hr : 0 ≤ r) (hs : 0 ≤ s) :
    s * |(max 1 r ^ 3)⁻¹ - (max 1 s ^ 3)⁻¹| ≤ 3 * |r - s| := by
  rcases le_total r 1 with hr1 | hr1 <;> rcases le_total s 1 with hs1 | hs1
  · rw [max_eq_left hr1, max_eq_left hs1]; simp
  · -- r ≤ 1 ≤ s
    rw [max_eq_left hr1, max_eq_right hs1]
    obtain ⟨h1, h2, h3⟩ := thp_inv_cube hs1
    have hd : |((1:ℝ) ^ 3)⁻¹ - (s ^ 3)⁻¹| = 1 - (s ^ 3)⁻¹ := by
      rw [one_pow, inv_one, abs_of_nonneg (by linarith)]
    rw [hd]
    have hsr : s - 1 ≤ |r - s| := by
      have := le_abs_self (s - r); rw [abs_sub_comm]; linarith [abs_nonneg (r - s)]
    have hst : s * (1 - (s ^ 3)⁻¹) ≤ 3 * (s - 1) := by
      have e : (s ^ 3)⁻¹ * s ^ 3 = 1 := inv_mul_cancel₀ (by positivity)
      nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), h1, h2]
    linarith
  · -- s ≤ 1 ≤ r
    rw [max_eq_right hr1, max_eq_left hs1]
    obtain ⟨h1, h2, h3⟩ := thp_inv_cube hr1
    have hd : |(r ^ 3)⁻¹ - ((1:ℝ) ^ 3)⁻¹| = 1 - (r ^ 3)⁻¹ := by
      rw [one_pow, inv_one, abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [hd]
    have hrs : r - 1 ≤ |r - s| := by
      have := le_abs_self (r - s); linarith
    nlinarith [mul_nonneg hs (sub_nonneg.2 h2)]
  · rw [max_eq_right hr1, max_eq_right hs1]
    exact thp_scal_both hr1 hs1

theorem thpKf_norm_le (u : Pos) : ‖thpKf u‖ ≤ 1 := by
  unfold thpKf
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : 1 ≤ max 1 ‖u‖ := le_max_left _ _
  have h2 : ‖u‖ ≤ max 1 ‖u‖ := le_max_right _ _
  have h3 : 0 < (max 1 ‖u‖) ^ 3 := by positivity
  rw [inv_mul_le_iff₀ h3]
  have hm3 : max 1 ‖u‖ ≤ max 1 ‖u‖ ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith

theorem thpKf_lip (a b : Pos) : ‖thpKf a - thpKf b‖ ≤ 4 * ‖a - b‖ := by
  have hdec : thpKf a - thpKf b = ((max 1 ‖a‖) ^ 3)⁻¹ • (a - b) +
      (((max 1 ‖a‖) ^ 3)⁻¹ - ((max 1 ‖b‖) ^ 3)⁻¹) • b := by
    unfold thpKf; module
  have hA0 : 0 ≤ ((max 1 ‖a‖) ^ 3)⁻¹ := by positivity
  have hA1 : ((max 1 ‖a‖) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left _ _))
  have hsc := thp_scal (norm_nonneg a) (norm_nonneg b)
  have hrs : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
  rw [hdec]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hA0]
  have p1 : ((max 1 ‖a‖) ^ 3)⁻¹ * ‖a - b‖ ≤ ‖a - b‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hA1
  have p2 : |((max 1 ‖a‖) ^ 3)⁻¹ - ((max 1 ‖b‖) ^ 3)⁻¹| * ‖b‖ ≤ 3 * ‖a - b‖ := by
    nlinarith [hsc, hrs]
  linarith

/-- The Coulomb kernel minus `ω thpKf` is bounded by the Coulomb kernel on the unit ball around `x`. -/
theorem thp_kernel_split (ω : ℝ) (x y : Pos) :
    ‖coulombKernel ω (x - y) - ω • thpKf (x - y)‖ ≤
      ‖coulombKernel ω (x - y)‖ * (ball x 1).indicator (1 : Pos → ℝ) y := by
  have hmem : y ∈ ball x 1 ↔ ‖x - y‖ < 1 := by
    rw [mem_ball, dist_eq_norm, norm_sub_rev]
  by_cases hu : ‖x - y‖ < 1
  · rw [indicator_of_mem (hmem.2 hu), Pi.one_apply, mul_one]
    have hm : max 1 ‖x - y‖ = 1 := max_eq_left hu.le
    rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hpos
    · have h00 : x - y = 0 := norm_eq_zero.1 h0.symm
      simp [h00, coulombKernel, thpKf]
    · have ht : 1 ≤ (‖x - y‖ ^ 3)⁻¹ := by
        rw [← one_div, one_le_div (pow_pos hpos 3)]
        exact pow_le_one₀ hpos.le hu.le
      unfold coulombKernel thpKf
      rw [hm, one_pow, inv_one, one_smul, ← sub_smul, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [show ω * (‖x - y‖ ^ 3)⁻¹ - ω = ω * ((‖x - y‖ ^ 3)⁻¹ - 1) by ring, abs_mul, abs_mul,
        abs_of_nonneg (by linarith : (0:ℝ) ≤ (‖x - y‖ ^ 3)⁻¹ - 1),
        abs_of_nonneg (by linarith : (0:ℝ) ≤ (‖x - y‖ ^ 3)⁻¹)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg ω)
      linarith
  · have hnm : y ∉ ball x 1 := fun h => hu (hmem.1 h)
    rw [indicator_of_notMem hnm, mul_zero]
    have h1 : 1 ≤ ‖x - y‖ := not_lt.1 hu
    unfold coulombKernel thpKf
    rw [max_eq_right h1, smul_smul, sub_self, norm_zero]

/-- Change of variables for a measure-preserving equivalence `χ` with inverse `ψ`. -/
theorem thp_subst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {χ ψ : Phase → Phase}
    (hχ : MeasurePreserving χ volume volume)
    (hψ : MeasurePreserving ψ volume volume) (h1 : ∀ y, ψ (χ y) = y) (h2 : ∀ z, χ (ψ z) = z)
    (G : Phase → E) : ∫ z, G z = ∫ y, G (χ y) := by
  let e : Phase ≃ᵐ Phase :=
    { toFun := χ, invFun := ψ, left_inv := h1, right_inv := h2,
      measurable_toFun := hχ.measurable, measurable_invFun := hψ.measurable }
  have hχ' : MeasurePreserving e volume volume := hχ
  exact (hχ'.integral_comp' G).symm

/-- Phase integral of a density-weighted function (Fubini). -/
theorem thp_phase_density {F : Phase → ℝ} (hF : Integrable F) {g : Pos → Pos}
    (hgm : Measurable g) (hg1 : ∀ v, ‖g v‖ ≤ 1) :
    ∫ y, (∫ v, F (y, v)) • g y = ∫ z : Phase, F z • g z.1 := by
  have hint : Integrable (fun z : Phase => F z • g z.1) (volume.prod volume) := by
    refine Integrable.mono' hF.norm ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact hF.aestronglyMeasurable.smul (hgm.comp measurable_fst).aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs]
      calc |F z| * ‖g z.1‖ ≤ |F z| * 1 := mul_le_mul_of_nonneg_left (hg1 _) (abs_nonneg _)
        _ = ‖F z‖ := by rw [mul_one, Real.norm_eq_abs]
  calc ∫ y, (∫ v, F (y, v)) • g y = ∫ y, ∫ v, F (y, v) • g y := by
        congr 1; funext y; rw [integral_smul_const]
    _ = ∫ z, F z • g z.1 ∂(volume.prod volume) := (integral_prod _ hint).symm
    _ = ∫ z : Phase, F z • g z.1 := rfl

theorem thpKf_meas : Measurable thpKf := by
  unfold thpKf
  exact (((measurable_const.max measurable_norm).pow_const 3).inv).smul measurable_id

theorem thp_kernel_meas (ω : ℝ) : Measurable (fun u : Pos => coulombKernel ω u - ω • thpKf u) := by
  have h1 : Measurable (fun u : Pos => coulombKernel ω u) := by
    unfold coulombKernel
    exact (((measurable_norm.pow_const 3).inv.const_mul ω)).smul measurable_id
  exact h1.sub (thpKf_meas.const_smul ω)

theorem thp_vel_shift {c : ℝ} (hc : 0 < c) {p q : Pos} {d : ℝ} (hd : ‖p - q‖ ≤ d) :
    Real.exp (-(c * ‖p‖)) ≤ Real.exp (c * d) * Real.exp (-(c * ‖q‖)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : ‖q‖ - ‖p‖ ≤ d := by linarith [norm_sub_norm_le q p, norm_sub_rev q p]
  have := mul_le_mul_of_nonneg_left (show ‖q‖ - d ≤ ‖p‖ by linarith) hc.le
  linarith

theorem thp_tail_push {fin : Phase → ℝ} {A c : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (htail : ∀ z, fin z ≤ A * Real.exp (-(c * ‖z.2‖))) {ψ : Phase → Phase}
    (hd : ∀ z, ‖(ψ z).2 - z.2‖ ≤ 1) (z : Phase) :
    fin (ψ z) ≤ A * Real.exp c * Real.exp (-(c * ‖z.2‖)) := by
  refine (htail (ψ z)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  have := thp_vel_shift hc (p := (ψ z).2) (q := z.2) (d := 1) (hd z)
  rw [mul_one] at this
  exact this

/-- Pointwise difference of the datum along two nearby points (mean value on a unit ball). -/
theorem thp_fin_diff_pt {fin : Phase → ℝ} {B c : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hfd : Differentiable ℝ fin) (hgrad : ∀ z, ‖fderiv ℝ fin z‖ ≤ B * Real.exp (-(c * ‖z.2‖)))
    {a b z : Phase} (hab : ‖b - a‖ ≤ 1) (ha : ‖a.2 - z.2‖ ≤ 1) :
    ‖fin b - fin a‖ ≤ B * Real.exp (2 * c) * Real.exp (-(c * ‖z.2‖)) * ‖b - a‖ := by
  have hC : ∀ w ∈ closedBall a 1,
      ‖fderiv ℝ fin w‖ ≤ B * Real.exp (2 * c) * Real.exp (-(c * ‖z.2‖)) := by
    intro w hw
    have hwa : ‖w - a‖ ≤ 1 := by simpa [dist_eq_norm] using hw
    have h1 : ‖w.2 - a.2‖ ≤ 1 := by
      have := norm_snd_le (w - a)
      rw [Prod.snd_sub] at this
      linarith
    have h2 : ‖w.2 - z.2‖ ≤ 2 := by
      have e : w.2 - z.2 = (w.2 - a.2) + (a.2 - z.2) := by abel
      rw [e]
      have := norm_add_le (w.2 - a.2) (a.2 - z.2)
      linarith
    have h3 := thp_vel_shift hc (p := w.2) (q := z.2) (d := 2) h2
    calc ‖fderiv ℝ fin w‖ ≤ B * Real.exp (-(c * ‖w.2‖)) := hgrad w
      _ ≤ B * (Real.exp (c * 2) * Real.exp (-(c * ‖z.2‖))) := mul_le_mul_of_nonneg_left h3 hB
      _ = B * Real.exp (2 * c) * Real.exp (-(c * ‖z.2‖)) := by rw [mul_comm c 2]; ring
  exact (convex_closedBall a 1).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hfd w) hC (mem_closedBall_self zero_le_one)
    (mem_closedBall.2 (by rw [dist_eq_norm]; exact hab))

/-- Density facts for a push-forward of the datum (Fubini and the tail of the slices). -/
theorem thp_density_facts {c K : ℝ} (hc : 0 < c) {F : Phase → ℝ} (hF : Integrable F)
    (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (hFt : ∀ z, F z ≤ K * Real.exp (-(c * ‖z.2‖))) :
    Integrable (fun y => ∫ v, F (y, v)) ∧
      (∀ y, ∫ v, F (y, v) ≤ K * ∫ v : Pos, Real.exp (-(c * ‖v‖))) ∧
      (∀ y, 0 ≤ ∫ v, F (y, v)) ∧ ∫ y, ∫ v, F (y, v) = ∫ z, F z := by
  have hsl : ∀ y, Integrable (fun v : Pos => F (y, v)) := by
    intro y
    refine Integrable.mono' ((integrable_exp_neg_const_mul_norm hc).const_mul K) ?_
      (Filter.Eventually.of_forall fun v => ?_)
    · exact (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hF0 _)]
      exact hFt _
  have hK : 0 ≤ K := by
    have h1 := hF0 0
    have h2 := hFt 0
    have h3 := Real.exp_pos (-(c * ‖(0 : Phase).2‖))
    exact (mul_nonneg_iff_of_pos_right h3).1 (h1.trans h2)
  have hpt : ∀ y, ∫ v, F (y, v) ≤ K * ∫ v : Pos, Real.exp (-(c * ‖v‖)) := fun y => by
    rw [← integral_const_mul]
    exact integral_mono (hsl y) ((integrable_exp_neg_const_mul_norm hc).const_mul K)
      (fun v => hFt _)
  refine ⟨hF.integral_prod_left, hpt, fun y => integral_nonneg fun v => hF0 _, ?_⟩
  exact (integral_prod F hF).symm

/-- Lemma T2c (field difference): for two measure-preserving pairs of maps `ψᵢ, χᵢ` (`χᵢ = ψᵢ⁻¹`)
with `‖ψ₁ - ψ₂‖∞ ≤ η`, `‖χ₁ - χ₂‖∞ ≤ η` and velocity displacement `≤ 1`, the self-consistent
fields of `fin ∘ ψᵢ` differ by `Λ η`, uniformly in `x`, with no `L¹` bound on `ρ₁ - ρ₂`. -/
theorem thp_field_sub {ω c A B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (fin : Phase → ℝ) (ψ₁ ψ₂ χ₁ χ₂ : Phase → Phase) (η : ℝ),
      (∀ z, 0 ≤ fin z) → (∀ z, fin z ≤ A * Real.exp (-(c * ‖z.2‖))) → Differentiable ℝ fin →
      (∀ z, ‖fderiv ℝ fin z‖ ≤ B * Real.exp (-(c * ‖z.2‖))) → Integrable fin → ∫ z, fin z = 1 →
      MeasurePreserving ψ₁ volume volume → MeasurePreserving ψ₂ volume volume →
      MeasurePreserving χ₁ volume volume → MeasurePreserving χ₂ volume volume →
      (∀ y, ψ₁ (χ₁ y) = y) → (∀ z, χ₁ (ψ₁ z) = z) →
      (∀ y, ψ₂ (χ₂ y) = y) → (∀ z, χ₂ (ψ₂ z) = z) →
      (∀ z, ‖(ψ₁ z).2 - z.2‖ ≤ 1) → (∀ z, ‖(ψ₂ z).2 - z.2‖ ≤ 1) →
      0 ≤ η → η ≤ 1 → (∀ z, ‖ψ₁ z - ψ₂ z‖ ≤ η) → (∀ y, ‖χ₁ y - χ₂ y‖ ≤ η) → ∀ x : Pos,
      ‖kernelConv ω (fun y => ∫ v, fin (ψ₁ (y, v))) x -
        kernelConv ω (fun y => ∫ v, fin (ψ₂ (y, v))) x‖ ≤ Λ * η := by
  have hW : Integrable (fun v : Pos => Real.exp (-(c * ‖v‖))) :=
    integrable_exp_neg_const_mul_norm hc
  have hW0 : 0 ≤ ∫ v : Pos, Real.exp (-(c * ‖v‖)) := integral_nonneg fun v => (Real.exp_pos _).le
  refine ⟨4 * Real.pi * |ω| * (B * Real.exp (2 * c) * ∫ v : Pos, Real.exp (-(c * ‖v‖))) +
    4 * |ω|, ?_, ?_⟩
  · have h1 : 0 ≤ B * Real.exp (2 * c) * ∫ v : Pos, Real.exp (-(c * ‖v‖)) :=
      mul_nonneg (mul_nonneg hB (Real.exp_pos _).le) hW0
    have h2 : 0 ≤ 4 * Real.pi * |ω| * (B * Real.exp (2 * c) * ∫ v : Pos, Real.exp (-(c * ‖v‖))) :=
      mul_nonneg (by positivity) h1
    linarith [abs_nonneg ω]
  intro fin ψ₁ ψ₂ χ₁ χ₂ η hfin0 htail hfd hgrad hint hmass hψ1 hψ2 hχ1 hχ2 hψχ1 hχψ1 hψχ2 hχψ2
    hd1 hd2 hη0 hη1 hψη hχη x
  have hA : 0 ≤ A := by
    have h1 := hfin0 0
    have h2 := htail 0
    have h3 := Real.exp_pos (-(c * ‖(0 : Phase).2‖))
    exact (mul_nonneg_iff_of_pos_right h3).1 (h1.trans h2)
  set W := ∫ v : Pos, Real.exp (-(c * ‖v‖)) with hWdef
  have hfc : Continuous fin := hfd.continuous
  have tl1 : ∀ z, fin (ψ₁ z) ≤ A * Real.exp c * Real.exp (-(c * ‖z.2‖)) :=
    thp_tail_push hc hA htail hd1
  have tl2 : ∀ z, fin (ψ₂ z) ≤ A * Real.exp c * Real.exp (-(c * ‖z.2‖)) :=
    thp_tail_push hc hA htail hd2
  have hF1 : Integrable (fun z => fin (ψ₁ z)) := hψ1.integrable_comp_of_integrable hint
  have hF2 : Integrable (fun z => fin (ψ₂ z)) := hψ2.integrable_comp_of_integrable hint
  have hF1m : Measurable (fun z => fin (ψ₁ z)) := hfc.measurable.comp hψ1.measurable
  have hF2m : Measurable (fun z => fin (ψ₂ z)) := hfc.measurable.comp hψ2.measurable
  have hmass1 : ∫ z, fin (ψ₁ z) = 1 := by
    rw [← hmass]; exact (thp_subst hψ1 hχ1 hχψ1 hψχ1 fin).symm
  obtain ⟨hρ1i, hρ1b, hρ1p, hρ1e⟩ := thp_density_facts hc hF1 hF1m (fun z => (hfin0 _))
    (fun z => tl1 z)
  obtain ⟨hρ2i, hρ2b, hρ2p, hρ2e⟩ := thp_density_facts hc hF2 hF2m (fun z => (hfin0 _))
    (fun z => tl2 z)
  set ρ₁ : Pos → ℝ := fun y => ∫ v, fin (ψ₁ (y, v)) with hρ1
  set ρ₂ : Pos → ℝ := fun y => ∫ v, fin (ψ₂ (y, v)) with hρ2
  have hR1 : ∀ y, |ρ₁ y| ≤ A * Real.exp c * W := fun y => by
    rw [abs_of_nonneg (hρ1p y)]; exact hρ1b y
  have hR2 : ∀ y, |ρ₂ y| ≤ A * Real.exp c * W := fun y => by
    rw [abs_of_nonneg (hρ2p y)]; exact hρ2b y
  have hm1 : Integrable ρ₁ := hρ1i
  have hm2 : Integrable ρ₂ := hρ2i
  -- the kernel difference as an integral over `y`
  have hE : kernelConv ω ρ₁ x - kernelConv ω ρ₂ x =
      ∫ y, (ρ₁ y - ρ₂ y) • coulombKernel ω (x - y) := by
    unfold kernelConv
    rw [← integral_sub (integrable_kernelConv_integrand ω hm1 hR1 x)
      (integrable_kernelConv_integrand ω hm2 hR2 x)]
    congr 1; funext y; rw [sub_smul]
  rw [hE]
  have hsl1 : ∀ y, Integrable (fun v : Pos => fin (ψ₁ (y, v))) := fun y =>
    Integrable.mono' ((integrable_exp_neg_const_mul_norm hc).const_mul (A * Real.exp c))
      (hF1m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfin0 _)]; exact tl1 (y, v))
  have hsl2 : ∀ y, Integrable (fun v : Pos => fin (ψ₂ (y, v))) := fun y =>
    Integrable.mono' ((integrable_exp_neg_const_mul_norm hc).const_mul (A * Real.exp c))
      (hF2m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfin0 _)]; exact tl2 (y, v))
  have hΔint : Integrable (fun y => ρ₁ y - ρ₂ y) := hm1.sub hm2
  -- pointwise density difference: `|ρ₁ - ρ₂| ≤ B e^{2c} W η`
  have hΔpt : ∀ y, ‖ρ₁ y - ρ₂ y‖ ≤ B * Real.exp (2 * c) * W * η := by
    intro y
    have hsub : ρ₁ y - ρ₂ y = ∫ v, (fin (ψ₁ (y, v)) - fin (ψ₂ (y, v))) :=
      (integral_sub (hsl1 y) (hsl2 y)).symm
    rw [hsub]
    have hbd : ∀ v : Pos, ‖fin (ψ₁ (y, v)) - fin (ψ₂ (y, v))‖ ≤
        (B * Real.exp (2 * c) * η) * Real.exp (-(c * ‖v‖)) := by
      intro v
      have hd := thp_fin_diff_pt hc hB hfd hgrad (a := ψ₁ (y, v)) (b := ψ₂ (y, v))
        (z := (y, v)) (by rw [norm_sub_rev]; exact (hψη _).trans hη1) (hd1 (y, v))
      rw [norm_sub_rev]
      calc ‖fin (ψ₂ (y, v)) - fin (ψ₁ (y, v))‖
          ≤ B * Real.exp (2 * c) * Real.exp (-(c * ‖(y, v).2‖)) * ‖ψ₂ (y, v) - ψ₁ (y, v)‖ := hd
        _ ≤ B * Real.exp (2 * c) * Real.exp (-(c * ‖(y, v).2‖)) * η :=
            mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hψη _)
              (mul_nonneg (mul_nonneg hB (Real.exp_pos _).le) (Real.exp_pos _).le)
        _ = (B * Real.exp (2 * c) * η) * Real.exp (-(c * ‖v‖)) := by ring
    have hint2 := norm_integral_le_of_norm_le
      ((integrable_exp_neg_const_mul_norm hc).const_mul (B * Real.exp (2 * c) * η))
      (Filter.Eventually.of_forall hbd)
    rw [integral_const_mul] at hint2
    calc ‖∫ v, (fin (ψ₁ (y, v)) - fin (ψ₂ (y, v)))‖ ≤ B * Real.exp (2 * c) * η * W := hint2
      _ = B * Real.exp (2 * c) * W * η := by ring
  -- near part: the Coulomb kernel minus `ω thpKf`, supported in the unit ball
  have hnearpt : ∀ y, ‖(ρ₁ y - ρ₂ y) • (coulombKernel ω (x - y) - ω • thpKf (x - y))‖ ≤
      (B * Real.exp (2 * c) * W * η) *
        (‖coulombKernel ω (x - y)‖ * (ball x 1).indicator (1 : Pos → ℝ) y) := fun y => by
    rw [norm_smul]
    exact mul_le_mul (hΔpt y) (thp_kernel_split ω x y) (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg hB (Real.exp_pos _).le) hW0) hη0)
  have hnear_int : Integrable (fun y => (ρ₁ y - ρ₂ y) •
      (coulombKernel ω (x - y) - ω • thpKf (x - y))) := by
    refine Integrable.mono' ((aux_near_int ω one_pos x).const_mul (B * Real.exp (2 * c) * W * η))
      ?_ (Filter.Eventually.of_forall hnearpt)
    exact hΔint.aestronglyMeasurable.smul
      ((thp_kernel_meas ω).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hnear : ‖∫ y, (ρ₁ y - ρ₂ y) • (coulombKernel ω (x - y) - ω • thpKf (x - y))‖ ≤
      B * Real.exp (2 * c) * W * η * (4 * Real.pi * |ω|) := by
    refine (norm_integral_le_of_norm_le
      ((aux_near_int ω one_pos x).const_mul (B * Real.exp (2 * c) * W * η))
      (Filter.Eventually.of_forall hnearpt)).trans ?_
    rw [integral_const_mul, aux_near_integral ω one_pos x, mul_one]
  -- far part: change of variables `z = χᵢ y` in the Fubini identity
  have hKfm : Measurable (fun y : Pos => thpKf (x - y)) :=
    thpKf_meas.comp (measurable_const.sub measurable_id)
  have hKf1 : ∀ y : Pos, ‖thpKf (x - y)‖ ≤ 1 := fun y => thpKf_norm_le _
  have hρKf1 : Integrable (fun y => ρ₁ y • thpKf (x - y)) :=
    Integrable.mono' hm1.norm (hm1.aestronglyMeasurable.smul hKfm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (hKf1 y))
  have hρKf2 : Integrable (fun y => ρ₂ y • thpKf (x - y)) :=
    Integrable.mono' hm2.norm (hm2.aestronglyMeasurable.smul hKfm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (hKf1 y))
  have hgKf : ∀ (χ : Phase → Phase), MeasurePreserving χ volume volume → Measurable χ →
      Integrable (fun y => fin y • thpKf (x - (χ y).1)) := fun χ _ hχm =>
    Integrable.mono' hint.norm
      (hint.aestronglyMeasurable.smul
        (thpKf_meas.comp (measurable_const.sub (measurable_fst.comp hχm))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (thpKf_norm_le _))
  have hQ1 : ∫ y, ρ₁ y • thpKf (x - y) = ∫ y, fin y • thpKf (x - (χ₁ y).1) := by
    refine (thp_phase_density (F := fun z => fin (ψ₁ z)) hF1 hKfm
      (fun v => hKf1 v)).trans ?_
    refine (thp_subst hχ1 hψ1 hψχ1 hχψ1 (fun z => fin (ψ₁ z) • thpKf (x - z.1))).trans ?_
    congr 1; funext y; simp only [hψχ1]
  have hQ2 : ∫ y, ρ₂ y • thpKf (x - y) = ∫ y, fin y • thpKf (x - (χ₂ y).1) := by
    refine (thp_phase_density (F := fun z => fin (ψ₂ z)) hF2 hKfm
      (fun v => hKf1 v)).trans ?_
    refine (thp_subst hχ2 hψ2 hψχ2 hχψ2 (fun z => fin (ψ₂ z) • thpKf (x - z.1))).trans ?_
    congr 1; funext y; simp only [hψχ2]
  have hQdiff : ‖(∫ y, ρ₁ y • thpKf (x - y)) - ∫ y, ρ₂ y • thpKf (x - y)‖ ≤ 4 * η := by
    refine le_trans (le_of_eq (congrArg norm ((congrArg₂ (· - ·) hQ1 hQ2).trans
      (integral_sub (hgKf χ₁ hχ1 hχ1.measurable) (hgKf χ₂ hχ2 hχ2.measurable)).symm))) ?_
    refine (norm_integral_le_of_norm_le ((hint.const_mul (4 * η)))
      (Filter.Eventually.of_forall fun y => ?_)).trans ?_
    · rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hfin0 y)]
      have hl := thpKf_lip (x - (χ₁ y).1) (x - (χ₂ y).1)
      have hn : ‖(x - (χ₁ y).1) - (x - (χ₂ y).1)‖ ≤ η := by
        have e : (x - (χ₁ y).1) - (x - (χ₂ y).1) = ((χ₂ y) - (χ₁ y)).1 := by
          rw [Prod.fst_sub]; abel
        rw [e]
        exact (norm_fst_le _).trans (by rw [norm_sub_rev]; exact hχη y)
      calc fin y * ‖thpKf (x - (χ₁ y).1) - thpKf (x - (χ₂ y).1)‖
          ≤ fin y * (4 * η) := mul_le_mul_of_nonneg_left (hl.trans (by linarith)) (hfin0 y)
        _ = 4 * η * fin y := by ring
    · rw [integral_const_mul, hmass, mul_one]
  have hfar : ∫ y, (ρ₁ y - ρ₂ y) • thpKf (x - y) =
      (∫ y, ρ₁ y • thpKf (x - y)) - ∫ y, ρ₂ y • thpKf (x - y) := by
    calc ∫ y, (ρ₁ y - ρ₂ y) • thpKf (x - y)
        = ∫ y, (ρ₁ y • thpKf (x - y) - ρ₂ y • thpKf (x - y)) := by
          congr 1; funext y; rw [sub_smul]
      _ = _ := integral_sub hρKf1 hρKf2
  have hJ : ‖∫ y, (ρ₁ y - ρ₂ y) • thpKf (x - y)‖ ≤ 4 * η := by
    rw [hfar]; exact hQdiff
  have hΔKf : Integrable (fun y => (ρ₁ y - ρ₂ y) • thpKf (x - y)) :=
    Integrable.mono' hΔint.norm (hΔint.aestronglyMeasurable.smul hKfm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (hKf1 y))
  have hsplit : ∫ y, (ρ₁ y - ρ₂ y) • coulombKernel ω (x - y) =
      (∫ y, (ρ₁ y - ρ₂ y) • (coulombKernel ω (x - y) - ω • thpKf (x - y))) +
        ω • ∫ y, (ρ₁ y - ρ₂ y) • thpKf (x - y) := by
    have e1 : (fun y => (ρ₁ y - ρ₂ y) • coulombKernel ω (x - y)) = fun y =>
        (ρ₁ y - ρ₂ y) • (coulombKernel ω (x - y) - ω • thpKf (x - y)) +
          ω • ((ρ₁ y - ρ₂ y) • thpKf (x - y)) := by
      funext y; rw [smul_sub, smul_comm (ρ₁ y - ρ₂ y) ω, sub_add_cancel]
    rw [e1]
    refine (integral_add hnear_int (Integrable.smul ω hΔKf)).trans ?_
    congr 1
    exact integral_smul ω _
  rw [hsplit]
  calc _ ≤ ‖∫ y, (ρ₁ y - ρ₂ y) • (coulombKernel ω (x - y) - ω • thpKf (x - y))‖ +
        ‖ω • ∫ y, (ρ₁ y - ρ₂ y) • thpKf (x - y)‖ := norm_add_le _ _
    _ = ‖∫ y, (ρ₁ y - ρ₂ y) • (coulombKernel ω (x - y) - ω • thpKf (x - y))‖ +
        |ω| * ‖∫ y, (ρ₁ y - ρ₂ y) • thpKf (x - y)‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ B * Real.exp (2 * c) * W * η * (4 * Real.pi * |ω|) + |ω| * (4 * η) :=
        add_le_add hnear (mul_le_mul_of_nonneg_left hJ (abs_nonneg ω))
    _ = (4 * Real.pi * |ω| * (B * Real.exp (2 * c) * W) + 4 * |ω|) * η := by ring

end CoulombCutoff.Thp
