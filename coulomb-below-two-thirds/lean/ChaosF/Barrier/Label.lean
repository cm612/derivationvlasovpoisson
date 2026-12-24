module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs

/-! # Section 13, B3: the single-label terms

`labelBounds_chaos`, `labelBounds_thermal` (the two bounds of `LabelBounds`) and `likelihood_eq_sum_of`
(`likelihood_eq_sum` with the two clauses of `flow_general` it needs as explicit hypotheses).  Helpers prefixed `bl_`.

The chain rule: along a path `z` with `ż = (v, F)`, `d/du log f_u(z_u) = (F - E) · ∇_v log f = -⟪score, F - E⟫`,
using the equation `fderiv f (1, (v, E)) = 0` of `ChaosData` (material derivative zero) and `score = -∇_v log f`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal Topology ContDiff

/-- The slice `y ↦ f t (x, y)` is differentiable at `v`, with derivative `(0, (0, ·))` of the joint map. -/
lemma bl_slice_hasFDerivAt {T pad : ℝ} (f : ℝ → Phase → ℝ)
    (hsm : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)))
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (x v : Pos) :
    HasFDerivAt (fun y : Pos => f t (x, y))
      ((fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, (x, v))).comp
        ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)))) v := by
  have hU : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hmem : (t, (x, v)) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) := ⟨ht, mem_univ _⟩
  have hΦ : HasFDerivAt (fun p : ℝ × Phase => f p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, (x, v))) (t, (x, v)) :=
    ((hsm.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
  have hq : HasFDerivAt (fun y : Pos => ((t, (x, y)) : ℝ × Phase))
      ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) v :=
    (hasFDerivAt_const t v).prodMk ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
  exact hΦ.comp v hq

/-- The key identity: the `(0,(0,w))`-derivative of the joint density, divided by the density, is `-⟪score, w⟫`. -/
lemma bl_key {T pad : ℝ} (f : ℝ → Phase → ℝ)
    (hsm : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)))
    (hpos : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, 0 < f t z)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) (w : Pos) :
    fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (0, (0, w)) / f t z = -inner ℝ (score f t z) w := by
  have hne : f t z ≠ 0 := (hpos t ht z).ne'
  have hlog := (bl_slice_hasFDerivAt f hsm ht z.1 z.2).log hne
  have h1 : fderiv ℝ (fun y : Pos => Real.log (f t (z.1, y))) z.2 w =
      (f t z)⁻¹ * fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (0, (0, w)) := by
    rw [hlog.fderiv]
    simp [ContinuousLinearMap.comp_apply]
  have h2 : fderiv ℝ (fun y : Pos => Real.log (f t (z.1, y))) z.2 w = -inner ℝ (score f t z) w := by
    rw [show score f t z = -gradient (fun y : Pos => Real.log (f t (z.1, y))) z.2 from rfl,
      inner_neg_left, neg_neg, gradient, InnerProductSpace.toDual_symm_apply]
  rw [div_eq_inv_mul, ← h1, h2]

/-- The chain rule along a path: `d/du log f_u(z_u) = -⟪score, F - E⟫` (the material derivative of `f` vanishes). -/
lemma bl_path_deriv {T pad : ℝ} (f : ℝ → Phase → ℝ)
    (hsm : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)))
    (hpos : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, 0 < f t z)
    (heq : ∀ t ∈ paddedWindow T pad, ∀ z : Phase,
      fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (1, (z.2, E f t z.1)) = 0)
    {u : ℝ} (hu : u ∈ paddedWindow T pad) (z : ℝ → Phase) (F : Pos)
    (hz : HasDerivAt z ((z u).2, F) u) :
    HasDerivAt (fun s => Real.log (f s (z s))) (-inner ℝ (score f u (z u)) (F - E f u (z u).1)) u := by
  have hU : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hmem : (u, z u) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) := ⟨hu, mem_univ _⟩
  have hΦ : HasFDerivAt (fun p : ℝ × Phase => f p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (u, z u)) (u, z u) :=
    ((hsm.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
  have hp : HasDerivAt (fun s : ℝ => (s, z s)) ((1 : ℝ), ((z u).2, F)) u :=
    (hasDerivAt_id' u).prodMk hz
  have hcomp := hΦ.comp_hasDerivAt u hp
  have hne : f u (z u) ≠ 0 := (hpos u hu (z u)).ne'
  have hlog := hcomp.log hne
  -- numerator splits into the vanishing material part and the `(0,(0,F - E))` part
  have hsplit : ((1 : ℝ), ((z u).2, F)) = ((1 : ℝ), ((z u).2, E f u (z u).1)) + ((0 : ℝ), ((0 : Pos), F - E f u (z u).1)) := by
    ext <;> simp
  have hnum : fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (u, z u) ((1 : ℝ), ((z u).2, F)) =
      fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (u, z u) (0, (0, F - E f u (z u).1)) := by
    rw [hsplit, map_add, heq u hu (z u), zero_add]
  have hkey := bl_key f hsm hpos hu (z u) (F - E f u (z u).1)
  have hval : -inner ℝ (score f u (z u)) (F - E f u (z u).1) =
      fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (u, z u) ((1 : ℝ), ((z u).2, F)) / f u (z u) := by
    rw [hnum, hkey]
  rw [hval]
  exact hlog

/-- Comparison: if `|g' u| ≤ K (1 + G u)` on `[0,t]`, then `|g t - g 0| ≤ K (t + ∫_0^t G)`. -/
lemma bl_integral_bound (g g' G : ℝ → ℝ) (hG : Continuous G) {K t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hd : ∀ u ∈ Icc (0:ℝ) t, HasDerivAt g (g' u) u) (hb : ∀ u ∈ Icc (0:ℝ) t, |g' u| ≤ K * (1 + G u)) :
    |g t - g 0| ≤ K * (t + ∫ u in (0:ℝ)..t, G u) := by
  set H : ℝ → ℝ := fun u => K * (u + ∫ x in (0:ℝ)..u, G x) with hHdef
  have hH : ∀ u, HasDerivAt H (K * (1 + G u)) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => ∫ y in (0:ℝ)..x, G y) (G u) u :=
      (integral_hasStrictDerivAt_right (hG.intervalIntegrable 0 u) (hG.stronglyMeasurableAtFilter _ _) hG.continuousAt).hasDerivAt
    have h2 := ((hasDerivAt_id' u).add h1).const_mul K
    convert h2 using 1
  have hup : ∀ u ∈ Icc (0:ℝ) t, g u - g 0 ≤ H u := by
    intro u hu
    have key := image_le_of_deriv_right_le_deriv_boundary (f := fun x => g x - g 0) (f' := g')
      (a := 0) (b := t) (B := H) (B' := fun x => K * (1 + G x))
      (fun x hx => ((hd x hx).continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun x hx => ((hd x (Ico_subset_Icc_self hx)).sub_const (g 0)).hasDerivWithinAt)
      (by simp [hHdef])
      (fun x _ => (hH x).continuousAt.continuousWithinAt)
      (fun x _ => (hH x).hasDerivWithinAt)
      (fun x hx => le_trans (le_abs_self _) (hb x (Ico_subset_Icc_self hx)))
    exact key hu
  have hlo : ∀ u ∈ Icc (0:ℝ) t, -(g u - g 0) ≤ H u := by
    intro u hu
    have key := image_le_of_deriv_right_le_deriv_boundary (f := fun x => -(g x - g 0)) (f' := fun x => -g' x)
      (a := 0) (b := t) (B := H) (B' := fun x => K * (1 + G x))
      (fun x hx => (((hd x hx).continuousAt.sub continuousAt_const).neg).continuousWithinAt)
      (fun x hx => (((hd x (Ico_subset_Icc_self hx)).sub_const (g 0)).neg).hasDerivWithinAt)
      (by simp [hHdef])
      (fun x _ => (hH x).continuousAt.continuousWithinAt)
      (fun x _ => (hH x).hasDerivWithinAt)
      (fun x hx => le_trans (neg_le_abs _) (hb x (Ico_subset_Icc_self hx)))
    exact key hu
  have h1 := hup t ⟨ht, le_rfl⟩
  have h2 := hlo t ⟨ht, le_rfl⟩
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- The upper bound along a path, with the score bounded by `A` and the field by `CE`. -/
lemma bl_upper_path {T pad : ℝ} (f : ℝ → Phase → ℝ)
    (hsm : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)))
    (hpos : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, 0 < f t z)
    (heq : ∀ t ∈ paddedWindow T pad, ∀ z : Phase,
      fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (1, (z.2, E f t z.1)) = 0)
    (hpad : 0 < pad) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (CE A : ℝ) (hCE : 0 ≤ CE) (hA : 0 ≤ A)
    (hEb : ∀ u ∈ paddedWindow T pad, ∀ z : Phase, ‖E f u z.1‖ ≤ CE)
    (z : ℝ → Phase) (F : ℝ → Pos) (hF : Continuous F)
    (hz : ∀ u ∈ Icc (0:ℝ) t, HasDerivAt z ((z u).2, F u) u)
    (hsc : ∀ u ∈ Icc (0:ℝ) t, ‖score f u (z u)‖ ≤ A) :
    |Real.log (f 0 (z 0)) - Real.log (f t (z t))| ≤ A * (1 + CE) * (t + ∫ u in (0:ℝ)..t, ‖F u‖) := by
  have hwin : ∀ u ∈ Icc (0:ℝ) t, u ∈ paddedWindow T pad := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hd : ∀ u ∈ Icc (0:ℝ) t, HasDerivAt (fun s => Real.log (f s (z s)))
      (-inner ℝ (score f u (z u)) (F u - E f u (z u).1)) u :=
    fun u hu => bl_path_deriv f hsm hpos heq (hwin u hu) z (F u) (hz u hu)
  have hb : ∀ u ∈ Icc (0:ℝ) t, |-inner ℝ (score f u (z u)) (F u - E f u (z u).1)| ≤
      A * (1 + CE) * (1 + ‖F u‖) := by
    intro u hu
    rw [abs_neg]
    have h1 := abs_real_inner_le_norm (score f u (z u)) (F u - E f u (z u).1)
    have h2 : ‖F u - E f u (z u).1‖ ≤ ‖F u‖ + CE :=
      (norm_sub_le _ _).trans (by linarith [hEb u (hwin u hu) (z u)])
    have h4 : ‖score f u (z u)‖ * ‖F u - E f u (z u).1‖ ≤ A * (‖F u‖ + CE) :=
      mul_le_mul (hsc u hu) h2 (norm_nonneg _) hA
    have h5 : A * (‖F u‖ + CE) ≤ A * (1 + CE) * (1 + ‖F u‖) := by
      nlinarith [mul_nonneg hA (mul_nonneg hCE (norm_nonneg (F u))), mul_nonneg hA (norm_nonneg (F u))]
    linarith
  have hint := bl_integral_bound (fun s => Real.log (f s (z s)))
    (fun u => -inner ℝ (score f u (z u)) (F u - E f u (z u).1))
    (fun u => ‖F u‖) hF.norm (K := A * (1 + CE)) (mul_nonneg hA (by linarith)) ht hd hb
  rw [abs_sub_comm]
  exact hint

/-- The lower bound of `log f_0` on the launch set `|x| ≤ 8`, `|v| ≤ 1`. -/
lemma bl_f0_lower {T pad : ℝ} (f : ℝ → Phase → ℝ)
    (hsm : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)))
    (hpos : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, 0 < f t z) (hT : 0 < T) (hpad : 0 < pad) :
    ∃ M : ℝ, ∀ z₀ : Phase, ‖z₀.1‖ ≤ 8 → ‖z₀.2‖ ≤ 1 → M ≤ Real.log (f 0 z₀) := by
  have h0 : (0:ℝ) ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn (fun z : Phase => f 0 z) univ :=
    hsm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z _ => ⟨h0, mem_univ z⟩)
  have hlogc : ContinuousOn (fun z : Phase => Real.log (f 0 z))
      (Metric.closedBall (0:Pos) 8 ×ˢ Metric.closedBall (0:Pos) 1) :=
    (hcont.mono (subset_univ _)).log (fun z _ => (hpos 0 h0 z).ne')
  have hK : IsCompact (Metric.closedBall (0:Pos) 8 ×ˢ Metric.closedBall (0:Pos) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨zs, _, hmin⟩ := hK.exists_isMinOn ⟨(0, 0), by simp⟩ hlogc
  refine ⟨Real.log (f 0 zs), fun z₀ h1 h2 => ?_⟩
  have hmem : z₀ ∈ Metric.closedBall (0:Pos) 8 ×ˢ Metric.closedBall (0:Pos) 1 :=
    mem_prod.mpr ⟨mem_closedBall_zero_iff.mpr h1, mem_closedBall_zero_iff.mpr h2⟩
  exact isMinOn_iff.mp hmin z₀ hmem

/-- `∂_v log f` along a line through `x`, the field of `score`. -/
lemma bl_dlog (f : ℝ → Phase → ℝ) (t : ℝ) (x v w : Pos) :
    fderiv ℝ (fun y : Pos => Real.log (f t (x, y))) v w = -inner ℝ (score f t (x, v)) w := by
  rw [show score f t (x, v) = -gradient (fun y : Pos => Real.log (f t (x, y))) v from rfl,
    inner_neg_left, neg_neg, gradient, InnerProductSpace.toDual_symm_apply]

/-- Derivative of the line `s ↦ log f_t(x, s v)`. -/
lemma bl_line_hasDerivAt {T pad : ℝ} (f : ℝ → Phase → ℝ)
    (hsm : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)))
    (hpos : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, 0 < f t z)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (x v : Pos) (s : ℝ) :
    HasDerivAt (fun s : ℝ => Real.log (f t (x, s • v))) (-inner ℝ (score f t (x, s • v)) v) s := by
  have hlog := (bl_slice_hasFDerivAt f hsm ht x (s • v)).log (hpos t ht (x, s • v)).ne'
  have hline : HasDerivAt (fun s : ℝ => s • v) v s := by
    simpa using (hasDerivAt_id' s).smul_const v
  have hc := hlog.comp_hasDerivAt s hline
  convert hc using 1
  all_goals first
    | rfl
    | (rw [← hlog.fderiv]; exact (bl_dlog f t x (s • v) v).symm)

/-- Density bound: `f_t(z) ≤ C₀ exp(-c₀ (|x| + |v|))`. -/
lemma bl_dens_le {T pad C₀ c₀ : ℝ} (f : ℝ → Phase → ℝ)
    (hdd : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 3 →
      ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C₀ * Real.exp (-c₀ * (‖z.1‖ + ‖z.2‖)))
    (hpos : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, 0 < f t z) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    f t z ≤ C₀ * Real.exp (-c₀ * (‖z.1‖ + ‖z.2‖)) := by
  have h := hdd t ht z 0 (Nat.zero_le _)
  rwa [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hpos t ht z).le] at h

/-- The log of the density: `log f_t(z) ≤ log C₀ - c₀ |v|` (decay in `v` at rate `c₀`). -/
lemma bl_log_dens_le {T pad C₀ c₀ : ℝ} (f : ℝ → Phase → ℝ) (hC : 0 < C₀) (hc : 0 < c₀)
    (hdd : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 3 →
      ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C₀ * Real.exp (-c₀ * (‖z.1‖ + ‖z.2‖)))
    (hpos : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, 0 < f t z) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    Real.log (f t z) ≤ Real.log C₀ - c₀ * ‖z.2‖ := by
  have hd := bl_dens_le f hdd hpos ht z
  have hexp : Real.exp (-c₀ * (‖z.1‖ + ‖z.2‖)) ≤ Real.exp (-c₀ * ‖z.2‖) :=
    Real.exp_le_exp.mpr (by nlinarith [norm_nonneg z.1])
  have hd2 : f t z ≤ C₀ * Real.exp (-c₀ * ‖z.2‖) :=
    hd.trans (mul_le_mul_of_nonneg_left hexp hC.le)
  calc Real.log (f t z) ≤ Real.log (C₀ * Real.exp (-c₀ * ‖z.2‖)) :=
        Real.log_le_log (hpos t ht z) hd2
    _ = Real.log C₀ + (-c₀ * ‖z.2‖) := by
        rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    _ = Real.log C₀ - c₀ * ‖z.2‖ := by ring

/-- The thermal log bound along the line: `log f_t(x,v) ≤ log C₀ + C₀²/γ - (γ/4)|v|²`. -/
lemma bl_thermal_log_upper {T pad : ℝ} (f : ℝ → Phase → ℝ)
    (hsm : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)))
    (hpos : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, 0 < f t z)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) {γ C₀ : ℝ} (hγ : 0 < γ) (hC : 0 < C₀)
    (x v : Pos) (hdens : f t (x, 0) ≤ C₀)
    (hsc : ∀ s ∈ Icc (0:ℝ) 1, ‖score f t (x, s • v) - γ • (s • v)‖ ≤ C₀) :
    Real.log (f t (x, v)) ≤ Real.log C₀ + C₀ ^ 2 / γ - γ / 4 * ‖v‖ ^ 2 := by
  set q : ℝ → ℝ := fun s => Real.log (f t (x, s • v)) with hqdef
  have hq : ∀ s, HasDerivAt q (-inner ℝ (score f t (x, s • v)) v) s := fun s =>
    bl_line_hasDerivAt f hsm hpos ht x v s
  have hcont : ContinuousOn q (Icc 0 1) := fun s _ => (hq s).continuousAt.continuousWithinAt
  have hBd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => q 0 + (-γ * ‖v‖ ^ 2 / 2 * s ^ 2 + C₀ * ‖v‖ * s))
      (-γ * ‖v‖ ^ 2 * s + C₀ * ‖v‖) s := by
    intro s
    have h := (((hasDerivAt_pow 2 s).const_mul (-γ * ‖v‖ ^ 2 / 2)).add
      ((hasDerivAt_id' s).const_mul (C₀ * ‖v‖))).const_add (q 0)
    convert h using 1
    simp
    ring
  have bound : ∀ s ∈ Ico (0:ℝ) 1, -inner ℝ (score f t (x, s • v)) v ≤ -γ * ‖v‖ ^ 2 * s + C₀ * ‖v‖ := by
    intro s hs
    obtain ⟨A, hAdef⟩ : ∃ A : Pos, A = score f t (x, s • v) - γ • (s • v) := ⟨_, rfl⟩
    have hA : ‖A‖ ≤ C₀ := by rw [hAdef]; exact hsc s (Ico_subset_Icc_self hs)
    have e : score f t (x, s • v) = A + γ • (s • v) := by rw [hAdef]; abel
    have hi : -inner ℝ (score f t (x, s • v)) v = -inner ℝ A v - γ * ‖v‖ ^ 2 * s := by
      rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    have h1 := neg_le_abs (inner ℝ A v)
    have h2 := abs_real_inner_le_norm A v
    have h3 := mul_le_mul_of_nonneg_right hA (norm_nonneg v)
    linarith
  have key := image_le_of_deriv_right_le_deriv_boundary (f := q)
    (f' := fun s => -inner ℝ (score f t (x, s • v)) v) (a := 0) (b := 1)
    (B := fun s : ℝ => q 0 + (-γ * ‖v‖ ^ 2 / 2 * s ^ 2 + C₀ * ‖v‖ * s))
    (B' := fun s : ℝ => -γ * ‖v‖ ^ 2 * s + C₀ * ‖v‖)
    hcont (fun s _ => (hq s).hasDerivWithinAt) (by simp)
    (Continuous.continuousOn (by fun_prop))
    (fun s _ => (hBd s).hasDerivWithinAt) bound
  have h1 := key (x := 1) ⟨zero_le_one, le_rfl⟩
  have hq0 : q 0 ≤ Real.log C₀ := by
    have := Real.log_le_log (hpos t ht (x, 0)) hdens
    simpa [hqdef] using this
  have hq1 : q 1 = Real.log (f t (x, v)) := by simp [hqdef]
  have hAM : C₀ * ‖v‖ - γ / 4 * ‖v‖ ^ 2 ≤ C₀ ^ 2 / γ := by
    rw [le_div_iff₀ hγ]
    nlinarith [sq_nonneg (γ * ‖v‖ / 2 - C₀)]
  rw [hq1] at h1
  nlinarith [h1, hq0, hAM]

/-- **B3 `labelBounds_chaos`** (bounded score, exponential decay of the density): `|L| ≤ C (t + ∫|F|)` and `L ≥ c|v| - C`. -/
theorem labelBounds_chaos {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) : LabelBounds 1 T f := by
  have hT := hf.T_pos
  have hpad := hf.pad_pos
  have hC := hf.C_pos
  have hc := hf.c_pos
  have hsm := hf.smooth
  have hpos := hf.positive
  have hEb : ∀ u ∈ paddedWindow T pad, ∀ z : Phase, ‖E f u z.1‖ ≤ C₀ := fun u hu z => by
    have h := hf.field_score_derivatives u hu z 0 (Nat.zero_le _)
    simp only [norm_iteratedFDeriv_zero] at h
    linarith [norm_nonneg (score f u z)]
  have hsc : ∀ u ∈ paddedWindow T pad, ∀ z : Phase, ‖score f u z‖ ≤ C₀ := fun u hu z => by
    have h := hf.field_score_derivatives u hu z 0 (Nat.zero_le _)
    simp only [norm_iteratedFDeriv_zero] at h
    linarith [norm_nonneg (E f u z.1)]
  refine ⟨⟨C₀ * (1 + C₀), mul_pos hC (by linarith), fun z F W t ht0 htT hF hW hz => ?_⟩, ?_⟩
  · have hwin : ∀ u ∈ Icc (0:ℝ) t, u ∈ paddedWindow T pad := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have key := bl_upper_path f hsm hpos hf.equation hpad ht0 htT C₀ C₀ hC.le hC.le hEb z F hF
      (fun u hu => (hz u hu).1) (fun u hu => hsc u (hwin u hu) (z u))
    simp only [labelLog, Nat.sub_self, pow_zero, mul_one]
    exact key
  · obtain ⟨M, hM⟩ := bl_f0_lower f hsm hpos hT hpad
    refine ⟨c₀, |M - Real.log C₀| + 1, hc, by positivity, fun t ht z₀ z h1 h2 => ?_⟩
    have ht' : t ∈ paddedWindow T pad := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlog := bl_log_dens_le f hC hc hf.density_derivatives hpos ht' z
    have hM' := hM z₀ h1 h2
    have hnn := mul_nonneg hc.le (norm_nonneg z.1)
    have hd := neg_abs_le (M - Real.log C₀)
    simp only [labelLog, pow_one]
    linarith

/-- **B3 `labelBounds_thermal`** (score `γ v + O(1)`, Gaussian-type decay): `|L| ≤ C (1+W) (t + ∫|F|)`, `L ≥ c|v|² - C`. -/
theorem labelBounds_thermal {γ T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hγ : 0 < γ) (hf : ThermalData γ T pad C₀ c₀ f) :
    LabelBounds 2 T f := by
  have hT := hf.T_pos
  have hpad := hf.pad_pos
  have hC := hf.C_pos
  have hc := hf.c_pos
  have hsm := hf.smooth
  have hpos := hf.positive
  have hEb : ∀ u ∈ paddedWindow T pad, ∀ z : Phase, ‖E f u z.1‖ ≤ C₀ := fun u hu z => by
    have h := hf.field_derivatives u hu z 0 (Nat.zero_le _)
    simp only [norm_iteratedFDeriv_zero] at h
    exact h
  -- the thermal score bound: `‖score‖ ≤ (C₀ + γ)(1 + W)` when `‖v‖ ≤ W`
  have hscW : ∀ u ∈ paddedWindow T pad, ∀ z : Phase, ∀ W : ℝ, 0 ≤ W → ‖z.2‖ ≤ W →
      ‖score f u z‖ ≤ (C₀ + γ) * (1 + W) := by
    intro u hu z W hW hzW
    have h := hf.thermal_score_derivatives u hu z 0 (Nat.zero_le _)
    simp only [norm_iteratedFDeriv_zero] at h
    have hsplit : ‖score f u z‖ ≤ ‖score f u z - γ • z.2‖ + ‖γ • z.2‖ := by
      calc ‖score f u z‖ = ‖(score f u z - γ • z.2) + γ • z.2‖ := by rw [sub_add_cancel]
        _ ≤ ‖score f u z - γ • z.2‖ + ‖γ • z.2‖ := norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg hγ.le] at hsplit
    nlinarith [mul_nonneg hγ.le (norm_nonneg z.2)]
  refine ⟨⟨(C₀ + γ) * (1 + C₀), by positivity, fun z F W t ht0 htT hF hW hz => ?_⟩, ?_⟩
  · have hwin : ∀ u ∈ Icc (0:ℝ) t, u ∈ paddedWindow T pad := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have key := bl_upper_path f hsm hpos hf.equation hpad ht0 htT C₀ ((C₀ + γ) * (1 + W))
      hC.le (by positivity) hEb z F hF (fun u hu => (hz u hu).1)
      (fun u hu => hscW u (hwin u hu) (z u) W hW (le_trans ((hz u hu).2) le_rfl))
    simp only [labelLog]
    rw [show (2:ℕ) - 1 = 1 from rfl, pow_one]
    calc _ ≤ _ := key
      _ = _ := by ring
  · obtain ⟨M, hM⟩ := bl_f0_lower f hsm hpos hT hpad
    refine ⟨γ / 4, |M - Real.log C₀| + C₀ ^ 2 / γ + 1, by positivity, by positivity,
      fun t ht z₀ z h1 h2 => ?_⟩
    have ht' : t ∈ paddedWindow T pad := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdens0 : f t (z.1, 0) ≤ C₀ := by
      have h := bl_dens_le f hf.density_derivatives hpos ht' (z.1, 0)
      have hexp : Real.exp (-c₀ * (‖(z.1, (0 : Pos)).1‖ + ‖(z.1, (0 : Pos)).2‖)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by simp; nlinarith [norm_nonneg z.1])
      exact h.trans (by nlinarith [Real.exp_pos (-c₀ * (‖(z.1, (0 : Pos)).1‖ + ‖(z.1, (0 : Pos)).2‖))])
    have hsc_line : ∀ s ∈ Icc (0:ℝ) 1, ‖score f t (z.1, s • z.2) - γ • (s • z.2)‖ ≤ C₀ := by
      intro s hs
      have h := hf.thermal_score_derivatives t ht' (z.1, s • z.2) 0 (Nat.zero_le _)
      simp only [norm_iteratedFDeriv_zero] at h
      exact h
    have hlogub := bl_thermal_log_upper f hsm hpos ht' hγ hC z.1 z.2 hdens0 hsc_line
    have hM' := hM z₀ h1 h2
    have hd := neg_abs_le (M - Real.log C₀)
    simp only [labelLog]
    linarith

/-- **B3 `likelihood_eq_sum`**, with the two clauses of `flow_general` it uses as explicit hypotheses: the flow of a good datum is
good (`hmem`), and the group law `Φ_{-t} Φ_t Z = Z` on the good set (`hgroup`; the clause `flow s (flow t Z) = flow (s+t) Z` at `s = -t`,
since `flow 0 = id` on the good set).  Then `Λ_t(Z) = ∑_i L_i` by `log` of the products. -/
theorem likelihood_eq_sum_of (K : Pos → Pos) (N : ℕ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (hmem : ∀ Z : Config N, Z ∈ General.goodInitial K → General.flow K t Z ∈ General.goodInitial K)
    (hgroup : ∀ Z : Config N, Z ∈ General.goodInitial K → General.flow K (-t) (General.flow K t Z) = Z)
    (h0 : ∀ z, 0 < f 0 z) (ht : ∀ z, 0 < f t z) (Z : Config N) (hZ : Z ∈ General.goodInitial K) :
    General.likelihood K f t Z = ∑ i, labelLog f t (Z i) (General.flow K t Z i) := by
  have hY := hmem Z hZ
  simp only [General.likelihood, General.particleDensity, RepulsiveChaos.referenceDensity, if_pos hZ, if_pos hY,
    hgroup Z hZ]
  rw [Real.log_prod (f := fun i => f 0 (Z i)) (fun i _ => (h0 (Z i)).ne'),
    Real.log_prod (f := fun i => f t (General.flow K t Z i)) (fun i _ => (ht _).ne'), ← Finset.sum_sub_distrib]
  simp only [labelLog]

end ChaosF.BarrierProofs
