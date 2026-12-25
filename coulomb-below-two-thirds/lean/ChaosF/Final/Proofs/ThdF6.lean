module

public import ChaosF.Final.Proofs.ThdF5

/-! # Thermal potential, F6: joint Frechet differentiability of `(t,x) |-> pot f t x` at `(s,x)`.

The potential is written as `int ‖p.1‖⁻¹ f_t(x-p.1,p.2) dp` (`thd_pot_eq`), and differentiated under the integral
(`hasFDerivAt_integral_of_dominated_of_fderiv_le`) with the domination of `thd_fd_dom`.  The derivative integrand is
`thdDer f q p`; its values are identified with `thdDt` and `thdB` (F5). -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ}

/-- The linear map `(a,b) ↦ (a,(b,0))` on parameters `q = (t,x)`. -/
noncomputable def thdLp : ℝ × Pos →L[ℝ] ℝ × Phase :=
  (ContinuousLinearMap.fst ℝ ℝ Pos).prod ((ContinuousLinearMap.snd ℝ ℝ Pos).prod (0 : (ℝ × Pos) →L[ℝ] Pos))

lemma thdLp_apply (v : ℝ × Pos) : thdLp v = (v.1, (v.2, (0 : Pos))) := by
  simp [thdLp]

/-- Derivative in the parameters `q` of the integrand `‖p.1‖⁻¹ f_{q.1}(q.2 - p.1, p.2)`. -/
noncomputable def thdDer (f : ℝ → Phase → ℝ) (q : ℝ × Pos) (p : Phase) : (ℝ × Pos) →L[ℝ] ℝ :=
  ‖p.1‖⁻¹ • ((fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (q.1, (q.2 - p.1, p.2))).comp thdLp)

lemma thdShift_hasFD (p : Phase) (q : ℝ × Pos) :
    HasFDerivAt (fun q : ℝ × Pos => (q.1, (q.2 - p.1, p.2))) thdLp q := by
  have h1 : HasFDerivAt (fun q : ℝ × Pos => q.1) (ContinuousLinearMap.fst ℝ ℝ Pos) q :=
    (ContinuousLinearMap.fst ℝ ℝ Pos).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × Pos => q.2 - p.1) (ContinuousLinearMap.snd ℝ ℝ Pos) q :=
    ((ContinuousLinearMap.snd ℝ ℝ Pos).hasFDerivAt (x := q)).sub_const p.1
  have h3 : HasFDerivAt (fun _ : ℝ × Pos => p.2) (0 : (ℝ × Pos) →L[ℝ] Pos) q := hasFDerivAt_const _ _
  exact h1.prodMk (h2.prodMk h3)

lemma thdDer_hasFD (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (p : Phase)
    (q : ℝ × Pos) (hq : q.1 = t) :
    HasFDerivAt (fun q : ℝ × Pos => f q.1 (q.2 - p.1, p.2))
      ((fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (q.1, (q.2 - p.1, p.2))).comp thdLp) q := by
  have h1 := thd_fdF hf (hq ▸ ht) (q.2 - p.1, p.2)
  have h2 : HasFDerivAt (fun q : ℝ × Pos => (q.1, (q.2 - p.1, p.2)))
      thdLp q := thdShift_hasFD p q
  exact h1.comp q h2

lemma thd_L_split (L : ℝ × Phase →L[ℝ] ℝ) (a : ℝ) (w : Phase) : L (a, w) = a * L (1, 0) + L (0, w) := by
  have h : ((a, w) : ℝ × Phase) = a • ((1 : ℝ), (0 : Phase)) + ((0 : ℝ), w) := by
    ext <;> simp
  rw [h, map_add, map_smul, smul_eq_mul]

lemma thd_M_le (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (hc : 0 < c)
    (x : Pos) (p : Phase) :
    ‖(fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (t, (x - p.1, p.2))).comp thdLp‖ ≤
      2 * (‖fderiv ℝ (f t) (x - p.1, p.2)‖ * (‖p.2‖ + (C + 1))) := by
  have hN : 0 ≤ ‖fderiv ℝ (f t) (x - p.1, p.2)‖ := norm_nonneg _
  have hu : 0 ≤ ‖p.2‖ := norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (mul_nonneg hN (by linarith [hf.C_pos]))) ?_
  intro v
  rw [ContinuousLinearMap.comp_apply, thdLp_apply]
  have hsplit := thd_L_split (fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (t, (x - p.1, p.2))) v.1 (v.2, 0)
  rw [hsplit]
  have h1 : ‖fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (t, (x - p.1, p.2)) (1, 0)‖ ≤
      ‖fderiv ℝ (f t) (x - p.1, p.2)‖ * (‖p.2‖ + C) := thd_dt_bound hf ht _
  have h2 : ‖fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (t, (x - p.1, p.2)) (0, (v.2, 0))‖ ≤
      ‖fderiv ℝ (f t) (x - p.1, p.2)‖ * ‖v.2‖ := by
    rw [← thd_fdf_apply hf ht]
    have hn : ‖((v.2, (0 : Pos)) : Phase)‖ = ‖v.2‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    have := (fderiv ℝ (f t) (x - p.1, p.2)).le_opNorm ((v.2, (0 : Pos)) : Phase)
    rw [hn] at this
    exact this
  have hv : 0 ≤ ‖v‖ := norm_nonneg _
  have hfst : |v.1| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]; exact norm_fst_le v
  have hsnd : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  calc ‖v.1 * fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (t, (x - p.1, p.2)) (1, 0) +
        fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (t, (x - p.1, p.2)) (0, (v.2, 0))‖
      ≤ ‖v.1 * fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (t, (x - p.1, p.2)) (1, 0)‖ +
        ‖fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (t, (x - p.1, p.2)) (0, (v.2, 0))‖ := norm_add_le _ _
    _ = |v.1| * ‖fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (t, (x - p.1, p.2)) (1, 0)‖ +
        ‖fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (t, (x - p.1, p.2)) (0, (v.2, 0))‖ := by
          rw [norm_mul, Real.norm_eq_abs]
    _ ≤ ‖v‖ * (‖fderiv ℝ (f t) (x - p.1, p.2)‖ * (‖p.2‖ + C)) +
        ‖fderiv ℝ (f t) (x - p.1, p.2)‖ * ‖v.2‖ := by
          gcongr
    _ ≤ ‖v‖ * (‖fderiv ℝ (f t) (x - p.1, p.2)‖ * (‖p.2‖ + C)) + ‖fderiv ℝ (f t) (x - p.1, p.2)‖ * ‖v‖ := by
          gcongr
    _ ≤ 2 * (‖fderiv ℝ (f t) (x - p.1, p.2)‖ * (‖p.2‖ + (C + 1))) * ‖v‖ := by
          nlinarith [mul_nonneg (mul_nonneg hN (by linarith [hf.C_pos] : (0:ℝ) ≤ ‖p.2‖ + C + 1)) hv]

lemma thd_der_bound (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (hc : 0 < c)
    {x x0 : Pos} (hx : ‖x - x0‖ ≤ 1) (p : Phase) :
    ‖thdDer f (t, x) p‖ ≤
      2 * ((C * Real.exp (c * (‖x0‖ + 1))) * ((‖p.1‖⁻¹ * Real.exp (-(c * ‖p.1‖))) *
        ((‖p.2‖ + (C + 1)) * Real.exp (-(c * ‖p.2‖))))) := by
  unfold thdDer
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
  have hinv : 0 ≤ ‖p.1‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
  calc ‖p.1‖⁻¹ * ‖(fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (t, (x - p.1, p.2))).comp thdLp‖
      ≤ ‖p.1‖⁻¹ * (2 * (‖fderiv ℝ (f t) (x - p.1, p.2)‖ * (‖p.2‖ + (C + 1)))) :=
        mul_le_mul_of_nonneg_left (thd_M_le hf ht hc x p) hinv
    _ = 2 * (‖p.1‖⁻¹ * (‖fderiv ℝ (f t) (x - p.1, p.2)‖ * (‖p.2‖ + (C + 1)))) := by ring
    _ ≤ 2 * ((C * Real.exp (c * (‖x0‖ + 1))) * ((‖p.1‖⁻¹ * Real.exp (-(c * ‖p.1‖))) *
        ((‖p.2‖ + (C + 1)) * Real.exp (-(c * ‖p.2‖))))) :=
        mul_le_mul_of_nonneg_left (thd_fd_dom hf ht hc hx (by linarith [hf.C_pos]) p) (by norm_num)

lemma thd_ball_props {T pad s ε δ : ℝ} {x : Pos} (hεδ : ε ≤ δ) (hε1 : ε ≤ 1)
    (hδ : Metric.ball s δ ⊆ paddedWindow T pad) {q : ℝ × Pos} (hq : q ∈ Metric.ball ((s, x) : ℝ × Pos) ε) :
    q.1 ∈ paddedWindow T pad ∧ ‖q.2 - x‖ ≤ 1 := by
  have h1 : dist q.1 s ≤ dist q ((s, x) : ℝ × Pos) := by
    rw [Prod.dist_eq]; exact le_max_left _ _
  have h2 : dist q.2 x ≤ dist q ((s, x) : ℝ × Pos) := by
    rw [Prod.dist_eq]; exact le_max_right _ _
  rw [Metric.mem_ball] at hq
  constructor
  · apply hδ
    rw [Metric.mem_ball]
    linarith
  · rw [← dist_eq_norm]
    linarith

lemma thdDer_apply (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x : Pos)
    (v : ℝ × Pos) (p : Phase) :
    thdDer f (s, x) p v = v.1 * thdDt f s x p + thdB f s x v.2 p := by
  unfold thdDer thdDt thdB
  change ‖p.1‖⁻¹ * (fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (s, (x - p.1, p.2)) (thdLp v)) = _
  rw [thdLp_apply, thd_L_split (fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (s, (x - p.1, p.2))) v.1 (v.2, 0)]
  rw [← thd_fdf_apply hf hs]
  ring

end ChaosF.Thd
