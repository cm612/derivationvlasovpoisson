module

public import ChaosF.Section3.Proofs.WbBumpA
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Part F: the calculus of the score (prefix `wb_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work MeasureTheory Set Finset Filter Topology InnerProductSpace
open Classical

/-- `log f` on time and phase space. -/
noncomputable def wb_logf (f : ℝ → Phase → ℝ) : ℝ × Phase → ℝ := fun q => Real.log (f q.1 q.2)

/-- The score on time and phase space. -/
noncomputable def wb_scr (f : ℝ → Phase → ℝ) : ℝ × Phase → Pos := fun q => score f q.1 q.2

/-- The velocity direction. -/
noncomputable def wb_dv : Pos →L[ℝ] ℝ × Phase := (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)

variable {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

theorem wb_W_open : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
  (show IsOpen (paddedWindow T pad) from isOpen_Ioo).prod isOpen_univ

theorem wb_logf_on (hf : ChaosData T pad Cf cf f) : ContDiffOn ℝ (⊤ : ℕ∞) (wb_logf f) (paddedWindow T pad ×ˢ univ) :=
  hf.smooth.log (fun q hq => (hf.positive q.1 hq.1 q.2).ne')

theorem wb_logf_at (hf : ChaosData T pad Cf cf f) {q : ℝ × Phase} (hq : q.1 ∈ paddedWindow T pad) :
    ContDiffAt ℝ (⊤ : ℕ∞) (wb_logf f) q :=
  (wb_logf_on hf).contDiffAt (wb_W_open.mem_nhds ⟨hq, mem_univ _⟩)

theorem wb_scr_eq (hf : ChaosData T pad Cf cf f) {q : ℝ × Phase} (hq : q.1 ∈ paddedWindow T pad) :
    wb_scr f q = -(toDual ℝ Pos).symm ((fderiv ℝ (wb_logf f) q).comp wb_dv) := by
  have h1 : HasFDerivAt (fun v : Pos => ((q.1, (q.2.1, v)) : ℝ × Phase)) wb_dv q.2.2 :=
    ((hasFDerivAt_const q.1 q.2.2).prodMk ((hasFDerivAt_const q.2.1 q.2.2).prodMk (hasFDerivAt_id q.2.2))).congr_fderiv
      (ContinuousLinearMap.ext (fun _ => rfl))
  have h2 := ((wb_logf_at hf hq).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fun v : Pos => Real.log (f q.1 (q.2.1, v))) ((fderiv ℝ (wb_logf f) q).comp wb_dv) q.2.2 :=
    HasFDerivAt.comp (f := fun v : Pos => ((q.1, (q.2.1, v)) : ℝ × Phase)) (g := wb_logf f) q.2.2 h2 h1
  show -gradient (fun v : Pos => Real.log (f q.1 (q.2.1, v))) q.2.2 = _
  unfold gradient
  rw [h3.fderiv]

/-- `D_v log f = -⟨score, ·⟩`. -/
theorem wb_logf_dv (hf : ChaosData T pad Cf cf f) {q : ℝ × Phase} (hq : q.1 ∈ paddedWindow T pad) (β : Pos) :
    fderiv ℝ (wb_logf f) q (wb_dv β) = -inner ℝ (wb_scr f q) β := by
  rw [wb_scr_eq hf hq, inner_neg_left, neg_neg, toDual_symm_apply]
  rfl

theorem wb_scr_at (hf : ChaosData T pad Cf cf f) {q : ℝ × Phase} (hq : q.1 ∈ paddedWindow T pad) :
    ContDiffAt ℝ (⊤ : ℕ∞) (wb_scr f) q := by
  set R : (ℝ × Phase →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ Pos (ℝ × Phase) ℝ).flip wb_dv with hR
  set S : (Pos →L[ℝ] ℝ) →L[ℝ] Pos := LinearMap.toContinuousLinearMap
    { toFun := fun φ => (toDual ℝ Pos).symm φ
      map_add' := fun x y => map_add _ x y
      map_smul' := fun c x => by simp } with hS
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => -S (R (fderiv ℝ (wb_logf f) q))) q :=
    ((S.comp R).contDiff.contDiffAt.comp q ((wb_logf_at hf hq).fderiv_right (by exact_mod_cast le_rfl))).neg
  refine h1.congr_of_eventuallyEq ?_
  have : ∀ᶠ q' : ℝ × Phase in 𝓝 q, q'.1 ∈ paddedWindow T pad :=
    (continuous_fst.tendsto q).eventually ((show IsOpen (paddedWindow T pad) from isOpen_Ioo).mem_nhds hq)
  filter_upwards [this] with q' hq'
  exact wb_scr_eq hf hq'

theorem wb_scr_slice (hf : ChaosData T pad Cf cf f) {t : ℝ} (ht : t ∈ paddedWindow T pad) : ContDiff ℝ (⊤ : ℕ∞) (score f t) := by
  refine contDiff_iff_contDiffAt.2 (fun z => ?_)
  have h := wb_scr_at hf (q := (t, z)) ht
  exact h.comp (f := fun z : Phase => ((t, z) : ℝ × Phase)) z (contDiffAt_const.prodMk contDiffAt_id)

theorem wb_slice_fderiv (hf : ChaosData T pad Cf cf f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    fderiv ℝ (score f t) z = (fderiv ℝ (wb_scr f) (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ Phase) := by
  have h := ((wb_scr_at hf (q := (t, z)) ht).differentiableAt (by simp)).hasFDerivAt
  exact (h.comp (f := fun z : Phase => ((t, z) : ℝ × Phase)) z
    ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))).fderiv

section Bounds

variable (hf : ChaosData T pad Cf cf f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
include hf ht

theorem wb_score_jet (j : ℕ) (hj : j ≤ 3) (z : Phase) : ‖iteratedFDeriv ℝ j (score f t) z‖ ≤ Cf :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans (hf.field_score_derivatives t ht z j hj)

theorem wb_E_bound (x : Pos) : ‖E f t x‖ ≤ Cf := by
  have h := (le_add_of_nonneg_right (norm_nonneg _)).trans (hf.field_score_derivatives t ht (x, 0) 0 (by norm_num))
  rwa [norm_iteratedFDeriv_zero] at h

theorem wb_score_d1 (z : Phase) : ‖fderiv ℝ (score f t) z‖ ≤ Cf := by
  rw [← norm_iteratedFDeriv_one]; exact wb_score_jet hf ht 1 (by norm_num) z

theorem wb_score_d2 (z : Phase) : ‖fderiv ℝ (fderiv ℝ (score f t)) z‖ ≤ Cf := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact wb_score_jet hf ht 2 (by norm_num) z

end Bounds

/-- The Vlasov equation for `log f`. -/
theorem wb_vlasov (hf : ChaosData T pad Cf cf f) {q : ℝ × Phase} (hq : q.1 ∈ paddedWindow T pad) :
    fderiv ℝ (wb_logf f) q (1, (q.2.2, 0)) = inner ℝ (wb_scr f q) (E f q.1 q.2.1) := by
  have hd : DifferentiableAt ℝ (fun p : ℝ × Phase => f p.1 p.2) q :=
    (hf.smooth.contDiffAt (wb_W_open.mem_nhds ⟨hq, mem_univ _⟩)).differentiableAt (by simp)
  have hlog : fderiv ℝ (wb_logf f) q = (f q.1 q.2)⁻¹ • fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) q :=
    (hd.hasFDerivAt.log (hf.positive q.1 hq q.2).ne').fderiv
  have h0 : fderiv ℝ (wb_logf f) q (1, (q.2.2, E f q.1 q.2.1)) = 0 := by
    rw [hlog, _root_.smul_apply, hf.equation q.1 hq q.2, smul_zero]
  have e : ((1, (q.2.2, E f q.1 q.2.1)) : ℝ × Phase) = (1, (q.2.2, 0)) + wb_dv (E f q.1 q.2.1) := by
    have : wb_dv (E f q.1 q.2.1) = (0, (0, E f q.1 q.2.1)) := rfl
    rw [this]; simp
  rw [e, map_add, wb_logf_dv hf hq] at h0
  linarith

/-- The velocity Hessian of the Vlasov equation: the free derivative of `D_v score`. -/
theorem wb_scr_free (hf : ChaosData T pad Cf cf f) {q : ℝ × Phase} (hq : q.1 ∈ paddedWindow T pad) (α β : Pos) :
    inner ℝ (fderiv ℝ (fderiv ℝ (wb_scr f)) q (1, (q.2.2, 0)) (wb_dv α)) β =
      -(inner ℝ (fderiv ℝ (fderiv ℝ (wb_scr f)) q (wb_dv α) (wb_dv β)) (E f q.1 q.2.1) +
        inner ℝ (fderiv ℝ (wb_scr f) q (0, (α, 0))) β + inner ℝ (fderiv ℝ (wb_scr f) q (0, (β, 0))) α) := by
  -- derivatives along lines
  have hline : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : ℝ × Phase → F) (p Y : ℝ × Phase),
      DifferentiableAt ℝ G p → HasDerivAt (fun s : ℝ => G (p + s • Y)) (fderiv ℝ G p Y) 0 := by
    intro F _ _ G p Y hG
    have h1 : HasDerivAt (fun s : ℝ => p + s • Y) Y 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const Y).const_add p
    have h2 : HasFDerivAt G (fderiv ℝ G p) (p + (0:ℝ) • Y) := by rw [zero_smul, add_zero]; exact hG.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hstay : ∀ (p : ℝ × Phase) (b : Pos) (s : ℝ), (p + s • wb_dv b).1 = p.1 ∧ (p + s • wb_dv b).2.1 = p.2.1 ∧
      (p + s • wb_dv b).2.2 = p.2.2 + s • b := by
    intro p b s
    have : wb_dv b = (0, (0, b)) := rfl
    rw [this]; simp
  have hA : ∀ p : ℝ × Phase, p.1 ∈ paddedWindow T pad → DifferentiableAt ℝ (wb_scr f) p :=
    fun p hp => (wb_scr_at hf hp).differentiableAt (by simp)
  have hL : ∀ p : ℝ × Phase, p.1 ∈ paddedWindow T pad → DifferentiableAt ℝ (fderiv ℝ (wb_logf f)) p :=
    fun p hp => ((wb_logf_at hf hp).fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_rfl)).differentiableAt (by simp)
  have hDA : ∀ p : ℝ × Phase, p.1 ∈ paddedWindow T pad → DifferentiableAt ℝ (fderiv ℝ (wb_scr f)) p :=
    fun p hp => ((wb_scr_at hf hp).fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_rfl)).differentiableAt (by simp)
  have hev : ∀ (p : ℝ × Phase), p.1 ∈ paddedWindow T pad → ∀ᶠ p' in 𝓝 p, p'.1 ∈ paddedWindow T pad := fun p hp =>
    (continuous_fst.tendsto p).eventually ((show IsOpen (paddedWindow T pad) from isOpen_Ioo).mem_nhds hp)
  -- the second derivative of `log f` with one velocity direction
  have hmix : ∀ p : ℝ × Phase, p.1 ∈ paddedWindow T pad → ∀ (Y : ℝ × Phase) (b : Pos),
      fderiv ℝ (fderiv ℝ (wb_logf f)) p (wb_dv b) Y = -inner ℝ (fderiv ℝ (wb_scr f) p Y) b := by
    intro p hp Y b
    have hsym : IsSymmSndFDerivAt ℝ (wb_logf f) p :=
      (wb_logf_at hf hp).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    rw [hsym.eq]
    have h1 := (hL p hp).hasFDerivAt.clm_apply (hasFDerivAt_const (wb_dv b) p)
    have h2 := ((hA p hp).hasFDerivAt.inner ℝ (hasFDerivAt_const b p)).neg
    have e : (fun p => fderiv ℝ (wb_logf f) p (wb_dv b)) =ᶠ[𝓝 p] fun p => -inner ℝ (wb_scr f p) b := by
      filter_upwards [hev p hp] with p' hp'
      exact wb_logf_dv hf hp' b
    have h3 := congrArg (fun φ : ℝ × Phase →L[ℝ] ℝ => φ Y) (h1.unique (h2.congr_of_eventuallyEq e))
    simpa [fderivInnerCLM_apply] using h3
  -- one velocity derivative
  have hone : ∀ p : ℝ × Phase, p.1 ∈ paddedWindow T pad →
      -inner ℝ (fderiv ℝ (wb_scr f) p (1, (p.2.2, 0))) β + fderiv ℝ (wb_logf f) p (0, (β, 0)) =
        inner ℝ (fderiv ℝ (wb_scr f) p (wb_dv β)) (E f p.1 p.2.1) := by
    intro p hp
    set Z : ℝ × Phase := (0, (β, 0)) with hZ
    set X : ℝ × Phase := (1, (p.2.2, 0)) with hX
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ (wb_logf f) (p + s • wb_dv β) (X + s • Z))
        (fderiv ℝ (fderiv ℝ (wb_logf f)) p (wb_dv β) X + fderiv ℝ (wb_logf f) p Z) 0 := by
      have ha := hline (fderiv ℝ (wb_logf f)) p (wb_dv β) (hL p hp)
      have hb : HasDerivAt (fun s : ℝ => X + s • Z) Z 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const Z).const_add X
      have h := ha.clm_apply hb
      simpa using h
    have h2 : HasDerivAt (fun s : ℝ => inner ℝ (wb_scr f (p + s • wb_dv β)) (E f p.1 p.2.1))
        (inner ℝ (fderiv ℝ (wb_scr f) p (wb_dv β)) (E f p.1 p.2.1)) 0 := by
      have h := (hline (wb_scr f) p (wb_dv β) (hA p hp)).inner ℝ (hasDerivAt_const (0:ℝ) (E f p.1 p.2.1))
      simpa using h
    have e : (fun s : ℝ => fderiv ℝ (wb_logf f) (p + s • wb_dv β) (X + s • Z)) =
        fun s => inner ℝ (wb_scr f (p + s • wb_dv β)) (E f p.1 p.2.1) := by
      funext s
      obtain ⟨s1, s2, s3⟩ := hstay p β s
      have hv := wb_vlasov hf (q := p + s • wb_dv β) (by rw [s1]; exact hp)
      rw [s1, s2, s3] at hv
      have e' : X + s • Z = (1, (p.2.2 + s • β, 0)) := by
        rw [hX, hZ]; simp
      rw [e']; exact hv
    rw [e] at h1
    rw [← h1.unique h2, hmix p hp]
  -- the second velocity derivative
  set X : ℝ × Phase := (1, (q.2.2, 0)) with hX
  set Z : ℝ × Phase := (0, (α, 0)) with hZ
  have h1 : HasDerivAt (fun s : ℝ => -inner ℝ (fderiv ℝ (wb_scr f) (q + s • wb_dv α) (X + s • Z)) β +
        fderiv ℝ (wb_logf f) (q + s • wb_dv α) (0, (β, 0)))
      (-inner ℝ (fderiv ℝ (fderiv ℝ (wb_scr f)) q (wb_dv α) X + fderiv ℝ (wb_scr f) q Z) β +
        fderiv ℝ (fderiv ℝ (wb_logf f)) q (wb_dv α) (0, (β, 0))) 0 := by
    have ha := hline (fderiv ℝ (wb_scr f)) q (wb_dv α) (hDA q hq)
    have hb : HasDerivAt (fun s : ℝ => X + s • Z) Z 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const Z).const_add X
    have h3 := ((ha.clm_apply hb).inner ℝ (hasDerivAt_const (0:ℝ) β)).neg
    have h4 := (hline (fderiv ℝ (wb_logf f)) q (wb_dv α) (hL q hq)).clm_apply (hasDerivAt_const (0:ℝ) ((0, (β, 0)) : ℝ × Phase))
    refine (h3.add h4).congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun s : ℝ => inner ℝ (fderiv ℝ (wb_scr f) (q + s • wb_dv α) (wb_dv β)) (E f q.1 q.2.1))
      (inner ℝ (fderiv ℝ (fderiv ℝ (wb_scr f)) q (wb_dv α) (wb_dv β)) (E f q.1 q.2.1)) 0 := by
    have h := ((hline (fderiv ℝ (wb_scr f)) q (wb_dv α) (hDA q hq)).clm_apply
      (hasDerivAt_const (0:ℝ) (wb_dv β))).inner ℝ (hasDerivAt_const (0:ℝ) (E f q.1 q.2.1))
    simpa using h
  have e : (fun s : ℝ => -inner ℝ (fderiv ℝ (wb_scr f) (q + s • wb_dv α) (X + s • Z)) β +
        fderiv ℝ (wb_logf f) (q + s • wb_dv α) (0, (β, 0))) =
      fun s => inner ℝ (fderiv ℝ (wb_scr f) (q + s • wb_dv α) (wb_dv β)) (E f q.1 q.2.1) := by
    funext s
    obtain ⟨s1, s2, s3⟩ := hstay q α s
    have h := hone (q + s • wb_dv α) (by rw [s1]; exact hq)
    rw [s1, s2, s3] at h
    have e' : X + s • Z = (1, (q.2.2 + s • α, 0)) := by
      rw [hX, hZ]; simp
    rw [e']; exact h
  rw [e] at h1
  have h3 := h1.unique h2
  rw [hmix q hq, inner_add_left] at h3
  have hsymA : IsSymmSndFDerivAt ℝ (wb_scr f) q :=
    (wb_scr_at hf hq).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  rw [hsymA.eq]
  linarith

/-- A smooth time change which is the identity near `[0,tf]` and has values in `[-δ, tf+δ]`. -/
theorem wb_clamp {tf δ : ℝ} (htf : 0 ≤ tf) (hδ : 0 < δ) : ∃ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ (∀ u, θ u ∈ Icc (-δ) (tf + δ)) ∧
    ∀ u ∈ Ioo (-(δ / 2)) (tf + δ / 2), θ u = u := by
  set c := tf / 2 with hc
  let χ : ContDiffBump c := ⟨tf / 2 + δ / 2, tf / 2 + δ, by positivity, by linarith⟩
  refine ⟨fun u => c + χ u * (u - c), contDiff_const.add (χ.contDiff.mul (contDiff_id.sub contDiff_const)), fun u => ?_, fun u hu => ?_⟩
  · have h1 : |χ u * (u - c)| ≤ tf / 2 + δ := by
      by_cases h : χ u = 0
      · rw [h, zero_mul, abs_zero]; positivity
      · have h2 : u ∈ Metric.ball c (tf / 2 + δ) := by
          have : u ∈ Function.support χ := h
          rwa [χ.support_eq] at this
        rw [Metric.mem_ball, Real.dist_eq] at h2
        rw [abs_mul, abs_of_nonneg χ.nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans h2.le
    have h3 := abs_le.1 h1
    exact ⟨by linarith only [h3.1, hc], by linarith only [h3.2, hc]⟩
  · have h1 : χ u = 1 := by
      refine χ.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq]
      show |u - c| ≤ tf / 2 + δ / 2
      exact abs_le.2 ⟨by linarith only [hu.1, hc], by linarith only [hu.2, hc]⟩
    show c + χ u * (u - c) = u
    rw [h1]; ring

set_option maxHeartbeats 800000 in
set_option maxSynthPendingDepth 3 in
/-- The score is a scalar test with bounded derivatives. -/
theorem wb_score : wb_scoreStmt := by
  intro T pad Cf cf
  set C := |Cf| ^ 2 + 3 * |Cf| + 1 with hC
  refine ⟨C, by positivity, fun f hf t₀ ht₀ tf U htf htfT hU0 hU1 => ?_⟩
  have hCf : 0 < Cf := hf.C_pos
  have hpad := hf.pad_pos
  have hCfC : Cf ^ 2 + 2 * Cf ≤ C ∧ 2 * Cf ≤ C ∧ Cf ≤ C := by
    rw [hC, abs_of_pos hCf]
    have := sq_nonneg Cf
    exact ⟨by linarith, by linarith, by linarith⟩
  set δ := min pad (T + pad - (t₀ + tf)) / 2 with hδ
  have hδ0 : 0 < δ := by
    have : 0 < min pad (T + pad - (t₀ + tf)) := lt_min hpad (by linarith)
    positivity
  obtain ⟨θ, hθs, hθI, hθid⟩ := wb_clamp htf hδ0
  have hwin : ∀ u, t₀ + θ u ∈ paddedWindow T pad := by
    intro u
    have h1 := hθI u
    have h2 : δ ≤ pad / 2 := by
      rw [hδ]; exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have h3 : δ ≤ (T + pad - (t₀ + tf)) / 2 := by
      rw [hδ]; exact div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    exact ⟨by linarith [h1.1, ht₀.1], by linarith [h1.2]⟩
  set g : ℝ → Phase → ℝ := fun u z => -Real.log (f (t₀ + θ u) z) with hg
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => g p.1 p.2) := by
    refine contDiff_iff_contDiffAt.2 (fun p => ?_)
    have h := wb_logf_at hf (q := (t₀ + θ p.1, p.2)) (hwin p.1)
    exact (h.comp (f := fun p : ℝ × Phase => ((t₀ + θ p.1, p.2) : ℝ × Phase)) p
      (((contDiff_const.add (hθs.comp contDiff_fst)).prodMk contDiff_snd).contDiffAt)).neg
  have hgz : ∀ u, ContDiff ℝ (⊤ : ℕ∞) (g u) := fun u => hF.comp (f := fun z : Phase => (u, z)) (contDiff_const.prodMk contDiff_id)
  -- the velocity derivative is the score
  have hgrad : ∀ u z, wb_grad g u z = score f (t₀ + θ u) z := by
    intro u z
    show gradient (fun v => -Real.log (f (t₀ + θ u) (z.1, v))) z.2 = -gradient (fun v => Real.log (f (t₀ + θ u) (z.1, v))) z.2
    unfold gradient
    rw [fderiv_fun_neg, map_neg]
  have hsm : ∀ u, ContDiff ℝ (⊤ : ℕ∞) (score f (t₀ + θ u)) := fun u => wb_scr_slice hf (hwin u)
  have hAg : ∀ u x v, Ag g u x v = innerSL ℝ (score f (t₀ + θ u) (x, v)) := by
    intro u x v
    ext y
    rw [innerSL_apply_apply, ← hgrad u (x, v)]
    unfold Ag wb_grad gradient
    rw [toDual_symm_apply]
  have hHg : ∀ u x v, Hg g u x v = (innerSL ℝ).comp ((fderiv ℝ (score f (t₀ + θ u)) (x, v)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    intro u x v
    have e : (fun v => Ag g u x v) = fun v => innerSL ℝ (score f (t₀ + θ u) (x, v)) := funext (hAg u x)
    have h1 := (((hsm u).differentiable (by simp)) (x, v)).hasFDerivAt.comp v
      ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
    unfold Hg
    rw [e]
    exact ((innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ).hasFDerivAt.comp v h1).fderiv
  have hR : ‖(innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ)‖ ≤ 1 := norm_innerSL_le ℝ
  have hinr : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos
  have hinner : ∀ a b : Pos, |inner ℝ a b| ≤ ‖a‖ * ‖b‖ := fun a b => abs_real_inner_le_norm a b
  refine ⟨g, ⟨hgz, fun t ht => absurd ht (by simp), fun i _ a b _ _ _ _ => ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨_, (wb_iter_cont hF i).contDiffOn, fun u _ z => rfl⟩
  · intro u _ x v
    have h2 : ‖Hg g u x v‖ ≤ Cf := by
      rw [hHg]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul hR ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (wb_score_d1 hf (hwin u) _) hinr (norm_nonneg _) hCf.le)) (norm_nonneg _) zero_le_one).trans (le_of_eq (by ring))
    have h3 : ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ Cf := by
      set sx : Pos → Pos := fun v => score f (t₀ + θ u) (x, v) with hsx
      have hsxs : ContDiff ℝ (⊤ : ℕ∞) sx := (hsm u).comp (contDiff_const.prodMk contDiff_id)
      have e : fderiv ℝ (fun v => g u (x, v)) = (innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ) ∘ sx := funext (fun v => hAg u x v)
      rw [← norm_iteratedFDeriv_fderiv, e]
      refine ((innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ).norm_iteratedFDeriv_comp_left (hsxs.contDiffAt (x := v))
        (n := 2) (WithTop.coe_le_coe.2 le_top)).trans ?_
      have h4 : ‖iteratedFDeriv ℝ 2 sx v‖ ≤ Cf := by
        have hs' : ContDiff ℝ (⊤ : ℕ∞) (fun w : Phase => score f (t₀ + θ u) ((x, 0) + w)) :=
          (hsm u).comp (contDiff_const.add contDiff_id)
        have e' : sx = (fun w : Phase => score f (t₀ + θ u) ((x, 0) + w)) ∘ (ContinuousLinearMap.inr ℝ Pos Pos) := by
          funext y; simp [hsx]
        rw [e', (ContinuousLinearMap.inr ℝ Pos Pos).iteratedFDeriv_comp_right hs' v (i := 2) (WithTop.coe_le_coe.2 le_top),
          iteratedFDeriv_comp_add_left]
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        rw [prod_const, card_univ, Fintype.card_fin]
        refine (mul_le_mul (wb_score_jet hf (hwin u) 2 (by norm_num) _) (pow_le_one₀ (norm_nonneg _) hinr)
          (pow_nonneg (norm_nonneg _) _) hCf.le).trans (mul_one _).le
      exact (mul_le_mul hR h4 (norm_nonneg _) zero_le_one).trans (one_mul _).le
    have h5 : U * ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ Cf :=
      (mul_le_mul hU1 h3 (norm_nonneg _) zero_le_one).trans (one_mul _).le
    linarith [hCfC.2.1]
  · intro u _ v x x'
    rw [hAg, hAg, ← map_sub]
    refine ((innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ).le_of_opNorm_le hR _).trans ?_
    rw [one_mul]
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := score f (t₀ + θ u)) (s := Set.univ) (C := Cf)
      (fun p _ => ((hsm u).differentiable (by simp)) p) (fun p _ => wb_score_d1 hf (hwin u) p) convex_univ
      (Set.mem_univ ((x', v) : Phase)) (Set.mem_univ ((x, v) : Phase))
    have e : ‖((x, v) : Phase) - (x', v)‖ = ‖x - x'‖ := by
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_right hCfC.2.2 (norm_nonneg _))
  · intro u hu x v
    set t := t₀ + u with ht
    have huθ : θ u = u := hθid u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have htW : t ∈ paddedWindow T pad := by
      have := hwin u
      rwa [huθ] at this
    set q : ℝ × Phase := (t, (x, v)) with hq
    set X : ℝ × Phase := (1, (v, 0)) with hX
    set J : ℝ × Phase → (Phase →L[ℝ] Pos) := fun p => (fderiv ℝ (wb_scr f) p).comp (ContinuousLinearMap.inr ℝ ℝ Phase) with hJ
    set Φ : (Phase →L[ℝ] Pos) →L[ℝ] (Pos →L[ℝ] Pos →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ Pos Pos (Pos →L[ℝ] ℝ) (innerSL ℝ)).comp
        ((ContinuousLinearMap.compL ℝ Pos Phase Pos).flip (ContinuousLinearMap.inr ℝ Pos Pos)) with hΦ
    have hDA : DifferentiableAt ℝ (fderiv ℝ (wb_scr f)) q :=
      ((wb_scr_at hf (q := q) htW).fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_rfl)).differentiableAt (by simp)
    have hev : (fun h : ℝ => Hg g (u + h) (x + h • v) v) =ᶠ[𝓝 0] fun h => Φ (J (q + h • X)) := by
      have hc : Tendsto (fun h : ℝ => u + h) (𝓝 0) (𝓝 u) := by
        simpa using (tendsto_const_nhds.add tendsto_id : Tendsto (fun h : ℝ => u + h) (𝓝 0) (𝓝 (u + 0)))
      filter_upwards [hc.eventually (Ioo_mem_nhds hu.1 hu.2)] with h hh
      have h1 : θ (u + h) = u + h := hθid _ ⟨by linarith [hh.1], by linarith [hh.2]⟩
      have h2 : t₀ + (u + h) ∈ paddedWindow T pad := by
        have := hwin (u + h)
        rwa [h1] at this
      have e : q + h • X = (t₀ + (u + h), (x + h • v, v)) := by
        rw [hq, hX, ht]; simp [add_assoc]
      rw [hHg, h1, wb_slice_fderiv hf h2, e]
      rfl
    have hder : HasDerivAt (fun h : ℝ => Φ (J (q + h • X)))
        (Φ ((fderiv ℝ (fderiv ℝ (wb_scr f)) q X).comp (ContinuousLinearMap.inr ℝ ℝ Phase))) 0 := by
      have h1 : HasDerivAt (fun h : ℝ => q + h • X) X 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const X).const_add q
      have h2 : HasFDerivAt (fderiv ℝ (wb_scr f)) (fderiv ℝ (fderiv ℝ (wb_scr f)) q) (q + (0:ℝ) • X) := by
        rw [zero_smul, add_zero]; exact hDA.hasFDerivAt
      have h3 := h2.comp_hasDerivAt 0 h1
      exact (Φ.comp ((ContinuousLinearMap.compL ℝ Phase (ℝ × Phase) Pos).flip
        (ContinuousLinearMap.inr ℝ ℝ Phase))).hasFDerivAt.comp_hasDerivAt 0 h3
    unfold DHg
    rw [hev.deriv_eq, hder.deriv]
    -- the bound, direction by direction
    refine (ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity : (0:ℝ) ≤ Cf ^ 2 + 2 * Cf) (fun α β => ?_)).trans hCfC.1
    have e : (Φ ((fderiv ℝ (fderiv ℝ (wb_scr f)) q X).comp (ContinuousLinearMap.inr ℝ ℝ Phase))) α β =
        inner ℝ (fderiv ℝ (fderiv ℝ (wb_scr f)) q X (wb_dv α)) β := rfl
    have hfree := wb_scr_free hf (q := q) htW α β
    have hXq : ((1, (q.2.2, 0)) : ℝ × Phase) = X := rfl
    have hEx : E f q.1 q.2.1 = E f t x := rfl
    rw [hXq, hEx] at hfree
    rw [e, hfree, norm_neg, Real.norm_eq_abs]
    -- the three terms in slice derivatives
    have hd1 : ∀ w : Phase, fderiv ℝ (wb_scr f) q (0, w) = fderiv ℝ (score f t) (x, v) w := by
      intro w
      rw [wb_slice_fderiv hf htW]; rfl
    have hd2 : fderiv ℝ (fderiv ℝ (wb_scr f)) q (wb_dv α) (wb_dv β) =
        fderiv ℝ (fderiv ℝ (score f t)) (x, v) (0, α) (0, β) := by
      have e1 : fderiv ℝ (score f t) = fun z => (fderiv ℝ (wb_scr f) (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ Phase) :=
        funext (wb_slice_fderiv hf htW)
      have h1 : HasFDerivAt (fun z : Phase => ((t, z) : ℝ × Phase)) (ContinuousLinearMap.inr ℝ ℝ Phase) (x, v) :=
        (hasFDerivAt_const t ((x, v) : Phase)).prodMk (hasFDerivAt_id ((x, v) : Phase))
      have h2 := hDA.hasFDerivAt.comp (f := fun z : Phase => ((t, z) : ℝ × Phase)) (x, v) h1
      have h3 := ((ContinuousLinearMap.compL ℝ Phase (ℝ × Phase) Pos).flip
        (ContinuousLinearMap.inr ℝ ℝ Phase)).hasFDerivAt.comp (x, v) h2
      have h4 : HasFDerivAt (fderiv ℝ (score f t)) (((ContinuousLinearMap.compL ℝ Phase (ℝ × Phase) Pos).flip
          (ContinuousLinearMap.inr ℝ ℝ Phase)).comp ((fderiv ℝ (fderiv ℝ (wb_scr f)) q).comp
          (ContinuousLinearMap.inr ℝ ℝ Phase))) (x, v) := by
        rw [e1]; exact h3
      rw [h4.fderiv]
      rfl
    rw [hd1, hd1, hd2]
    have hα : ‖((0, α) : Phase)‖ = ‖α‖ := by rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    have hβ : ‖((0, β) : Phase)‖ = ‖β‖ := by rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    have hα' : ‖((α, 0) : Phase)‖ = ‖α‖ := by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    have hβ' : ‖((β, 0) : Phase)‖ = ‖β‖ := by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    have t1 : |inner ℝ (fderiv ℝ (fderiv ℝ (score f t)) (x, v) (0, α) (0, β)) (E f t x)| ≤ (Cf * ‖α‖ * ‖β‖) * Cf := by
      refine (hinner _ _).trans (mul_le_mul ?_ (wb_E_bound hf htW x) (norm_nonneg _) (by positivity))
      have h := (fderiv ℝ (fderiv ℝ (score f t)) (x, v)).le_of_opNorm₂_le_of_le (wb_score_d2 hf htW _) hα.le hβ.le
      exact h
    have t2 : ∀ a b : Pos, ‖((a, 0) : Phase)‖ = ‖a‖ → |inner ℝ (fderiv ℝ (score f t) (x, v) (a, 0)) b| ≤ (Cf * ‖a‖) * ‖b‖ := by
      intro a b ha
      refine (hinner _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (fderiv ℝ (score f t) (x, v)).le_of_opNorm_le_of_le (wb_score_d1 hf htW _) ha.le
    refine (abs_add_three _ _ _).trans ?_
    refine (add_le_add (add_le_add t1 (t2 α β hα')) (t2 β α hβ')).trans (le_of_eq (by ring))
  · intro u hu z
    have huθ : θ u = u := hθid u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [hgrad, huθ]

end ChaosF.Proofs
