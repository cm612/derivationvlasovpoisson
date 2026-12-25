module

public import ChaosF.Gen.Defs

/-! # Potential data, part A: the free transport of the velocity derivative of the score (prefix `pts_`).

For base data the score satisfies the Vlasov equation for `log f` (`pts_vlasov`).  The second velocity derivative of the
score is transported by the free flow with a bound by the derivatives of order 1, 2 of the score and by `E`
(`pts_scr_free`, the copy of `wb_scr_free` for `BaseData`).  `pts_free_bound` is the clause `free` of `PotData`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter Topology InnerProductSpace RepulsiveChaos
open scoped ContDiff

/-- `log f` on time and phase space. -/
noncomputable def pts_logf (f : ℝ → Phase → ℝ) : ℝ × Phase → ℝ := fun q => Real.log (f q.1 q.2)

/-- The score on time and phase space. -/
noncomputable def pts_scr (f : ℝ → Phase → ℝ) : ℝ × Phase → Pos := fun q => score f q.1 q.2

/-- The velocity direction. -/
noncomputable def pts_dv : Pos →L[ℝ] ℝ × Phase := (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)

variable {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

theorem pts_W_open : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
  (show IsOpen (paddedWindow T pad) from isOpen_Ioo).prod isOpen_univ

theorem pts_logf_on (hf : BaseData T pad Cf cf f) : ContDiffOn ℝ (⊤ : ℕ∞) (pts_logf f) (paddedWindow T pad ×ˢ univ) :=
  hf.smooth.log (fun q hq => (hf.positive q.1 hq.1 q.2).ne')

theorem pts_logf_at (hf : BaseData T pad Cf cf f) {q : ℝ × Phase} (hq : q.1 ∈ paddedWindow T pad) :
    ContDiffAt ℝ (⊤ : ℕ∞) (pts_logf f) q :=
  (pts_logf_on hf).contDiffAt (pts_W_open.mem_nhds ⟨hq, mem_univ _⟩)

theorem pts_scr_eq (hf : BaseData T pad Cf cf f) {q : ℝ × Phase} (hq : q.1 ∈ paddedWindow T pad) :
    pts_scr f q = -(toDual ℝ Pos).symm ((fderiv ℝ (pts_logf f) q).comp pts_dv) := by
  have h1 : HasFDerivAt (fun v : Pos => ((q.1, (q.2.1, v)) : ℝ × Phase)) pts_dv q.2.2 :=
    ((hasFDerivAt_const q.1 q.2.2).prodMk ((hasFDerivAt_const q.2.1 q.2.2).prodMk (hasFDerivAt_id q.2.2))).congr_fderiv
      (ContinuousLinearMap.ext (fun _ => rfl))
  have h2 := ((pts_logf_at hf hq).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fun v : Pos => Real.log (f q.1 (q.2.1, v))) ((fderiv ℝ (pts_logf f) q).comp pts_dv) q.2.2 :=
    HasFDerivAt.comp (f := fun v : Pos => ((q.1, (q.2.1, v)) : ℝ × Phase)) (g := pts_logf f) q.2.2 h2 h1
  show -gradient (fun v : Pos => Real.log (f q.1 (q.2.1, v))) q.2.2 = _
  unfold gradient
  rw [h3.fderiv]

/-- `D_v log f = -⟨score, ·⟩`. -/
theorem pts_logf_dv (hf : BaseData T pad Cf cf f) {q : ℝ × Phase} (hq : q.1 ∈ paddedWindow T pad) (β : Pos) :
    fderiv ℝ (pts_logf f) q (pts_dv β) = -inner ℝ (pts_scr f q) β := by
  rw [pts_scr_eq hf hq, inner_neg_left, neg_neg, toDual_symm_apply]
  rfl

theorem pts_scr_at (hf : BaseData T pad Cf cf f) {q : ℝ × Phase} (hq : q.1 ∈ paddedWindow T pad) :
    ContDiffAt ℝ (⊤ : ℕ∞) (pts_scr f) q := by
  set R : (ℝ × Phase →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ Pos (ℝ × Phase) ℝ).flip pts_dv with hR
  set S : (Pos →L[ℝ] ℝ) →L[ℝ] Pos := LinearMap.toContinuousLinearMap
    { toFun := fun φ => (toDual ℝ Pos).symm φ
      map_add' := fun x y => map_add _ x y
      map_smul' := fun c x => by simp } with hS
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => -S (R (fderiv ℝ (pts_logf f) q))) q :=
    ((S.comp R).contDiff.contDiffAt.comp q ((pts_logf_at hf hq).fderiv_right (by exact_mod_cast le_rfl))).neg
  refine h1.congr_of_eventuallyEq ?_
  have : ∀ᶠ q' : ℝ × Phase in 𝓝 q, q'.1 ∈ paddedWindow T pad :=
    (continuous_fst.tendsto q).eventually ((show IsOpen (paddedWindow T pad) from isOpen_Ioo).mem_nhds hq)
  filter_upwards [this] with q' hq'
  exact pts_scr_eq hf hq'

theorem pts_scr_slice (hf : BaseData T pad Cf cf f) {t : ℝ} (ht : t ∈ paddedWindow T pad) : ContDiff ℝ (⊤ : ℕ∞) (score f t) := by
  refine contDiff_iff_contDiffAt.2 (fun z => ?_)
  have h := pts_scr_at hf (q := (t, z)) ht
  exact h.comp (f := fun z : Phase => ((t, z) : ℝ × Phase)) z (contDiffAt_const.prodMk contDiffAt_id)

theorem pts_slice_fderiv (hf : BaseData T pad Cf cf f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    fderiv ℝ (score f t) z = (fderiv ℝ (pts_scr f) (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ Phase) := by
  have h := ((pts_scr_at hf (q := (t, z)) ht).differentiableAt (by simp)).hasFDerivAt
  exact (h.comp (f := fun z : Phase => ((t, z) : ℝ × Phase)) z
    ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))).fderiv


/-- The Vlasov equation for `log f`. -/
theorem pts_vlasov (hf : BaseData T pad Cf cf f) {q : ℝ × Phase} (hq : q.1 ∈ paddedWindow T pad) :
    fderiv ℝ (pts_logf f) q (1, (q.2.2, 0)) = inner ℝ (pts_scr f q) (E f q.1 q.2.1) := by
  have hd : DifferentiableAt ℝ (fun p : ℝ × Phase => f p.1 p.2) q :=
    (hf.smooth.contDiffAt (pts_W_open.mem_nhds ⟨hq, mem_univ _⟩)).differentiableAt (by simp)
  have hlog : fderiv ℝ (pts_logf f) q = (f q.1 q.2)⁻¹ • fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) q :=
    (hd.hasFDerivAt.log (hf.positive q.1 hq q.2).ne').fderiv
  have h0 : fderiv ℝ (pts_logf f) q (1, (q.2.2, E f q.1 q.2.1)) = 0 := by
    rw [hlog, _root_.smul_apply, hf.equation q.1 hq q.2, smul_zero]
  have e : ((1, (q.2.2, E f q.1 q.2.1)) : ℝ × Phase) = (1, (q.2.2, 0)) + pts_dv (E f q.1 q.2.1) := by
    have : pts_dv (E f q.1 q.2.1) = (0, (0, E f q.1 q.2.1)) := rfl
    rw [this]; simp
  rw [e, map_add, pts_logf_dv hf hq] at h0
  linarith

/-- The velocity Hessian of the Vlasov equation: the free derivative of `D_v score`. -/
theorem pts_scr_free (hf : BaseData T pad Cf cf f) {q : ℝ × Phase} (hq : q.1 ∈ paddedWindow T pad) (α β : Pos) :
    inner ℝ (fderiv ℝ (fderiv ℝ (pts_scr f)) q (1, (q.2.2, 0)) (pts_dv α)) β =
      -(inner ℝ (fderiv ℝ (fderiv ℝ (pts_scr f)) q (pts_dv α) (pts_dv β)) (E f q.1 q.2.1) +
        inner ℝ (fderiv ℝ (pts_scr f) q (0, (α, 0))) β + inner ℝ (fderiv ℝ (pts_scr f) q (0, (β, 0))) α) := by
  -- derivatives along lines
  have hline : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : ℝ × Phase → F) (p Y : ℝ × Phase),
      DifferentiableAt ℝ G p → HasDerivAt (fun s : ℝ => G (p + s • Y)) (fderiv ℝ G p Y) 0 := by
    intro F _ _ G p Y hG
    have h1 : HasDerivAt (fun s : ℝ => p + s • Y) Y 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const Y).const_add p
    have h2 : HasFDerivAt G (fderiv ℝ G p) (p + (0:ℝ) • Y) := by rw [zero_smul, add_zero]; exact hG.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hstay : ∀ (p : ℝ × Phase) (b : Pos) (s : ℝ), (p + s • pts_dv b).1 = p.1 ∧ (p + s • pts_dv b).2.1 = p.2.1 ∧
      (p + s • pts_dv b).2.2 = p.2.2 + s • b := by
    intro p b s
    have : pts_dv b = (0, (0, b)) := rfl
    rw [this]; simp
  have hA : ∀ p : ℝ × Phase, p.1 ∈ paddedWindow T pad → DifferentiableAt ℝ (pts_scr f) p :=
    fun p hp => (pts_scr_at hf hp).differentiableAt (by simp)
  have hL : ∀ p : ℝ × Phase, p.1 ∈ paddedWindow T pad → DifferentiableAt ℝ (fderiv ℝ (pts_logf f)) p :=
    fun p hp => ((pts_logf_at hf hp).fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_rfl)).differentiableAt (by simp)
  have hDA : ∀ p : ℝ × Phase, p.1 ∈ paddedWindow T pad → DifferentiableAt ℝ (fderiv ℝ (pts_scr f)) p :=
    fun p hp => ((pts_scr_at hf hp).fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_rfl)).differentiableAt (by simp)
  have hev : ∀ (p : ℝ × Phase), p.1 ∈ paddedWindow T pad → ∀ᶠ p' in 𝓝 p, p'.1 ∈ paddedWindow T pad := fun p hp =>
    (continuous_fst.tendsto p).eventually ((show IsOpen (paddedWindow T pad) from isOpen_Ioo).mem_nhds hp)
  -- the second derivative of `log f` with one velocity direction
  have hmix : ∀ p : ℝ × Phase, p.1 ∈ paddedWindow T pad → ∀ (Y : ℝ × Phase) (b : Pos),
      fderiv ℝ (fderiv ℝ (pts_logf f)) p (pts_dv b) Y = -inner ℝ (fderiv ℝ (pts_scr f) p Y) b := by
    intro p hp Y b
    have hsym : IsSymmSndFDerivAt ℝ (pts_logf f) p :=
      (pts_logf_at hf hp).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    rw [hsym.eq]
    have h1 := (hL p hp).hasFDerivAt.clm_apply (hasFDerivAt_const (pts_dv b) p)
    have h2 := ((hA p hp).hasFDerivAt.inner ℝ (hasFDerivAt_const b p)).neg
    have e : (fun p => fderiv ℝ (pts_logf f) p (pts_dv b)) =ᶠ[𝓝 p] fun p => -inner ℝ (pts_scr f p) b := by
      filter_upwards [hev p hp] with p' hp'
      exact pts_logf_dv hf hp' b
    have h3 := congrArg (fun φ : ℝ × Phase →L[ℝ] ℝ => φ Y) (h1.unique (h2.congr_of_eventuallyEq e))
    simpa [fderivInnerCLM_apply] using h3
  -- one velocity derivative
  have hone : ∀ p : ℝ × Phase, p.1 ∈ paddedWindow T pad →
      -inner ℝ (fderiv ℝ (pts_scr f) p (1, (p.2.2, 0))) β + fderiv ℝ (pts_logf f) p (0, (β, 0)) =
        inner ℝ (fderiv ℝ (pts_scr f) p (pts_dv β)) (E f p.1 p.2.1) := by
    intro p hp
    set Z : ℝ × Phase := (0, (β, 0)) with hZ
    set X : ℝ × Phase := (1, (p.2.2, 0)) with hX
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ (pts_logf f) (p + s • pts_dv β) (X + s • Z))
        (fderiv ℝ (fderiv ℝ (pts_logf f)) p (pts_dv β) X + fderiv ℝ (pts_logf f) p Z) 0 := by
      have ha := hline (fderiv ℝ (pts_logf f)) p (pts_dv β) (hL p hp)
      have hb : HasDerivAt (fun s : ℝ => X + s • Z) Z 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const Z).const_add X
      have h := ha.clm_apply hb
      simpa using h
    have h2 : HasDerivAt (fun s : ℝ => inner ℝ (pts_scr f (p + s • pts_dv β)) (E f p.1 p.2.1))
        (inner ℝ (fderiv ℝ (pts_scr f) p (pts_dv β)) (E f p.1 p.2.1)) 0 := by
      have h := (hline (pts_scr f) p (pts_dv β) (hA p hp)).inner ℝ (hasDerivAt_const (0:ℝ) (E f p.1 p.2.1))
      simpa using h
    have e : (fun s : ℝ => fderiv ℝ (pts_logf f) (p + s • pts_dv β) (X + s • Z)) =
        fun s => inner ℝ (pts_scr f (p + s • pts_dv β)) (E f p.1 p.2.1) := by
      funext s
      obtain ⟨s1, s2, s3⟩ := hstay p β s
      have hv := pts_vlasov hf (q := p + s • pts_dv β) (by rw [s1]; exact hp)
      rw [s1, s2, s3] at hv
      have e' : X + s • Z = (1, (p.2.2 + s • β, 0)) := by
        rw [hX, hZ]; simp
      rw [e']; exact hv
    rw [e] at h1
    rw [← h1.unique h2, hmix p hp]
  -- the second velocity derivative
  set X : ℝ × Phase := (1, (q.2.2, 0)) with hX
  set Z : ℝ × Phase := (0, (α, 0)) with hZ
  have h1 : HasDerivAt (fun s : ℝ => -inner ℝ (fderiv ℝ (pts_scr f) (q + s • pts_dv α) (X + s • Z)) β +
        fderiv ℝ (pts_logf f) (q + s • pts_dv α) (0, (β, 0)))
      (-inner ℝ (fderiv ℝ (fderiv ℝ (pts_scr f)) q (pts_dv α) X + fderiv ℝ (pts_scr f) q Z) β +
        fderiv ℝ (fderiv ℝ (pts_logf f)) q (pts_dv α) (0, (β, 0))) 0 := by
    have ha := hline (fderiv ℝ (pts_scr f)) q (pts_dv α) (hDA q hq)
    have hb : HasDerivAt (fun s : ℝ => X + s • Z) Z 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const Z).const_add X
    have h3 := ((ha.clm_apply hb).inner ℝ (hasDerivAt_const (0:ℝ) β)).neg
    have h4 := (hline (fderiv ℝ (pts_logf f)) q (pts_dv α) (hL q hq)).clm_apply (hasDerivAt_const (0:ℝ) ((0, (β, 0)) : ℝ × Phase))
    refine (h3.add h4).congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun s : ℝ => inner ℝ (fderiv ℝ (pts_scr f) (q + s • pts_dv α) (pts_dv β)) (E f q.1 q.2.1))
      (inner ℝ (fderiv ℝ (fderiv ℝ (pts_scr f)) q (pts_dv α) (pts_dv β)) (E f q.1 q.2.1)) 0 := by
    have h := ((hline (fderiv ℝ (pts_scr f)) q (pts_dv α) (hDA q hq)).clm_apply
      (hasDerivAt_const (0:ℝ) (pts_dv β))).inner ℝ (hasDerivAt_const (0:ℝ) (E f q.1 q.2.1))
    simpa using h
  have e : (fun s : ℝ => -inner ℝ (fderiv ℝ (pts_scr f) (q + s • pts_dv α) (X + s • Z)) β +
        fderiv ℝ (pts_logf f) (q + s • pts_dv α) (0, (β, 0))) =
      fun s => inner ℝ (fderiv ℝ (pts_scr f) (q + s • pts_dv α) (pts_dv β)) (E f q.1 q.2.1) := by
    funext s
    obtain ⟨s1, s2, s3⟩ := hstay q α s
    have h := hone (q + s • pts_dv α) (by rw [s1]; exact hq)
    rw [s1, s2, s3] at h
    have e' : X + s • Z = (1, (q.2.2 + s • α, 0)) := by
      rw [hX, hZ]; simp
    rw [e']; exact h
  rw [e] at h1
  have h3 := h1.unique h2
  rw [hmix q hq, inner_add_left] at h3
  have hsymA : IsSymmSndFDerivAt ℝ (pts_scr f) q :=
    (pts_scr_at hf hq).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  rw [hsymA.eq]
  linarith


/-! ## Bounds of base data -/

theorem pts_score_d1 {t : ℝ} (hf : BaseData T pad Cf cf f) (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖fderiv ℝ (score f t) z‖ ≤ Cf := by
  rw [← norm_iteratedFDeriv_one]; exact hf.score_derivatives t ht z 1 le_rfl (by norm_num)

theorem pts_score_d2 {t : ℝ} (hf : BaseData T pad Cf cf f) (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖fderiv ℝ (fderiv ℝ (score f t)) z‖ ≤ Cf := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact hf.score_derivatives t ht z 2 (by norm_num) (by norm_num)

theorem pts_E_bound {t : ℝ} (hf : BaseData T pad Cf cf f) (ht : t ∈ paddedWindow T pad) (x : Pos) :
    ‖E f t x‖ ≤ Cf := by
  have h := hf.field_derivatives t ht (x, 0) 0 (by norm_num)
  rwa [norm_iteratedFDeriv_zero] at h

theorem pts_dscr_at {q : ℝ × Phase} (hf : BaseData T pad Cf cf f) (hq : q.1 ∈ paddedWindow T pad) :
    DifferentiableAt ℝ (fderiv ℝ (pts_scr f)) q :=
  ((pts_scr_at hf hq).fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_rfl)).differentiableAt (by simp)

/-- The transported velocity Hessian of the score is bounded by `Cf ^ 2 + 2 Cf`. -/
theorem pts_comp_bound {t : ℝ} (hf : BaseData T pad Cf cf f) (ht : t ∈ paddedWindow T pad) (x v : Pos) :
    ‖(fderiv ℝ (fderiv ℝ (pts_scr f)) (t, (x, v)) (1, (v, 0))).comp pts_dv‖ ≤ Cf ^ 2 + 2 * Cf := by
  have hCf : 0 < Cf := hf.C_pos
  have hd1 : ∀ a : Pos, fderiv ℝ (pts_scr f) (t, (x, v)) (0, (a, 0)) = fderiv ℝ (score f t) (x, v) (a, 0) := by
    intro a
    rw [pts_slice_fderiv hf ht (x, v)]; rfl
  have hd2 : ∀ a b : Pos, fderiv ℝ (fderiv ℝ (pts_scr f)) (t, (x, v)) (pts_dv a) (pts_dv b) =
      fderiv ℝ (fderiv ℝ (score f t)) (x, v) (0, a) (0, b) := by
    intro a b
    have e1 : fderiv ℝ (score f t) = fun z => (fderiv ℝ (pts_scr f) (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ Phase) :=
      funext (pts_slice_fderiv hf ht)
    have h1 : HasFDerivAt (fun z : Phase => ((t, z) : ℝ × Phase)) (ContinuousLinearMap.inr ℝ ℝ Phase) (x, v) :=
      (hasFDerivAt_const t ((x, v) : Phase)).prodMk (hasFDerivAt_id ((x, v) : Phase))
    have h2 := (pts_dscr_at (q := (t, (x, v))) hf ht).hasFDerivAt.comp (f := fun z : Phase => ((t, z) : ℝ × Phase)) (x, v) h1
    have h3 := ((ContinuousLinearMap.compL ℝ Phase (ℝ × Phase) Pos).flip
      (ContinuousLinearMap.inr ℝ ℝ Phase)).hasFDerivAt.comp (x, v) h2
    have h4 : HasFDerivAt (fderiv ℝ (score f t)) (((ContinuousLinearMap.compL ℝ Phase (ℝ × Phase) Pos).flip
        (ContinuousLinearMap.inr ℝ ℝ Phase)).comp ((fderiv ℝ (fderiv ℝ (pts_scr f)) (t, (x, v))).comp
        (ContinuousLinearMap.inr ℝ ℝ Phase))) (x, v) := by
      rw [e1]; exact h3
    rw [h4.fderiv]
    rfl
  have hA : ∀ a : Pos, ‖((a, 0) : Phase)‖ = ‖a‖ := fun a => by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  have hB : ∀ a : Pos, ‖((0, a) : Phase)‖ = ‖a‖ := fun a => by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  have hPs : ∀ w : Phase, ‖fderiv ℝ (score f t) (x, v) w‖ ≤ Cf * ‖w‖ := fun w =>
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (pts_score_d1 hf ht (x, v)) (norm_nonneg _))
  have hDs : ∀ a b : Phase, ‖fderiv ℝ (fderiv ℝ (score f t)) (x, v) a b‖ ≤ Cf * ‖a‖ * ‖b‖ := fun a b =>
    (fderiv ℝ (fderiv ℝ (score f t)) (x, v)).le_of_opNorm₂_le_of_le (pts_score_d2 hf ht (x, v)) le_rfl le_rfl
  have hbil : ∀ α β : Pos, |inner ℝ ((fderiv ℝ (fderiv ℝ (pts_scr f)) (t, (x, v)) (1, (v, 0))) (pts_dv α)) β| ≤
      (Cf ^ 2 + 2 * Cf) * ‖α‖ * ‖β‖ := by
    intro α β
    have h := pts_scr_free hf (q := (t, (x, v))) ht α β
    dsimp only at h
    rw [hd2 α β, hd1 α, hd1 β] at h
    rw [h, abs_neg]
    have hX : |inner ℝ (fderiv ℝ (fderiv ℝ (score f t)) (x, v) (0, α) (0, β)) (E f t x)| ≤
        Cf * ‖α‖ * ‖β‖ * Cf := by
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ (pts_E_bound hf ht x) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hCf.le (norm_nonneg _)) (norm_nonneg _)))
      have := hDs (0, α) (0, β)
      rw [hB, hB] at this
      exact this
    have hY : |inner ℝ (fderiv ℝ (score f t) (x, v) (α, 0)) β| ≤ Cf * ‖α‖ * ‖β‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right ((hPs _).trans (mul_le_mul_of_nonneg_left (hA α).le hCf.le)) (norm_nonneg _)).trans
        (le_of_eq (by ring))
    have hZ : |inner ℝ (fderiv ℝ (score f t) (x, v) (β, 0)) α| ≤ Cf * ‖β‖ * ‖α‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right ((hPs _).trans (mul_le_mul_of_nonneg_left (hA β).le hCf.le)) (norm_nonneg _)).trans
        (le_of_eq (by ring))
    refine (abs_add_three _ _ _).trans ?_
    have e : (Cf ^ 2 + 2 * Cf) * ‖α‖ * ‖β‖ = Cf * ‖α‖ * ‖β‖ * Cf + Cf * ‖α‖ * ‖β‖ + Cf * ‖β‖ * ‖α‖ := by ring
    rw [e]
    have := add_le_add (add_le_add hX hY) hZ
    simpa using this
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (sq_nonneg _) (by linarith)) (fun α => ?_)
  have h := hbil α ((fderiv ℝ (fderiv ℝ (pts_scr f)) (t, (x, v)) (1, (v, 0))) (pts_dv α))
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity)] at h
  rcases eq_or_lt_of_le (norm_nonneg ((fderiv ℝ (fderiv ℝ (pts_scr f)) (t, (x, v)) (1, (v, 0))) (pts_dv α))) with h0 | hpos
  · rw [ContinuousLinearMap.comp_apply, ← h0]
    exact mul_nonneg (add_nonneg (sq_nonneg _) (by linarith)) (norm_nonneg _)
  · rw [ContinuousLinearMap.comp_apply]
    refine le_of_mul_le_mul_right ?_ hpos
    nlinarith [h]

/-- The clause `free` of the potential data, for the velocity field `score f - γ z.2`:
the transport of the derivative of the velocity field is bounded uniformly. -/
theorem pts_free_bound {t : ℝ} (hf : BaseData T pad Cf cf f) (ht : t ∈ paddedWindow T pad) (γ : ℝ) (x v : Pos) :
    ‖deriv (fun τ : ℝ => fderiv ℝ (fun w : Pos => score f (t + τ) (x + τ • v, w) - γ • w) v) 0‖ ≤
      Cf ^ 2 + 2 * Cf := by
  set Φ : ℝ → ℝ × Phase := fun τ => (t + τ, (x + τ • v, v)) with hΦdef
  have hΦd : HasDerivAt Φ (1, (v, 0)) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => t + τ) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add t
    have h2 : HasDerivAt (fun τ : ℝ => x + τ • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    exact h1.prodMk (h2.prodMk (hasDerivAt_const (0 : ℝ) v))
  have hΦ0 : Φ 0 = (t, (x, v)) := by simp [hΦdef]
  have hopen : IsOpen {τ : ℝ | t + τ ∈ paddedWindow T pad} :=
    (show IsOpen (paddedWindow T pad) from isOpen_Ioo).preimage (continuous_const.add continuous_id)
  have hnhd : ∀ᶠ τ in 𝓝 (0 : ℝ), t + τ ∈ paddedWindow T pad := hopen.mem_nhds (by simpa using ht)
  have hD : HasDerivAt (fun τ => fderiv ℝ (pts_scr f) (Φ τ))
      (fderiv ℝ (fderiv ℝ (pts_scr f)) (t, (x, v)) (1, (v, 0))) 0 := by
    have h := (pts_dscr_at (q := Φ 0) hf (by simpa [hΦdef] using ht)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hΦd
    rw [hΦ0] at h
    exact h
  have hEq : (fun τ : ℝ => fderiv ℝ (fun w : Pos => score f (t + τ) (x + τ • v, w) - γ • w) v) =ᶠ[𝓝 0]
      (fun τ : ℝ => (fderiv ℝ (pts_scr f) (Φ τ)).comp pts_dv - γ • ContinuousLinearMap.id ℝ Pos) := by
    filter_upwards [hnhd] with τ hτ
    have hA : DifferentiableAt ℝ (pts_scr f) (Φ τ) := (pts_scr_at hf (q := Φ τ) hτ).differentiableAt (by simp)
    have hg : HasFDerivAt (fun w : Pos => ((t + τ, (x + τ • v, w)) : ℝ × Phase)) pts_dv v :=
      ((hasFDerivAt_const (t + τ) v).prodMk ((hasFDerivAt_const (x + τ • v) v).prodMk (hasFDerivAt_id v))).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    have hs := hA.hasFDerivAt.comp v hg
    have hsub := hs.sub ((hasFDerivAt_id v).const_smul γ)
    exact hsub.fderiv
  have hcomp : HasDerivAt (fun τ : ℝ => (fderiv ℝ (pts_scr f) (Φ τ)).comp pts_dv)
      ((fderiv ℝ (fderiv ℝ (pts_scr f)) (t, (x, v)) (1, (v, 0))).comp pts_dv) 0 := by
    have h := hD.clm_comp (hasDerivAt_const (0 : ℝ) pts_dv)
    simpa using h
  have hLc := hcomp.sub_const (γ • ContinuousLinearMap.id ℝ Pos)
  have hfin := hLc.congr_of_eventuallyEq hEq
  rw [hfin.deriv]
  exact pts_comp_bound hf ht x v

end ChaosF
