module
public import RepulsiveChaos.Blocks.Scaling.Score.Bounds

@[expose] public section
namespace RepulsiveChaos.ScoreSplit
open MeasureTheory Set

/-- The log-density is `C⁴` near points of the window, with `log f` differentiable there. -/
theorem log_contDiffAt {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ContDiffAt ℝ 4 (fun p : ℝ × Phase => Real.log (f p.1 p.2)) (t, z) := by
  have hU : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hFne : ∀ p ∈ paddedWindow T pad ×ˢ (univ : Set Phase), f p.1 p.2 ≠ 0 :=
    fun p hp => (hf.positive p.1 hp.1 p.2).ne'
  have hL := hf.smooth.log hFne
  exact hL.contDiffAt (hU.mem_nhds ⟨ht, mem_univ _⟩)

/-- (SC10) The equation for `log f`: `D(log f)(t,z)(1,(z.2, E f t z.1)) = 0`. -/
theorem log_equation {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) (t, z) (1, (z.2, E f t z.1)) = 0 := by
  have hU : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hF : DifferentiableAt ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) :=
    (hf.smooth.contDiffAt (hU.mem_nhds ⟨ht, mem_univ _⟩)).differentiableAt (by norm_num)
  have hpos : (fun p : ℝ × Phase => f p.1 p.2) (t, z) ≠ 0 := (hf.positive t ht z).ne'
  have hL := (hF.hasFDerivAt).log hpos
  rw [hL.fderiv]
  simp [hf.equation t ht z]

/-- (SC11) First differentiation in `v`: `D²L(t,z)[(0,(0,k)), X] + DL(t,z)[(0,(k,0))] = 0`. -/
theorem log_vderiv1 {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) (k : Pos) :
    fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))) (t, z) (0, (0, k)) (1, (z.2, E f t z.1)) +
      fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) (t, z) (0, (k, 0)) = 0 := by
  set Lf : ℝ × Phase → ℝ := fun p => Real.log (f p.1 p.2) with hLf
  have hLc : ContDiffAt ℝ 4 Lf (t, z) := log_contDiffAt hf ht z
  have hD : DifferentiableAt ℝ (fderiv ℝ Lf) (t, z) :=
    (hLc.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  set lk : Pos →L[ℝ] (ℝ × Phase) := (ContinuousLinearMap.inr ℝ ℝ Phase).comp
    (ContinuousLinearMap.inr ℝ Pos Pos) with hlkdef
  have hline : HasFDerivAt (fun w : Pos => ((t, (z.1, w)) : ℝ × Phase)) lk z.2 := by
    refine ((hasFDerivAt_const t z.2).prodMk ((hasFDerivAt_const z.1 z.2).prodMk
      (hasFDerivAt_id z.2))).congr_fderiv ?_
    ext v <;> simp [hlkdef]
  have hc : HasFDerivAt (fun w : Pos => fderiv ℝ Lf (t, (z.1, w)))
      ((fderiv ℝ (fderiv ℝ Lf) (t, z)).comp lk) z.2 := by
    have hD' : HasFDerivAt (fderiv ℝ Lf) (fderiv ℝ (fderiv ℝ Lf) (t, z)) (t, (z.1, z.2)) :=
      hD.hasFDerivAt
    exact HasFDerivAt.comp (f := fun w : Pos => ((t, (z.1, w)) : ℝ × Phase)) z.2 hD' hline
  have hu : HasFDerivAt (fun w : Pos => ((1 : ℝ), (w, E f t z.1)) : Pos → ℝ × Phase)
      (((0 : Pos →L[ℝ] ℝ)).prod ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos))) z.2 :=
    (hasFDerivAt_const (1 : ℝ) z.2).prodMk
      ((hasFDerivAt_id z.2).prodMk (hasFDerivAt_const (E f t z.1) z.2))
  have hcl := hc.clm_apply hu
  have hzero : (fun w : Pos => fderiv ℝ Lf (t, (z.1, w)) ((1 : ℝ), (w, E f t z.1)))
      = fun _ => (0 : ℝ) := by
    funext w
    exact log_equation hf ht (z.1, w)
  have hz : HasFDerivAt (fun w : Pos => fderiv ℝ Lf (t, (z.1, w)) ((1 : ℝ), (w, E f t z.1)))
      (0 : Pos →L[ℝ] ℝ) z.2 := by
    rw [hzero]
    exact hasFDerivAt_const (0 : ℝ) z.2
  have h0 := congrArg (fun L => L k) (hcl.unique hz)
  simp [hlkdef] at h0
  rw [add_comm]
  exact h0

/-- (SC12) Second differentiation in `v`: for `h k : Pos`,
`D³L[h̃,k̃,X] + D²L[k̃, ĥ] + D²L[h̃, k̂] = 0`. -/
theorem log_vderiv2 {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) (h k : Pos) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)))) (t, z) (0, (0, h)) (0, (0, k)) (1, (z.2, E f t z.1)) +
      fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))) (t, z) (0, (0, k)) (0, (h, 0)) +
      fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))) (t, z) (0, (0, h)) (0, (k, 0)) = 0 := by
  set Lf : ℝ × Phase → ℝ := fun p => Real.log (f p.1 p.2) with hLf
  have hLc : ContDiffAt ℝ 4 Lf (t, z) := log_contDiffAt hf ht z
  have hD : DifferentiableAt ℝ (fderiv ℝ Lf) (t, z) :=
    (hLc.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ Lf)) (t, z) :=
    ((hLc.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)).differentiableAt
      (by norm_num)
  set lk : Pos →L[ℝ] (ℝ × Phase) := (ContinuousLinearMap.inr ℝ ℝ Phase).comp
    (ContinuousLinearMap.inr ℝ Pos Pos) with hlkdef
  have hline : HasFDerivAt (fun w : Pos => ((t, (z.1, w)) : ℝ × Phase)) lk z.2 := by
    refine ((hasFDerivAt_const t z.2).prodMk ((hasFDerivAt_const z.1 z.2).prodMk
      (hasFDerivAt_id z.2))).congr_fderiv ?_
    ext v <;> simp [hlkdef]
  have hc1 : HasFDerivAt (fun w : Pos => fderiv ℝ Lf (t, (z.1, w)))
      ((fderiv ℝ (fderiv ℝ Lf) (t, z)).comp lk) z.2 := by
    have hD' : HasFDerivAt (fderiv ℝ Lf) (fderiv ℝ (fderiv ℝ Lf) (t, z)) (t, (z.1, z.2)) :=
      hD.hasFDerivAt
    exact HasFDerivAt.comp (f := fun w : Pos => ((t, (z.1, w)) : ℝ × Phase)) z.2 hD' hline
  have hc2 : HasFDerivAt (fun w : Pos => fderiv ℝ (fderiv ℝ Lf) (t, (z.1, w)))
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ Lf)) (t, z)).comp lk) z.2 := by
    have hD2' : HasFDerivAt (fderiv ℝ (fderiv ℝ Lf)) (fderiv ℝ (fderiv ℝ (fderiv ℝ Lf)) (t, z))
        (t, (z.1, z.2)) := hD2.hasFDerivAt
    exact HasFDerivAt.comp (f := fun w : Pos => ((t, (z.1, w)) : ℝ × Phase)) z.2 hD2' hline
  have hu : HasFDerivAt (fun w : Pos => ((1 : ℝ), (w, E f t z.1)) : Pos → ℝ × Phase)
      (((0 : Pos →L[ℝ] ℝ)).prod ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos))) z.2 :=
    (hasFDerivAt_const (1 : ℝ) z.2).prodMk
      ((hasFDerivAt_id z.2).prodMk (hasFDerivAt_const (E f t z.1) z.2))
  have hB := hc2.clm_apply (hasFDerivAt_const (((0 : ℝ), ((0 : Pos), k)) : ℝ × Phase) z.2)
  have hΨ := hB.clm_apply hu
  have hR := hc1.clm_apply (hasFDerivAt_const (((0 : ℝ), (k, (0 : Pos))) : ℝ × Phase) z.2)
  have hsum := hΨ.add hR
  have hzero : (fun w : Pos => fderiv ℝ (fderiv ℝ Lf) (t, (z.1, w)) (0, (0, k)) ((1 : ℝ), (w, E f t z.1))
      + fderiv ℝ Lf (t, (z.1, w)) (0, (k, 0))) = fun _ => (0 : ℝ) := by
    funext w
    exact log_vderiv1 hf ht (z.1, w) k
  have hz : HasFDerivAt (fun w : Pos => fderiv ℝ (fderiv ℝ Lf) (t, (z.1, w)) (0, (0, k)) ((1 : ℝ), (w, E f t z.1))
      + fderiv ℝ Lf (t, (z.1, w)) (0, (k, 0))) (0 : Pos →L[ℝ] ℝ) z.2 := by
    rw [hzero]
    exact hasFDerivAt_const (0 : ℝ) z.2
  have h0 := congrArg (fun L => L h) (hsum.unique hz)
  simp [hlkdef] at h0
  linarith

/-- Symmetry of the second derivative of a `C⁴` function at a point. -/
theorem d2_symm_at {Lf : ℝ × Phase → ℝ} {p : ℝ × Phase} (hLc : ContDiffAt ℝ 4 Lf p)
    (a b : ℝ × Phase) :
    fderiv ℝ (fderiv ℝ Lf) p a b = fderiv ℝ (fderiv ℝ Lf) p b a :=
  hLc.isSymmSndFDerivAt (by simp; norm_num) a b

/-- Symmetry of the third derivative in its first two slots. -/
theorem d3_symm12 {Lf : ℝ × Phase → ℝ} {p : ℝ × Phase} (hLc : ContDiffAt ℝ 4 Lf p)
    (a b c : ℝ × Phase) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ Lf)) p a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ Lf)) p b a c := by
  have hG : ContDiffAt ℝ 3 (fderiv ℝ Lf) p := hLc.fderiv_right (m := 3) (by norm_num)
  have hs := hG.isSymmSndFDerivAt (by simp; norm_num)
  rw [hs a b]

/-- Symmetry of the third derivative in its last two slots. -/
theorem d3_symm23 {Lf : ℝ × Phase → ℝ} {p : ℝ × Phase} (hLc : ContDiffAt ℝ 4 Lf p)
    (a b c : ℝ × Phase) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ Lf)) p a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ Lf)) p a c b := by
  have hev : ∀ᶠ q in nhds p, ∀ u v, fderiv ℝ (fderiv ℝ Lf) q u v = fderiv ℝ (fderiv ℝ Lf) q v u := by
    filter_upwards [hLc.eventually (by simp)] with q hq
    intro u v
    exact hq.isSymmSndFDerivAt (by simp; norm_num) u v
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ Lf)) p :=
    ((hLc.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)).differentiableAt
      (by norm_num)
  have hfun : (fun q => fderiv ℝ (fderiv ℝ Lf) q b c) =ᶠ[nhds p]
      (fun q => fderiv ℝ (fderiv ℝ Lf) q c b) := hev.mono (fun q hq => hq b c)
  have e1 := (hD2.hasFDerivAt.clm_apply (hasFDerivAt_const b p)).clm_apply (hasFDerivAt_const c p)
  have e2 := (hD2.hasFDerivAt.clm_apply (hasFDerivAt_const c p)).clm_apply (hasFDerivAt_const b p)
  have key : fderiv ℝ (fun q => fderiv ℝ (fderiv ℝ Lf) q b c) p
      = fderiv ℝ (fun q => fderiv ℝ (fderiv ℝ Lf) q c b) p := hfun.fderiv_eq
  rw [e1.fderiv, e2.fderiv] at key
  have := congrArg (fun L : (ℝ × Phase) →L[ℝ] ℝ => L a) key
  simp at this
  exact this

/-- Joint smoothness of the score on the window (at points with time in the window). -/
theorem sj_contDiffAt {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {q : ℝ × Phase} (hq : q.1 ∈ paddedWindow T pad) :
    ContDiffAt ℝ 3 (fun p : ℝ × Phase => score f p.1 p.2) q := by
  have hU : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  exact (outer_score_smooth hf).contDiffAt (hU.mem_nhds ⟨hq, mem_univ _⟩)

/-- Near a point with time in the window, the time stays in the window. -/
theorem window_nhds {T pad : ℝ} {q : ℝ × Phase} (hq : q.1 ∈ paddedWindow T pad) :
    ∀ᶠ p in nhds q, p.1 ∈ paddedWindow T pad :=
  (continuous_fst.continuousAt).eventually_mem (isOpen_Ioo.mem_nhds hq)

/-- The velocity line `v ↦ (t,(a,v))` has derivative `tp_velInj`. -/
theorem hasFDerivAt_tp_line (t : ℝ) (a w : Pos) :
    HasFDerivAt (fun v : Pos => ((t, (a, v)) : ℝ × Phase)) tp_velInj w := by
  refine ((hasFDerivAt_const t w).prodMk ((hasFDerivAt_const a w).prodMk (hasFDerivAt_id w))).congr_fderiv ?_
  ext v <;> simp [tp_velInj]

/-- The position line `x ↦ (t,(x,v))`. -/
theorem hasFDerivAt_x_line (t : ℝ) (v x : Pos) :
    HasFDerivAt (fun u : Pos => ((t, (u, v)) : ℝ × Phase)) ((ContinuousLinearMap.inr ℝ ℝ Phase).comp
      (ContinuousLinearMap.inl ℝ Pos Pos)) x := by
  refine ((hasFDerivAt_const t x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))).congr_fderiv ?_
  ext u <;> simp

/-- The score identity `⟨s(q), k⟩ = -DL(q)(0,(0,k))` on the window. -/
theorem score_inner_eq {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {q : ℝ × Phase} (hq : q.1 ∈ paddedWindow T pad) (k : Pos) :
    inner ℝ (score f q.1 q.2) k = -(fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) q) (tp_velInj k) := by
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) (q.1, q.2) :=
    (log_contDiffAt hf hq q.2).differentiableAt (by norm_num)
  rw [tp_score_eq_fderiv f q.1 q.2 hdiff, inner_neg_left, InnerProductSpace.toDual_symm_apply]
  rfl

/-- The score Hessian is the velocity-derivative of the joint score. -/
theorem scoreHess_eq_fderiv {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {q : ℝ × Phase} (hq : q.1 ∈ paddedWindow T pad) :
    scoreHess f q = (fderiv ℝ (fun p : ℝ × Phase => score f p.1 p.2) q).comp tp_velInj := by
  have hS : HasFDerivAt (fun p : ℝ × Phase => score f p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Phase => score f p.1 p.2) (q.1, q.2)) (q.1, q.2) :=
    ((sj_contDiffAt hf hq).differentiableAt (by norm_num)).hasFDerivAt
  have hline : HasFDerivAt (fun w : Phase => ((q.1, w) : ℝ × Phase)) (ContinuousLinearMap.inr ℝ ℝ Phase) q.2 := by
    refine ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)).congr_fderiv ?_
    ext v <;> simp
  have hc := hS.comp q.2 hline
  have hfd : fderiv ℝ (score f q.1) q.2
      = (fderiv ℝ (fun p : ℝ × Phase => score f p.1 p.2) q).comp (ContinuousLinearMap.inr ℝ ℝ Phase) :=
    hc.fderiv
  show (fderiv ℝ (score f q.1) q.2).comp (ContinuousLinearMap.inr ℝ Pos Pos) = _
  rw [hfd, ContinuousLinearMap.comp_assoc]
  rfl

/-- The score Hessian is differentiable near a point with time in the window. -/
theorem scoreHess_differentiableAt {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {q : ℝ × Phase} (hq : q.1 ∈ paddedWindow T pad) :
    ∃ D : (ℝ × Phase) →L[ℝ] (Pos →L[ℝ] Pos), HasFDerivAt (scoreHess f) D q := by
  have hDS : DifferentiableAt ℝ (fderiv ℝ (fun p : ℝ × Phase => score f p.1 p.2)) q :=
    ((sj_contDiffAt hf hq).fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hc := hDS.hasFDerivAt.clm_comp (hasFDerivAt_const tp_velInj q)
  refine ⟨_, hc.congr_of_eventuallyEq ?_⟩
  filter_upwards [window_nhds hq] with p hp
  exact scoreHess_eq_fderiv hf hp

/-- Pairing of the score Hessian with `k`, expressed through `D²L`. -/
theorem scoreHess_inner_eq {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {q : ℝ × Phase} (hq : q.1 ∈ paddedWindow T pad) (h k : Pos) :
    inner ℝ (scoreHess f q h) k =
      -(fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))) q (tp_velInj h)) (tp_velInj k) := by
  have hLc : ContDiffAt ℝ 4 (fun p : ℝ × Phase => Real.log (f p.1 p.2)) q := log_contDiffAt hf hq q.2
  have hDL : DifferentiableAt ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))) q :=
    (hLc.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hSd : HasFDerivAt (fun p : ℝ × Phase => score f p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Phase => score f p.1 p.2) q) q :=
    ((sj_contDiffAt hf hq).differentiableAt (by norm_num)).hasFDerivAt
  have hΦ : HasFDerivAt (fun p : ℝ × Phase => inner ℝ (score f p.1 p.2) k) _ q :=
    hSd.inner ℝ (hasFDerivAt_const k q)
  have hΨ : HasFDerivAt (fun p : ℝ × Phase => -(fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) p) (tp_velInj k)) _ q :=
    (hDL.hasFDerivAt.clm_apply (hasFDerivAt_const (tp_velInj k) q)).neg
  have hev : (fun p : ℝ × Phase => inner ℝ (score f p.1 p.2) k)
      =ᶠ[nhds q] (fun p : ℝ × Phase => -(fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) p) (tp_velInj k)) := by
    filter_upwards [window_nhds hq] with p hp
    exact score_inner_eq hf hp k
  have hfd : fderiv ℝ (fun p : ℝ × Phase => inner ℝ (score f p.1 p.2) k) q
      = fderiv ℝ (fun p : ℝ × Phase => -(fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) p) (tp_velInj k)) q :=
    hev.fderiv_eq
  have e1 : fderiv ℝ (fun p : ℝ × Phase => inner ℝ (score f p.1 p.2) k) q (tp_velInj h)
      = inner ℝ (fderiv ℝ (fun p : ℝ × Phase => score f p.1 p.2) q (tp_velInj h)) k := by
    rw [hΦ.fderiv]
    simp [fderivInnerCLM_apply]
  have e2 : fderiv ℝ (fun p : ℝ × Phase => -(fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) p) (tp_velInj k)) q
      (tp_velInj h) = -(fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))) q (tp_velInj h)) (tp_velInj k) := by
    rw [hΨ.fderiv]
    simp
  rw [scoreHess_eq_fderiv hf hq]
  show inner ℝ (fderiv ℝ (fun p : ℝ × Phase => score f p.1 p.2) q (tp_velInj h)) k = _
  rw [← e1, hfd, e2]

/-- Derivative of the pairing `⟨scoreHess f · h, k⟩` in the joint variable. -/
theorem scoreHess_deriv_inner {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {q : ℝ × Phase} (hq : q.1 ∈ paddedWindow T pad) (X : ℝ × Phase) (h k : Pos) :
    inner ℝ (fderiv ℝ (scoreHess f) q X h) k =
      -(fderiv ℝ (fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)))) q X (tp_velInj h)) (tp_velInj k) := by
  obtain ⟨D, hD⟩ := scoreHess_differentiableAt hf hq
  have hA : HasFDerivAt (fun p : ℝ × Phase => scoreHess f p h) _ q := hD.clm_apply (hasFDerivAt_const h q)
  have hK : HasFDerivAt (fun p : ℝ × Phase => inner ℝ (scoreHess f p h) k) _ q :=
    hA.inner ℝ (hasFDerivAt_const k q)
  have e1 : fderiv ℝ (fun p : ℝ × Phase => inner ℝ (scoreHess f p h) k) q X
      = inner ℝ (fderiv ℝ (scoreHess f) q X h) k := by
    rw [hK.fderiv, hD.fderiv]
    simp [fderivInnerCLM_apply]
  have hLc : ContDiffAt ℝ 4 (fun p : ℝ × Phase => Real.log (f p.1 p.2)) q := log_contDiffAt hf hq q.2
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)))) q :=
    ((hLc.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)).differentiableAt
      (by norm_num)
  have hev : (fun p : ℝ × Phase => inner ℝ (scoreHess f p h) k)
      =ᶠ[nhds q] (fun p : ℝ × Phase =>
        -(fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))) p (tp_velInj h)) (tp_velInj k)) := by
    filter_upwards [window_nhds hq] with p hp
    exact scoreHess_inner_eq hf hp h k
  have hR : HasFDerivAt (fun p : ℝ × Phase =>
      -(fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))) p (tp_velInj h)) (tp_velInj k)) _ q :=
    ((hD2.hasFDerivAt.clm_apply (hasFDerivAt_const (tp_velInj h) q)).clm_apply
      (hasFDerivAt_const (tp_velInj k) q)).neg
  have hfd : fderiv ℝ (fun p : ℝ × Phase => inner ℝ (scoreHess f p h) k) q
      = fderiv ℝ (fun p : ℝ × Phase =>
        -(fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))) p (tp_velInj h)) (tp_velInj k)) q :=
    hev.fderiv_eq
  have e2 : fderiv ℝ (fun p : ℝ × Phase =>
      -(fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))) p (tp_velInj h)) (tp_velInj k)) q X
      = -(fderiv ℝ (fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)))) q X (tp_velInj h))
          (tp_velInj k) := by
    rw [hR.fderiv]
    simp
  rw [← e1, hfd, e2]

/-- The `x`-slice identity: `⟨∂_x s(τ,(x,v))[a], b⟩ = -D²L(τ,(x0,v))[(0,(a,0)), (0,(0,b))]`. -/
theorem score_slice_inner {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {τ : ℝ} (hτ : τ ∈ paddedWindow T pad) (x0 v a b : Pos) :
    inner ℝ (fderiv ℝ (fun x : Pos => score f τ (x, v)) x0 a) b =
      -(fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))) (τ, (x0, v))
          ((ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inl ℝ Pos Pos) a)) (tp_velInj b) := by
  have hLc : ContDiffAt ℝ 4 (fun p : ℝ × Phase => Real.log (f p.1 p.2)) (τ, (x0, v)) :=
    log_contDiffAt hf hτ (x0, v)
  have hD : DifferentiableAt ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))) (τ, (x0, v)) :=
    (hLc.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hSt : HasFDerivAt (score f τ) (fderiv ℝ (score f τ) (x0, v)) (x0, v) :=
    ((score_contDiff_slice hf hτ).differentiable (by norm_num) (x0, v)).hasFDerivAt
  have hsl : HasFDerivAt (fun x : Pos => ((x, v) : Phase)) (ContinuousLinearMap.inl ℝ Pos Pos) x0 := by
    refine ((hasFDerivAt_id x0).prodMk (hasFDerivAt_const v x0)).congr_fderiv ?_
    ext u <;> simp
  have hxS : HasFDerivAt (fun x : Pos => score f τ (x, v))
      ((fderiv ℝ (score f τ) (x0, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) x0 :=
    HasFDerivAt.comp (f := fun x : Pos => ((x, v) : Phase)) x0 hSt hsl
  have hΦ : HasFDerivAt (fun x : Pos => inner ℝ (score f τ (x, v)) b) _ x0 :=
    hxS.inner ℝ (hasFDerivAt_const b x0)
  have hQ : HasFDerivAt (fun p : ℝ × Phase => fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) p (tp_velInj b))
      _ (τ, (x0, v)) := hD.hasFDerivAt.clm_apply (hasFDerivAt_const (tp_velInj b) (τ, (x0, v)))
  have hQ' : HasFDerivAt (fun x : Pos => -(fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) (τ, (x, v))) (tp_velInj b))
      _ x0 := (hQ.comp x0 (hasFDerivAt_x_line τ v x0)).neg
  have e1 : fderiv ℝ (fun x : Pos => inner ℝ (score f τ (x, v)) b) x0 a
      = inner ℝ (fderiv ℝ (fun x : Pos => score f τ (x, v)) x0 a) b := by
    rw [hΦ.fderiv, hxS.fderiv]
    simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, add_zero, zero_add]
    simp
  have hfun : (fun x : Pos => inner ℝ (score f τ (x, v)) b)
      = fun x : Pos => -(fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) (τ, (x, v))) (tp_velInj b) :=
    funext fun x => score_inner_eq hf (q := (τ, (x, v))) hτ b
  have e2 : fderiv ℝ (fun x : Pos => inner ℝ (score f τ (x, v)) b) x0 a
      = -(fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))) (τ, (x0, v))
          ((ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inl ℝ Pos Pos) a)) (tp_velInj b) := by
    rw [hfun, hQ'.fderiv]
    simp
  rw [← e1, e2]

/-- (SC13) THE TRANSPORT IDENTITY for the score Hessian. -/
theorem score_hessian_transport {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {τ : ℝ} (hτ : τ ∈ paddedWindow T pad) (y : Phase) (h k : Pos) :
    inner ℝ (fderiv ℝ (scoreHess f) (τ, y) (1, (y.2, 0)) h) k =
      - inner ℝ (fderiv ℝ (fun w : Pos => scoreHess f (τ, (y.1, w))) y.2 (E f τ y.1) h) k
      - inner ℝ (fderiv ℝ (fun x : Pos => score f τ (x, y.2)) y.1 h) k
      - inner ℝ (fderiv ℝ (fun x : Pos => score f τ (x, y.2)) y.1 k) h := by
  have hLc : ContDiffAt ℝ 4 (fun p : ℝ × Phase => Real.log (f p.1 p.2)) (τ, y) := log_contDiffAt hf hτ y
  obtain ⟨D, hD⟩ := scoreHess_differentiableAt hf (q := (τ, y)) hτ
  have hline : HasFDerivAt (fun w : Pos => ((τ, (y.1, w)) : ℝ × Phase)) tp_velInj y.2 :=
    hasFDerivAt_tp_line τ y.1 y.2
  have hg : HasFDerivAt (fun w : Pos => scoreHess f (τ, (y.1, w))) (D.comp tp_velInj) y.2 :=
    HasFDerivAt.comp (f := fun w : Pos => ((τ, (y.1, w)) : ℝ × Phase)) y.2 hD hline
  have hT1 : inner ℝ (fderiv ℝ (fun w : Pos => scoreHess f (τ, (y.1, w))) y.2 (E f τ y.1) h) k
      = -(fderiv ℝ (fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)))) (τ, y)
          (tp_velInj (E f τ y.1)) (tp_velInj h)) (tp_velInj k) := by
    rw [hg.fderiv, ← scoreHess_deriv_inner hf hτ (tp_velInj (E f τ y.1)) h k, hD.fderiv]
    rfl
  have hT2 := score_slice_inner hf hτ y.1 y.2 h k
  have hT3 := score_slice_inner hf hτ y.1 y.2 k h
  simp only [Prod.mk.eta] at hT2 hT3
  rw [scoreHess_deriv_inner hf hτ (1, (y.2, 0)) h k, hT1, hT2, hT3]
  have F1 := d3_symm12 hLc (1, (y.2, 0)) (tp_velInj h) (tp_velInj k)
  have F2 := d3_symm23 hLc (tp_velInj h) (1, (y.2, 0)) (tp_velInj k)
  have F3 := d3_symm12 hLc (tp_velInj (E f τ y.1)) (tp_velInj h) (tp_velInj k)
  have F4 := d3_symm23 hLc (tp_velInj h) (tp_velInj (E f τ y.1)) (tp_velInj k)
  have F6 := d2_symm_at hLc
    ((ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inl ℝ Pos Pos) h) (tp_velInj k)
  have F7 := d2_symm_at hLc
    ((ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inl ℝ Pos Pos) k) (tp_velInj h)
  have hv : ((1 : ℝ), (y.2, E f τ y.1)) = (1, (y.2, 0)) + tp_velInj (E f τ y.1) := by
    simp [tp_velInj]
  have F5 : fderiv ℝ (fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)))) (τ, y)
      (tp_velInj h) (tp_velInj k) ((1 : ℝ), (y.2, E f τ y.1))
      = fderiv ℝ (fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)))) (τ, y)
          (tp_velInj h) (tp_velInj k) (1, (y.2, 0))
        + fderiv ℝ (fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)))) (τ, y)
          (tp_velInj h) (tp_velInj k) (tp_velInj (E f τ y.1)) := by
    rw [hv, map_add]
  have SC12 : fderiv ℝ (fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)))) (τ, y)
        (tp_velInj h) (tp_velInj k) ((1 : ℝ), (y.2, E f τ y.1))
      + fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))) (τ, y) (tp_velInj k)
          ((ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inl ℝ Pos Pos) h)
      + fderiv ℝ (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))) (τ, y) (tp_velInj h)
          ((ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inl ℝ Pos Pos) k) = 0 :=
    log_vderiv2 hf hτ y h k
  linarith

/-- Norm bound for a bilinear evaluation `(Dw E) h`. -/
theorem apply2_norm_le (Dw : Pos →L[ℝ] (Pos →L[ℝ] Pos)) (E h : Pos) :
    ‖Dw E h‖ ≤ ‖Dw‖ * ‖E‖ * ‖h‖ := by
  have h1 : ‖Dw E‖ ≤ ‖Dw‖ * ‖E‖ := ContinuousLinearMap.le_opNorm Dw E
  have h2 : ‖Dw E h‖ ≤ ‖Dw E‖ * ‖h‖ := ContinuousLinearMap.le_opNorm (Dw E) h
  calc ‖Dw E h‖ ≤ ‖Dw E‖ * ‖h‖ := h2
    _ ≤ (‖Dw‖ * ‖E‖) * ‖h‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖Dw‖ * ‖E‖ * ‖h‖ := rfl

/-- (SC14) Norm of the material derivative of the score Hessian. -/
theorem score_hessian_material_bound {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {τ : ℝ} (hτ : τ ∈ paddedWindow T pad) (y : Phase) :
    ‖fderiv ℝ (scoreHess f) (τ, y) (1, (y.2, 0))‖ ≤ C * C + 2 * C := by
  have hC : 0 ≤ C := hf.C_pos.le
  obtain ⟨hE, _, hS, hW⟩ := score_derivative_bounds hf hτ y
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  set k := fderiv ℝ (scoreHess f) (τ, y) (1, (y.2, 0)) h with hk_def
  have hid := score_hessian_transport hf hτ y h k
  have hself : inner ℝ k k = ‖k‖ * ‖k‖ := by
    rw [real_inner_self_eq_norm_sq]; ring
  set Dw := fderiv ℝ (fun w : Pos => scoreHess f (τ, (y.1, w))) y.2 with hDw
  set Sx := fderiv ℝ (fun x : Pos => score f τ (x, y.2)) y.1 with hSx
  have bA : |inner ℝ (Dw (E f τ y.1) h) k| ≤ C * C * ‖h‖ * ‖k‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hD := apply2_norm_le Dw (E f τ y.1) h
    have hEw : ‖Dw‖ * ‖E f τ y.1‖ ≤ C * C := mul_le_mul hW hE (norm_nonneg _) hC
    calc ‖Dw (E f τ y.1) h‖ * ‖k‖ ≤ (‖Dw‖ * ‖E f τ y.1‖ * ‖h‖) * ‖k‖ :=
          mul_le_mul_of_nonneg_right hD (norm_nonneg _)
      _ ≤ (C * C * ‖h‖) * ‖k‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right hEw (norm_nonneg _)
      _ = C * C * ‖h‖ * ‖k‖ := rfl
  have bB : |inner ℝ (Sx h) k| ≤ C * ‖h‖ * ‖k‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 : ‖Sx h‖ ≤ ‖Sx‖ * ‖h‖ := ContinuousLinearMap.le_opNorm Sx h
    calc ‖Sx h‖ * ‖k‖ ≤ (‖Sx‖ * ‖h‖) * ‖k‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ (C * ‖h‖) * ‖k‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right hS (norm_nonneg _)
      _ = C * ‖h‖ * ‖k‖ := rfl
  have bC : |inner ℝ (Sx k) h| ≤ C * ‖k‖ * ‖h‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 : ‖Sx k‖ ≤ ‖Sx‖ * ‖k‖ := ContinuousLinearMap.le_opNorm Sx k
    calc ‖Sx k‖ * ‖h‖ ≤ (‖Sx‖ * ‖k‖) * ‖h‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ (C * ‖k‖) * ‖h‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right hS (norm_nonneg _)
      _ = C * ‖k‖ * ‖h‖ := rfl
  have key : ‖k‖ * ‖k‖ ≤ (C * C + 2 * C) * ‖h‖ * ‖k‖ := by
    have nA := neg_le_abs (inner ℝ (Dw (E f τ y.1) h) k)
    have nB := neg_le_abs (inner ℝ (Sx h) k)
    have nC := neg_le_abs (inner ℝ (Sx k) h)
    nlinarith [hid, hself, nA, nB, nC, bA, bB, bC]
  rcases eq_or_lt_of_le (norm_nonneg k) with hk0 | hkpos
  · rw [← hk0]
    positivity
  · have := le_of_mul_le_mul_right key hkpos
    linarith

end RepulsiveChaos.ScoreSplit
