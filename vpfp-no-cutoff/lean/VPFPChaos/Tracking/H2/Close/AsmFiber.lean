module

public import VPFPChaos.Tracking.H2.Close.AsmSlab

/-!
# H2 closing, fibre derivatives on the slab

For `U : ℝ × Phase → ℝ` of class `C²` on the closed slab `Icc 0 t ×ˢ univ` (`0 < t`), the
fibre gradients in the position and velocity variables, and the fibre Laplacian in the velocity
variable, are expressed through `fderivWithin` of `U` (and of its first derivative) on the slab.
These expressions are jointly continuous on the slab.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface

/-- Chain rule along an affine embedding, as a global `HasFDerivAt` statement. -/
lemma trkH2f_hasFDerivAt_comp {E V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : V → G} {S : Set V} {e : E → V} {L : E →L[ℝ] V} {y : E}
    (hF : DifferentiableWithinAt ℝ F S (e y)) (hS : UniqueDiffWithinAt ℝ S (e y))
    (hmaps : ∀ y', e y' ∈ S) (he : HasFDerivAt e L y) :
    HasFDerivAt (fun y' => F (e y')) ((fderivWithin ℝ F S (e y)).comp L) y := by
  have h1 : HasFDerivWithinAt F (fderivWithin ℝ F S (e y)) S (e y) :=
    hF.hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (F ∘ e) ((fderivWithin ℝ F S (e y)).comp L) univ y :=
    h1.comp y he.hasFDerivWithinAt (fun y' _ => hmaps y')
  exact hasFDerivWithinAt_univ.mp h2

/-- The point `(s, (x, v))` of the slab. -/
lemma trkH2f_mem {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (w : Phase) :
    (s, w) ∈ trkH2s_Sl t := ⟨hs, mem_univ _⟩

/-- Fibre derivative in the velocity variable: `∂_v U(s,(x,·))(v) = ∂U(s,(x,v)) ∘ L_v`. -/
lemma trkH2f_fderiv_fiber_v {U : ℝ × Phase → ℝ} {t : ℝ} (ht : 0 < t)
    (hU : ContDiffOn ℝ 2 U (trkH2s_Sl t)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (x v : Pos) :
    HasFDerivAt (fun w : Pos => U (s, (x, w)))
      ((fderivWithin ℝ U (trkH2s_Sl t) (s, (x, v))).comp trkH2s_Lv) v := by
  have hmem : (s, (x, v)) ∈ trkH2s_Sl t := trkH2f_mem hs _
  have hFd : DifferentiableWithinAt ℝ U (trkH2s_Sl t) (s, (x, v)) :=
    (hU.differentiableOn (by norm_num)) _ hmem
  have he : HasFDerivAt (fun w : Pos => ((s, (x, w)) : ℝ × Phase)) trkH2s_Lv v :=
    trkH2s_hasFDerivAt_embV s x v
  exact trkH2f_hasFDerivAt_comp (E := Pos) (V := ℝ × Phase) (G := ℝ) hFd
    ((trkH2s_uniqueDiff ht) _ hmem) (fun w => trkH2f_mem hs _) he

/-- Fibre derivative in the position variable: `∂_x U(·,v)(x) = ∂U(s,(x,v)) ∘ L_x`. -/
lemma trkH2f_fderiv_fiber_x {U : ℝ × Phase → ℝ} {t : ℝ} (ht : 0 < t)
    (hU : ContDiffOn ℝ 2 U (trkH2s_Sl t)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (x v : Pos) :
    HasFDerivAt (fun w : Pos => U (s, (w, v)))
      ((fderivWithin ℝ U (trkH2s_Sl t) (s, (x, v))).comp trkH2s_Lx) x := by
  have hmem : (s, (x, v)) ∈ trkH2s_Sl t := trkH2f_mem hs _
  have hFd : DifferentiableWithinAt ℝ U (trkH2s_Sl t) (s, (x, v)) :=
    (hU.differentiableOn (by norm_num)) _ hmem
  have he : HasFDerivAt (fun w : Pos => ((s, (w, v)) : ℝ × Phase)) trkH2s_Lx x := by
    have h1 : HasFDerivAt (fun w : Pos => (w, v)) (ContinuousLinearMap.inl ℝ Pos Pos) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)
    have h2 := (hasFDerivAt_const s x).prodMk h1
    convert h2 using 1
    refine ContinuousLinearMap.ext fun w => ?_
    simp [trkH2s_Lx]
  exact trkH2f_hasFDerivAt_comp (E := Pos) (V := ℝ × Phase) (G := ℝ) hFd
    ((trkH2s_uniqueDiff ht) _ hmem) (fun w => trkH2f_mem hs _) he

/-- The velocity gradient of the fibre, as a function of `(s,x,v)`, is jointly continuous. -/
lemma trkH2f_gradV_continuousOn {U : ℝ × Phase → ℝ} {t : ℝ} (ht : 0 < t)
    (hU : ContDiffOn ℝ 2 U (trkH2s_Sl t)) :
    ContinuousOn (fun p : ℝ × Pos × Pos =>
        gradient (fun w : Pos => U (p.1, (p.2.1, w))) p.2.2)
      (Icc (0 : ℝ) t ×ˢ univ) := by
  have hfd : ContinuousOn (fderivWithin ℝ U (trkH2s_Sl t)) (trkH2s_Sl t) :=
    hU.continuousOn_fderivWithin (trkH2s_uniqueDiff ht) (by norm_num)
  have hmap : ContinuousOn (fun p : ℝ × Pos × Pos => (p.1, (p.2.1, p.2.2)))
      (Icc (0 : ℝ) t ×ˢ univ) := by
    exact (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_snd))).continuousOn
  have hcomp : ContinuousOn (fun p : ℝ × Pos × Pos =>
      (InnerProductSpace.toDual ℝ Pos).symm
        ((fderivWithin ℝ U (trkH2s_Sl t) (p.1, (p.2.1, p.2.2))).comp trkH2s_Lv))
      (Icc (0 : ℝ) t ×ˢ univ) := by
    refine ((InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn
      ((hfd.comp hmap (fun p hp => trkH2f_mem hp.1 _)).clm_comp continuousOn_const))
  refine hcomp.congr ?_
  intro p hp
  have hmem : (p.1, (p.2.1, p.2.2)) ∈ trkH2s_Sl t := trkH2f_mem hp.1 _
  dsimp only
  unfold gradient
  rw [(trkH2f_fderiv_fiber_v ht hU hp.1 p.2.1 p.2.2).fderiv]

/-- The position gradient of the fibre, as a function of `(s,x,v)`, is jointly continuous. -/
lemma trkH2f_gradX_continuousOn {U : ℝ × Phase → ℝ} {t : ℝ} (ht : 0 < t)
    (hU : ContDiffOn ℝ 2 U (trkH2s_Sl t)) :
    ContinuousOn (fun p : ℝ × Pos × Pos =>
        gradient (fun w : Pos => U (p.1, (w, p.2.2))) p.2.1)
      (Icc (0 : ℝ) t ×ˢ univ) := by
  have hfd : ContinuousOn (fderivWithin ℝ U (trkH2s_Sl t)) (trkH2s_Sl t) :=
    hU.continuousOn_fderivWithin (trkH2s_uniqueDiff ht) (by norm_num)
  have hmap : ContinuousOn (fun p : ℝ × Pos × Pos => (p.1, (p.2.1, p.2.2)))
      (Icc (0 : ℝ) t ×ˢ univ) := by
    exact (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_snd))).continuousOn
  have hcomp : ContinuousOn (fun p : ℝ × Pos × Pos =>
      (InnerProductSpace.toDual ℝ Pos).symm
        ((fderivWithin ℝ U (trkH2s_Sl t) (p.1, (p.2.1, p.2.2))).comp trkH2s_Lx))
      (Icc (0 : ℝ) t ×ˢ univ) := by
    refine ((InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn
      ((hfd.comp hmap (fun p hp => trkH2f_mem hp.1 _)).clm_comp continuousOn_const))
  refine hcomp.congr ?_
  intro p hp
  dsimp only
  unfold gradient
  rw [(trkH2f_fderiv_fiber_x ht hU hp.1 p.2.1 p.2.2).fderiv]

/-- The fibre Hessian in the velocity variable, written through the slab derivative of the
slab gradient. -/
lemma trkH2f_fiber_hess {U : ℝ × Phase → ℝ} {t : ℝ} (ht : 0 < t)
    (hU : ContDiffOn ℝ 2 U (trkH2s_Sl t)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (x v a b : Pos) :
    fderiv ℝ (fun w : Pos => fderiv ℝ (fun w' : Pos => U (s, (x, w'))) w) v a b
      = (fderivWithin ℝ (fderivWithin ℝ U (trkH2s_Sl t)) (trkH2s_Sl t) (s, (x, v))
          (trkH2s_Lv a)) (trkH2s_Lv b) := by
  have hV : ContDiffOn ℝ 1 (fderivWithin ℝ U (trkH2s_Sl t)) (trkH2s_Sl t) :=
    hU.fderivWithin (trkH2s_uniqueDiff ht) (by norm_num)
  have hfun : (fun w : Pos => fderiv ℝ (fun w' : Pos => U (s, (x, w'))) w)
      = fun w : Pos => (fderivWithin ℝ U (trkH2s_Sl t) (s, (x, w))).comp trkH2s_Lv :=
    funext fun w => (trkH2f_fderiv_fiber_v ht hU hs x w).fderiv
  have hmem : (s, (x, v)) ∈ trkH2s_Sl t := trkH2f_mem hs _
  have hVd : HasFDerivAt (fun w : Pos => fderivWithin ℝ U (trkH2s_Sl t) (s, (x, w)))
      ((fderivWithin ℝ (fderivWithin ℝ U (trkH2s_Sl t)) (trkH2s_Sl t) (s, (x, v))).comp
        trkH2s_Lv) v :=
    trkH2f_hasFDerivAt_comp (E := Pos) (V := ℝ × Phase)
      (G := (ℝ × Phase →L[ℝ] ℝ))
      ((hV.differentiableOn (by norm_num)) _ hmem)
      ((trkH2s_uniqueDiff ht) _ hmem) (fun w => trkH2f_mem hs _)
      (trkH2s_hasFDerivAt_embV s x v)
  let Φ : (ℝ × Phase →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ Pos (ℝ × Phase) ℝ).flip trkH2s_Lv
  have hΦ := Φ.hasFDerivAt.comp v hVd
  rw [hfun]
  have hfd : fderiv ℝ (fun w : Pos =>
      (fderivWithin ℝ U (trkH2s_Sl t) (s, (x, w))).comp trkH2s_Lv) v
      = Φ.comp ((fderivWithin ℝ (fderivWithin ℝ U (trkH2s_Sl t)) (trkH2s_Sl t) (s, (x, v))).comp
          trkH2s_Lv) := hΦ.fderiv
  rw [hfd]
  rfl

/-- The Laplacian of any function is the sum of the second derivative on an orthonormal basis. -/
lemma trkH2f_laplacian_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Pos)
    (f : Pos → ℝ) (v : Pos) :
    Laplacian.laplacian f v = ∑ i, fderiv ℝ (fderiv ℝ f) v (b i) (b i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (v := b)]
  simp only [iteratedFDeriv_two_apply]
  rfl

/-- Joint continuity of the velocity Laplacian of `U(s,(x,·))` on the slab. -/
lemma trkH2f_lapV_continuousOn {U : ℝ × Phase → ℝ} {t : ℝ} (ht : 0 < t)
    (hU : ContDiffOn ℝ 2 U (trkH2s_Sl t)) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Pos) :
    ContinuousOn (fun p : ℝ × Pos × Pos =>
        Laplacian.laplacian (fun w : Pos => U (p.1, (p.2.1, w))) p.2.2)
      (Icc (0 : ℝ) t ×ˢ univ) := by
  have hV : ContDiffOn ℝ 1 (fderivWithin ℝ U (trkH2s_Sl t)) (trkH2s_Sl t) :=
    hU.fderivWithin (trkH2s_uniqueDiff ht) (by norm_num)
  have hV' : ContinuousOn (fderivWithin ℝ (fderivWithin ℝ U (trkH2s_Sl t)) (trkH2s_Sl t))
      (trkH2s_Sl t) :=
    hV.continuousOn_fderivWithin (trkH2s_uniqueDiff ht) (by norm_num)
  have hmap : ContinuousOn (fun p : ℝ × Pos × Pos => (p.1, (p.2.1, p.2.2)))
      (Icc (0 : ℝ) t ×ˢ univ) := by
    exact (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_snd))).continuousOn
  have hH : ContinuousOn (fun p : ℝ × Pos × Pos =>
      fderivWithin ℝ (fderivWithin ℝ U (trkH2s_Sl t)) (trkH2s_Sl t) (p.1, (p.2.1, p.2.2)))
      (Icc (0 : ℝ) t ×ˢ univ) :=
    hV'.comp hmap (fun p hp => trkH2f_mem hp.1 _)
  have hsum : ContinuousOn (fun p : ℝ × Pos × Pos => ∑ i, fderivWithin ℝ
      (fderivWithin ℝ U (trkH2s_Sl t)) (trkH2s_Sl t) (p.1, (p.2.1, p.2.2))
        (trkH2s_Lv (b i)) (trkH2s_Lv (b i))) (Icc (0 : ℝ) t ×ˢ univ) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (hH.clm_apply continuousOn_const).clm_apply continuousOn_const
  refine hsum.congr ?_
  intro p hp
  dsimp only
  rw [trkH2f_laplacian_eq b]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact trkH2f_fiber_hess ht hU hp.1 p.2.1 p.2.2 (b i) (b i)

end VPFPChaos.Tracking.H2.Close
