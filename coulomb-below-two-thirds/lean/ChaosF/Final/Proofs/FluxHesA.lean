module

public import ChaosF.Setting.Basic
public import RepulsiveChaos.Restart.Infra.Field
public import RepulsiveChaos.Likelihood.ShellProof
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Part F, flux correction (F5, step A, helpers): calculus of `l = log f` on the window `W`.

`flhL f p = log (f p.1 p.2)` on `ℝ × Phase`, `W = paddedWindow ×ˢ univ`.
* `flh_L1`: transport `D l (1, (z.2, E f t z.1)) = 0` on `W`;
* `flh_L2`: differentiated transport in a direction `(0, w)`; only `x ↦ E f t x` at fixed `t` is differentiated;
* `flh_L3`: symmetry of the second derivative;
* `flh_v`: the `v`-derivative of `l` is minus the score. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology

/-- `l(t,z) = log f t z` on `ℝ × Phase`. -/
noncomputable def flhL (f : ℝ → Phase → ℝ) (p : ℝ × Phase) : ℝ := Real.log (f p.1 p.2)

/-- The open window `W = paddedWindow T pad ×ˢ univ`. -/
def flhW (T pad : ℝ) : Set (ℝ × Phase) := paddedWindow T pad ×ˢ (univ : Set Phase)

lemma flhW_open (T pad : ℝ) : IsOpen (flhW T pad) := isOpen_Ioo.prod isOpen_univ

lemma flhW_mk {T pad t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) : (t, z) ∈ flhW T pad :=
  mk_mem_prod ht (mem_univ z)

lemma flh_t {T pad : ℝ} {p : ℝ × Phase} (hp : p ∈ flhW T pad) : p.1 ∈ paddedWindow T pad :=
  (mem_prod.1 hp).1

lemma flh_F {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {p : ℝ × Phase}
    (hp : p ∈ flhW T pad) : ContDiffAt ℝ 2 (fun q : ℝ × Phase => f q.1 q.2) p :=
  (hf.smooth.contDiffAt ((flhW_open T pad).mem_nhds hp)).of_le (by norm_cast)

theorem flh_contDiffAt {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {p : ℝ × Phase}
    (hp : p ∈ flhW T pad) : ContDiffAt ℝ 2 (flhL f) p :=
  (flh_F hf hp).log (hf.positive p.1 (flh_t hp) p.2).ne'

theorem flh_L1 {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {p : ℝ × Phase}
    (hp : p ∈ flhW T pad) : fderiv ℝ (flhL f) p (1, (p.2.2, E f p.1 p.2.1)) = 0 := by
  have hd : HasFDerivAt (fun q : ℝ × Phase => f q.1 q.2) (fderiv ℝ (fun q : ℝ × Phase => f q.1 q.2) p) p :=
    ((flh_F hf hp).differentiableAt (by norm_num)).hasFDerivAt
  have hlog := hd.log (hf.positive p.1 (flh_t hp) p.2).ne'
  have hL : flhL f = fun q : ℝ × Phase => Real.log (f q.1 q.2) := rfl
  have heq := hf.equation p.1 (flh_t hp) p.2
  rw [Prod.mk.eta] at heq
  rw [hL, hlog.fderiv]
  simp [heq]

theorem flh_D_hasFDeriv {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {p : ℝ × Phase}
    (hp : p ∈ flhW T pad) :
    HasFDerivAt (fderiv ℝ (flhL f)) (fderiv ℝ (fderiv ℝ (flhL f)) p) p :=
  ((flh_contDiffAt hf hp).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.hasFDerivAt

theorem flh_L2 {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {p : ℝ × Phase}
    (hp : p ∈ flhW T pad) (w : Phase) :
    fderiv ℝ (fderiv ℝ (flhL f)) p (0, w) (1, (p.2.2, E f p.1 p.2.1))
      + fderiv ℝ (flhL f) p (0, (w.2, fderiv ℝ (E f p.1) p.2.1 w.1)) = 0 := by
  have hE : ContDiff ℝ 2 (E f p.1) := RepulsiveChaos.field_contDiff_two hf.toRepulsive (flh_t hp)
  set γ : ℝ → ℝ × Phase := fun ε => (p.1, p.2 + ε • w) with hγdef
  have hγ0 : γ 0 = p := by simp [hγdef]
  have hγ : HasDerivAt γ (0, w) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => p.2 + ε • w) w 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add p.2
    exact (hasDerivAt_const (0:ℝ) p.1).prodMk h1
  have hD : HasFDerivAt (fderiv ℝ (flhL f)) (fderiv ℝ (fderiv ℝ (flhL f)) p) (γ 0) := by
    rw [hγ0]; exact flh_D_hasFDeriv hf hp
  have hc := hD.comp_hasDerivAt (0:ℝ) hγ
  have h2 : HasDerivAt (fun ε : ℝ => p.2.2 + ε • w.2) w.2 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w.2).const_add p.2.2
  have h3 : HasDerivAt (fun ε : ℝ => p.2.1 + ε • w.1) w.1 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w.1).const_add p.2.1
  have h4 : HasDerivAt (fun ε : ℝ => E f p.1 (p.2.1 + ε • w.1)) (fderiv ℝ (E f p.1) p.2.1 w.1) 0 :=
    ((hE.differentiable (by norm_num)) p.2.1).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) h3 (by simp)
  have hU : HasDerivAt (fun ε : ℝ => ((1:ℝ), (p.2.2 + ε • w.2, E f p.1 (p.2.1 + ε • w.1))))
      ((0:ℝ), (w.2, fderiv ℝ (E f p.1) p.2.1 w.1)) 0 :=
    (hasDerivAt_const (0:ℝ) (1:ℝ)).prodMk (h2.prodMk h4)
  have hψ := hc.clm_apply hU
  have hzero : HasDerivAt (fun ε : ℝ => fderiv ℝ (flhL f) (γ ε)
      (1, (p.2.2 + ε • w.2, E f p.1 (p.2.1 + ε • w.1)))) 0 0 := by
    have hfun : (fun ε : ℝ => fderiv ℝ (flhL f) (γ ε)
        (1, (p.2.2 + ε • w.2, E f p.1 (p.2.1 + ε • w.1)))) = fun _ => (0:ℝ) := by
      funext ε
      exact flh_L1 hf (flhW_mk (flh_t hp) _)
    rw [hfun]
    exact hasDerivAt_const _ _
  have key := hψ.unique hzero
  simp only [Function.comp_apply, hγ0, zero_smul, add_zero] at key
  exact key

theorem flh_L3 {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {p : ℝ × Phase}
    (hp : p ∈ flhW T pad) (u u' : ℝ × Phase) :
    fderiv ℝ (fderiv ℝ (flhL f)) p u u' = fderiv ℝ (fderiv ℝ (flhL f)) p u' u :=
  ContDiffAt.isSymmSndFDerivAt (flh_contDiffAt hf hp)
    (by rw [minSmoothness_of_isRCLikeNormedField]) u u'

theorem flh_v {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {p : ℝ × Phase}
    (hp : p ∈ flhW T pad) (e : Pos) :
    fderiv ℝ (flhL f) p (0, (0, e)) = -inner ℝ (score f p.1 p.2) e := by
  have hGd : HasFDerivAt (fun v : Pos => ((p.1, (p.2.1, v)) : ℝ × Phase))
      ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) p.2.2 :=
    (hasFDerivAt_const p.1 p.2.2).prodMk ((hasFDerivAt_const p.2.1 p.2.2).prodMk (hasFDerivAt_id p.2.2))
  have hd : HasFDerivAt (flhL f) (fderiv ℝ (flhL f) p) (p.1, (p.2.1, p.2.2)) := by
    rw [Prod.mk.eta]
    exact (flh_contDiffAt hf hp).differentiableAt (by norm_num) |>.hasFDerivAt
  have hcomp := hd.comp p.2.2 hGd
  have hfd : fderiv ℝ (fun v : Pos => Real.log (f p.1 (p.2.1, v))) p.2.2
      = (fderiv ℝ (flhL f) p).comp ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod
          (ContinuousLinearMap.id ℝ Pos))) := hcomp.fderiv
  rw [show score f p.1 p.2 = -gradient (fun v : Pos => Real.log (f p.1 (p.2.1, v))) p.2.2 from rfl,
    inner_neg_left, neg_neg, gradient, InnerProductSpace.toDual_symm_apply, hfd]
  simp

end ChaosF.Proofs
