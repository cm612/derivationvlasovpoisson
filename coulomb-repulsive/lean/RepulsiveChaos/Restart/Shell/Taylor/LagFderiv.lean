module

public import RepulsiveChaos.Restart.Shell.Taylor.SliceDiff
public import RepulsiveChaos.Restart.Shell.Taylor.LagDefs

/-! TS6 support: the first mark derivative of the centred score. For a point `a` whose kernel
argument `a.1 - b.1` avoids the core sphere, the derivative of `x ↦ centredScore(x, b)` at `a` is
the first variation `lagLin`-type expression built from `fderiv score`, `fderiv K` and `fderiv rowR`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

/-- Value of the derivative of the centred score in its first mark. -/
lemma centredScore_fderiv_first {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {K : Pos → Pos} {s : ℝ} (hs : s ∈ paddedWindow T pad) {cr : ℝ}
    (hK : ∀ x : Pos, ‖x‖ ≠ cr → DifferentiableAt ℝ K x)
    (hrow : ∀ a : Phase, DifferentiableAt ℝ (fun z => ∫ w, pairScore f K s z w ∂markLaw f s) a)
    (a b : Phase) (hab : ‖a.1 - b.1‖ ≠ cr) (d : Phase) :
    fderiv ℝ (fun x => centredScore f K s x b) a d =
      inner ℝ (fderiv ℝ (score f s) a d) (K (a.1 - b.1)) +
      inner ℝ (score f s a - score f s b) (fderiv ℝ K (a.1 - b.1) d.1) -
      fderiv ℝ (fun z => ∫ w, pairScore f K s z w ∂markLaw f s) a d := by
  have hsc : Differentiable ℝ (score f s) := shell_score_differentiable hf hs
  have hS : HasFDerivAt (fun x : Phase => score f s x - score f s b) (fderiv ℝ (score f s) a) a :=
    ((hsc a).hasFDerivAt).sub_const _
  have h1 : HasFDerivAt (fun x : Phase => x.1 - b.1) (ContinuousLinearMap.fst ℝ Pos Pos) a :=
    hasFDerivAt_fst.sub_const _
  have hG : HasFDerivAt (fun x : Phase => K (x.1 - b.1))
      ((fderiv ℝ K (a.1 - b.1)).comp (ContinuousLinearMap.fst ℝ Pos Pos)) a :=
    ((hK _ hab).hasFDerivAt).comp a h1
  have hI := hS.inner ℝ hG
  have hR : HasFDerivAt (fun z => ∫ w, pairScore f K s z w ∂markLaw f s)
      (fderiv ℝ (fun z => ∫ w, pairScore f K s z w ∂markLaw f s) a) a := (hrow a).hasFDerivAt
  have hC := (((hI.sub hR).sub (hasFDerivAt_const (∫ w, pairScore f K s w b ∂markLaw f s) a)).add
    (hasFDerivAt_const (∫ x', ∫ y, pairScore f K s x' y ∂markLaw f s ∂markLaw f s) a))
  have heq : (fun x => centredScore f K s x b) = fun x =>
      ((inner ℝ (score f s x - score f s b) (K (x.1 - b.1)) -
        ∫ w, pairScore f K s x w ∂markLaw f s) - ∫ w, pairScore f K s w b ∂markLaw f s) +
        ∫ x', ∫ y, pairScore f K s x' y ∂markLaw f s ∂markLaw f s := rfl
  have hfun : (fun x => centredScore f K s x b) =
      (((fun t : Phase => inner ℝ (score f s t - score f s b) (K (t.1 - b.1))) -
        (fun z : Phase => ∫ w, pairScore f K s z w ∂markLaw f s)) -
        (fun _ : Phase => ∫ w, pairScore f K s w b ∂markLaw f s)) +
        (fun _ : Phase => ∫ x', ∫ y, pairScore f K s x' y ∂markLaw f s ∂markLaw f s) := by
    funext x
    rfl
  rw [hfun, hC.fderiv]
  simp [fderivInnerCLM_apply]
  ring_nf

/-- The linear part of `stepUnscale`, as a continuous linear map. -/
noncomputable def stepL (N : ℕ) : Phase →L[ℝ] Phase :=
  (spacingD N • ContinuousLinearMap.fst ℝ Pos Pos).prod (ContinuousLinearMap.snd ℝ Pos Pos)

lemma stepL_apply (N : ℕ) (e : Phase) : stepL N e = stepUnscale N e := rfl

/-- The chain rule through the reference flow: the derivative at `0` of
`e ↦ centredScore(φ_{t+u}(z + S e), φ_{t+u}(z'))` is the first variation `lagLin`. -/
lemma lag_fderiv_eq {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {K : Pos → Pos} {N : ℕ} {φ : ℝ → ℝ → Phase → Phase} {t u : ℝ} {z z' : Phase} {cr : ℝ}
    (hs : t + u ∈ paddedWindow T pad)
    (hK : ∀ x : Pos, ‖x‖ ≠ cr → DifferentiableAt ℝ K x)
    (hrow : ∀ a : Phase, DifferentiableAt ℝ (fun z => ∫ w, pairScore f K (t + u) z w ∂markLaw f (t + u)) a)
    (hφ : DifferentiableAt ℝ (φ (t + u) t) z)
    (hab : ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≠ cr) (e : Phase) :
    fderiv ℝ (fun e' : Phase => centredScore f K (t + u)
        (φ (t + u) t (z + stepUnscale N e')) (φ (t + u) t z')) 0 e =
      lagLin f K N φ t u z z' e := by
  have h0 : z + stepUnscale N (0 : Phase) = z := by simp [stepUnscale]
  have hS : HasFDerivAt (fun e' : Phase => z + stepUnscale N e') (stepL N) 0 :=
    (stepL N).hasFDerivAt.const_add z
  have hφ' : HasFDerivAt (φ (t + u) t) (fderiv ℝ (φ (t + u) t) z) (z + stepUnscale N (0 : Phase)) := by
    rw [h0]; exact hφ.hasFDerivAt
  have hcen : HasFDerivAt (fun x => centredScore f K (t + u) x (φ (t + u) t z'))
      (fderiv ℝ (fun x => centredScore f K (t + u) x (φ (t + u) t z')) (φ (t + u) t (z + stepUnscale N (0 : Phase))))
      (φ (t + u) t (z + stepUnscale N (0 : Phase))) := by
    rw [h0]
    exact (centredScore_diffAt hf hs hK hrow _ _ hab).hasFDerivAt
  have hf' : HasFDerivAt (fun e' : Phase => φ (t + u) t (z + stepUnscale N e'))
      ((fderiv ℝ (φ (t + u) t) z).comp (stepL N)) 0 :=
    HasFDerivAt.comp (g := φ (t + u) t) (f := fun e' : Phase => z + stepUnscale N e') 0 hφ' hS
  have hcomp : HasFDerivAt (fun e' : Phase => centredScore f K (t + u)
        (φ (t + u) t (z + stepUnscale N e')) (φ (t + u) t z'))
      ((fderiv ℝ (fun x => centredScore f K (t + u) x (φ (t + u) t z')) (φ (t + u) t (z + stepUnscale N (0 : Phase)))).comp
        ((fderiv ℝ (φ (t + u) t) z).comp (stepL N))) 0 :=
    HasFDerivAt.comp (g := fun x => centredScore f K (t + u) x (φ (t + u) t z'))
      (f := fun e' : Phase => φ (t + u) t (z + stepUnscale N e')) 0 hcen hf'
  rw [hcomp.fderiv, h0]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, stepL_apply]
  rw [centredScore_fderiv_first hf hs hK hrow _ _ hab]
  rfl

end RepulsiveChaos
