module
public import RepulsiveChaos.Blocks.Bumps.SignedGen
public import RepulsiveChaos.Blocks.Bumps.SumIntegrable
public import RepulsiveChaos.Blocks.Bumps.Family

/-! # Part BE/EB2: velocity gradient of the removable bump test (chain rule). -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

variable {N : ℕ}

/-- Gradient along a dilation: `∇(v ↦ E(c•v))(x) = c • ∇E(c•x)`. -/
theorem gradient_comp_smul_pos (E : Pos → ℝ) (hE : Differentiable ℝ E) (c : ℝ) (x : Pos) :
    gradient (fun v : Pos => E (c • v)) x = c • gradient E (c • x) := by
  have hd : HasFDerivAt (fun v : Pos => c • v) (c • ContinuousLinearMap.id ℝ Pos) x :=
    (hasFDerivAt_id x).const_smul c
  have h := (hE (c • x)).hasFDerivAt.comp x hd
  have h' : fderiv ℝ (fun v : Pos => E (c • v)) x =
      (fderiv ℝ E (c • x)).comp (c • ContinuousLinearMap.id ℝ Pos) := h.fderiv
  have hf : fderiv ℝ (fun v : Pos => E (c • v)) x = c • fderiv ℝ E (c • x) := by
    rw [h']
    ext w
    simp
  unfold gradient
  rw [hf, map_smul]

/-- A bump in the velocity slice is differentiable. -/
theorem encounterBump_slice_diff (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N)
    (es : List (GroupEntry N)) (u : ℝ) (x : Pos) :
    Differentiable ℝ (fun v : Pos => encounterBump ψ b es u (x, v)) := by
  have hlist : ∀ L : List (GroupEntry N × Fin N), Differentiable ℝ (fun v : Pos =>
      (L.map (fun p => if u < p.1.time then bumpAt ψ b p.2 u (x, v) else 0)).sum) := by
    intro L
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil]; exact differentiable_const _
    | cons p L ih =>
      simp only [List.map_cons, List.sum_cons]
      refine Differentiable.add ?_ ih
      by_cases h : u < p.1.time
      · simp only [h, ite_true]
        exact bumpAt_slice_diff ψ hψ b p.2 u x
      · simp only [h, ite_false]
        exact differentiable_const _
  have e : (fun v : Pos => encounterBump ψ b es u (x, v)) = fun v : Pos =>
      (bumpW b.δ N)^2 * ((encList es).map (fun (p : GroupEntry N × Fin N) =>
        if u < p.1.time then bumpAt ψ b p.2 u (x, v) else 0)).sum := by
    funext v
    rw [encounterBump_eq_sum]
  rw [e]
  exact (hlist _).const_mul _

/-- Gradient of a scalar multiple of a differentiable real function. -/
theorem gradient_const_mul_pos (c : ℝ) (f : Pos → ℝ) (hf : Differentiable ℝ f) (x : Pos) :
    gradient (fun v : Pos => c * f v) x = c • gradient f x := by
  unfold gradient
  rw [fderiv_const_mul (hf x), map_smul]

/-- (EB2 step) The velocity gradient of the removable bump test is `W⁻¹ •` the physical gradient of the bump. -/
theorem bump_velGrad (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (es : List (GroupEntry N))
    (bu : RemovableBumps) (s : ℝ)
    (hEB : ∀ z : Phase, (bumpW b.δ N)^2 * nominalRemovableTest (localTime b.δ N) bu (s,z) =
      encounterBump ψ b es (coreRadius b.δ N*s/bumpW b.δ N) (coreRadius b.δ N • z.1, bumpW b.δ N • z.2))
    (hW : 0 < bumpW b.δ N) (x w : Pos) :
    velGrad (fun q => nominalRemovableTest (localTime b.δ N) bu q) s (x,w) =
      (bumpW b.δ N)⁻¹ • gradient (fun y : Pos => encounterBump ψ b es (coreRadius b.δ N*s/bumpW b.δ N)
        (coreRadius b.δ N • x, y)) (bumpW b.δ N • w) := by
  set W := bumpW b.δ N with hWdef
  set u := coreRadius b.δ N*s/W with hudef
  have hW0 : W ≠ 0 := hW.ne'
  have hfun : (fun v : Pos => nominalRemovableTest (localTime b.δ N) bu (s,(x,v))) =
      fun v : Pos => (W^2)⁻¹ * encounterBump ψ b es u (coreRadius b.δ N • x, W • v) := by
    funext v
    have h : (W^2) * nominalRemovableTest (localTime b.δ N) bu (s,(x,v)) =
        encounterBump ψ b es u (coreRadius b.δ N • x, W • v) := hEB (x,v)
    rw [← h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hW0), one_mul]
  have hG : Differentiable ℝ (fun y : Pos => encounterBump ψ b es u (coreRadius b.δ N • x, y)) :=
    encounterBump_slice_diff ψ hψ b es u _
  have hGW : Differentiable ℝ (fun v : Pos => encounterBump ψ b es u (coreRadius b.δ N • x, W • v)) :=
    hG.comp (differentiable_id.const_smul W)
  have hcm := gradient_const_mul_pos ((W^2)⁻¹)
    (fun v : Pos => encounterBump ψ b es u (coreRadius b.δ N • x, W • v)) hGW w
  have hcs := gradient_comp_smul_pos (fun y : Pos => encounterBump ψ b es u (coreRadius b.δ N • x, y))
    hG W w
  show gradient (fun v : Pos => nominalRemovableTest (localTime b.δ N) bu (s,(x,v))) w = _
  rw [hfun, hcm]
  rw [show (fun v : Pos => encounterBump ψ b es u (coreRadius b.δ N • x, W • v)) =
      (fun v : Pos => (fun y : Pos => encounterBump ψ b es u (coreRadius b.δ N • x, y)) (W • v)) from rfl]
  rw [hcs, smul_smul]
  congr 1
  field_simp

end RepulsiveChaos.BlockTestSplit
