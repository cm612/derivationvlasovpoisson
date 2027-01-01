module

public import VPFPChaos.Tracking.H2.GeneratorBase

/-!
# H2 generator algebra: time slices and the product rule for `genK`

The `C²` slices of a backward test and the product rule for the `n`-particle generator
`genK` are collected here.  They are the calculus inputs of the weighted forward identity.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin

/-- The time slice of a `Backward` test is `C²` on all of phase space. -/
lemma trkH2_contDiff_u_s {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    ContDiff ℝ 2 (fun z : Phase => u s z) := by
  have hline : ContDiff ℝ 2 (fun z : Phase => ((s, z) : ℝ × Phase)) :=
    contDiff_const.prodMk contDiff_id
  have hmaps : ∀ z : Phase, ((s, z) : ℝ × Phase) ∈ Icc (0 : ℝ) t ×ˢ Set.univ :=
    fun z => ⟨hs, Set.mem_univ _⟩
  have hcomp := hB.contDiffOn.comp_contDiff hline hmaps
  simpa [Function.comp_def] using hcomp

/-- Evaluation at a fixed direction commutes with differentiating a
continuous-linear-map-valued function. -/
lemma trkH2_eval_fderiv {F : Pos → Pos →L[ℝ] ℝ} {x : Pos}
    (hF : DifferentiableAt ℝ F x) (e : Pos) :
    fderiv ℝ (fun y => F y e) x = (ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ F x) :=
  ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x hF.hasFDerivAt).fderiv

/-- Directional diagonal Hessian product rule, obtained by differentiating
the first product rule on a neighborhood. -/
lemma trkH2_second_mul_diag {f g : Pos → ℝ} {x : Pos}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (e : Pos) :
    fderiv ℝ (fderiv ℝ (fun y => f y * g y)) x e e =
      f x * fderiv ℝ (fderiv ℝ g) x e e +
      g x * fderiv ℝ (fderiv ℝ f) x e e +
      2 * (fderiv ℝ f x e) * (fderiv ℝ g x e) := by
  have hfd : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfgc : ContDiffAt ℝ 2 (fun y => f y * g y) x := hf.mul hg
  have hfg' : DifferentiableAt ℝ (fderiv ℝ (fun y => f y * g y)) x :=
    (hfgc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let F := fun y => fderiv ℝ f y e
  let G := fun y => fderiv ℝ g y e
  have hFd : HasFDerivAt F ((ContinuousLinearMap.apply ℝ ℝ e).comp
      (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x hf'.hasFDerivAt
  have hGd : HasFDerivAt G ((ContinuousLinearMap.apply ℝ ℝ e).comp
      (fderiv ℝ (fderiv ℝ g) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x hg'.hasFDerivAt
  have hloc : (fun y => fderiv ℝ (fun v => f v * g v) y e) =ᶠ[𝓝 x]
      (fun y => f y * G y + g y * F y) := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    have hm : HasFDerivAt (fun v => f v * g v)
        (f y • fderiv ℝ g y + g y • fderiv ℝ f y) y :=
      (hfy.differentiableAt (by norm_num)).hasFDerivAt.mul
        (hgy.differentiableAt (by norm_num)).hasFDerivAt
    rw [hm.fderiv]
    rfl
  have hmp := (hfd.hasFDerivAt.mul hGd).add (hgd.hasFDerivAt.mul hFd)
  have hle := congrArg (fun L : Pos →L[ℝ] ℝ => L e)
    ((trkH2_eval_fderiv hfg' e).symm.trans (hloc.fderiv_eq.trans hmp.fderiv))
  change fderiv ℝ (fderiv ℝ (fun y => f y * g y)) x e e =
    (f x * fderiv ℝ (fderiv ℝ g) x e e + fderiv ℝ g x e * fderiv ℝ f x e) +
    (g x * fderiv ℝ (fderiv ℝ f) x e e + fderiv ℝ f x e * fderiv ℝ g x e) at hle
  rw [hle]
  ring

/-- The relative velocity Laplacian obeys the two-term product rule
with the Euclidean gradient as its cross term. -/
theorem trkH2_laplacian_mul_pos {f g : Pos → ℝ} {x : Pos} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    Laplacian.laplacian (fun y => f y * g y) x =
      f x * Laplacian.laplacian g x + g x * Laplacian.laplacian f x +
        2 * inner ℝ (gradient f x) (gradient g x) := by
  let e := stdOrthonormalBasis ℝ Pos
  have he (p : Pos → ℝ) : Laplacian.laplacian p x =
      ∑ i, fderiv ℝ (fderiv ℝ p) x (e i) (e i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,e]
  rw [he,he,he]
  simp_rw [trkH2_second_mul_diag hf hg, Finset.sum_add_distrib, ← Finset.mul_sum,
    mul_assoc]
  congr 2
  rw [← e.sum_inner_mul_inner (gradient f x) (gradient g x), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain hF := (hf.differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt.fderiv
  obtain hG := (hg.differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt.fderiv
  rw [hF,hG]
  simp [InnerProductSpace.toDual]



/-- Product rule for the `k`-particle generator `genK`. -/
lemma trkH2_genK_mul {k : ℕ} (σ : ℝ) {f g : (Fin k → Phase) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (z : Fin k → Phase) (β : Fin k → Pos) :
    genK σ (fun y => f y * g y) z β =
      f z * genK σ g z β + g z * genK σ f z β +
        σ * 2 * ∑ i : Fin k, inner ℝ
          (gradient (fun v : Pos => f (Function.update z i ((z i).1, v))) (z i).2)
          (gradient (fun v : Pos => g (Function.update z i ((z i).1, v))) (z i).2) := by
  have hfX : ∀ i : Fin k,
      ContDiff ℝ 2 (fun x : Pos => f (Function.update z i (x, (z i).2))) :=
    fun i => trkX2_sliceX_contDiff hf z i
  have hgX : ∀ i : Fin k,
      ContDiff ℝ 2 (fun x : Pos => g (Function.update z i (x, (z i).2))) :=
    fun i => trkX2_sliceX_contDiff hg z i
  have hfV : ∀ i : Fin k,
      ContDiff ℝ 2 (fun v : Pos => f (Function.update z i ((z i).1, v))) :=
    fun i => trkX2_sliceV_contDiff hf z i
  have hgV : ∀ i : Fin k,
      ContDiff ℝ 2 (fun v : Pos => g (Function.update z i ((z i).1, v))) :=
    fun i => trkX2_sliceV_contDiff hg z i
  have hupd : ∀ i : Fin k, Function.update z i ((z i).1, (z i).2) = z := by
    intro i
    exact Function.update_eq_self i z
  have hgradX : ∀ i : Fin k,
      gradient (fun x : Pos => f (Function.update z i (x, (z i).2)) * g (Function.update z i (x, (z i).2))) (z i).1 =
        f z • gradient (fun x : Pos => g (Function.update z i (x, (z i).2))) (z i).1
          + g z • gradient (fun x : Pos => f (Function.update z i (x, (z i).2))) (z i).1 := by
    intro i
    have hfun : (fun x : Pos => f (Function.update z i (x, (z i).2)) * g (Function.update z i (x, (z i).2))) =
        fun x : Pos => f (Function.update z i (x, (z i).2))
          * g (Function.update z i (x, (z i).2)) := by
      funext x
      rfl
    rw [hfun, trkH2_gradient_mul_pos
      (((hfX i).contDiffAt).differentiableAt (by norm_num))
      (((hgX i).contDiffAt).differentiableAt (by norm_num))]
    rw [hupd i]
  have hgradV : ∀ i : Fin k,
      gradient (fun v : Pos => f (Function.update z i ((z i).1, v)) * g (Function.update z i ((z i).1, v))) (z i).2 =
        f z • gradient (fun v : Pos => g (Function.update z i ((z i).1, v))) (z i).2
          + g z • gradient (fun v : Pos => f (Function.update z i ((z i).1, v))) (z i).2 := by
    intro i
    have hfun : (fun v : Pos => f (Function.update z i ((z i).1, v)) * g (Function.update z i ((z i).1, v))) =
        fun v : Pos => f (Function.update z i ((z i).1, v))
          * g (Function.update z i ((z i).1, v)) := by
      funext v
      rfl
    rw [hfun, trkH2_gradient_mul_pos
      (((hfV i).contDiffAt).differentiableAt (by norm_num))
      (((hgV i).contDiffAt).differentiableAt (by norm_num))]
    rw [hupd i]
  have hlapV : ∀ i : Fin k,
      Laplacian.laplacian (fun v : Pos => f (Function.update z i ((z i).1, v)) * g (Function.update z i ((z i).1, v))) (z i).2 =
        f z * Laplacian.laplacian (fun v : Pos => g (Function.update z i ((z i).1, v))) (z i).2
          + g z * Laplacian.laplacian (fun v : Pos => f (Function.update z i ((z i).1, v))) (z i).2
          + 2 * inner ℝ
              (gradient (fun v : Pos => f (Function.update z i ((z i).1, v))) (z i).2)
              (gradient (fun v : Pos => g (Function.update z i ((z i).1, v))) (z i).2) := by
    intro i
    have hfun : (fun v : Pos => f (Function.update z i ((z i).1, v)) * g (Function.update z i ((z i).1, v))) =
        fun v : Pos => f (Function.update z i ((z i).1, v))
          * g (Function.update z i ((z i).1, v)) := by
      funext v
      rfl
    rw [hfun]
    have h := trkH2_laplacian_mul_pos
      ((hfV i).contDiffAt (x := (z i).2)) ((hgV i).contDiffAt (x := (z i).2))
    rw [hupd i] at h
    exact h
  have hterm : ∀ i : Fin k,
      (inner ℝ (z i).2
          (gradient (fun x : Pos => f (Function.update z i (x, (z i).2)) * g (Function.update z i (x, (z i).2))) (z i).1)
        + inner ℝ (β i)
          (gradient (fun v : Pos => f (Function.update z i ((z i).1, v)) * g (Function.update z i ((z i).1, v))) (z i).2)
        + σ * Laplacian.laplacian
          (fun v : Pos => f (Function.update z i ((z i).1, v)) * g (Function.update z i ((z i).1, v))) (z i).2)
      = (f z * (inner ℝ (z i).2
            (gradient (fun x : Pos => g (Function.update z i (x, (z i).2))) (z i).1)
          + inner ℝ (β i)
            (gradient (fun v : Pos => g (Function.update z i ((z i).1, v))) (z i).2)
          + σ * Laplacian.laplacian
            (fun v : Pos => g (Function.update z i ((z i).1, v))) (z i).2)
        + g z * (inner ℝ (z i).2
            (gradient (fun x : Pos => f (Function.update z i (x, (z i).2))) (z i).1)
          + inner ℝ (β i)
            (gradient (fun v : Pos => f (Function.update z i ((z i).1, v))) (z i).2)
          + σ * Laplacian.laplacian
            (fun v : Pos => f (Function.update z i ((z i).1, v))) (z i).2))
        + σ * 2 * inner ℝ
            (gradient (fun v : Pos => f (Function.update z i ((z i).1, v))) (z i).2)
            (gradient (fun v : Pos => g (Function.update z i ((z i).1, v))) (z i).2) := by
    intro i
    rw [hgradX i, hgradV i, hlapV i]
    simp only [real_inner_smul_right, inner_add_right]
    ring
  unfold genK
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]

end VPFPChaos.Tracking.H2
