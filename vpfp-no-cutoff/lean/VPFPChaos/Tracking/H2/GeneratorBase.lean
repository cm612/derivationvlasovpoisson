module

public import VPFPChaos.Tracking.Interface.H2
public import VPFPChaos.Tracking.H2.Force
public import VPFPChaos.Tracking.X2.X2GenKChain
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# H2 generator algebra: definitions and one-variable calculus

This file introduces the pulled-back test, the exterior exponential phase, the flux
density, the scalar source density and the signed rate attached to the H2 weight,
together with the one-variable gradient and Laplacian rules used to compute the
`n`-particle generator.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2

/-- The first `k` phases of an `n`-particle configuration. -/
noncomputable def trkH2_sub {n k : ℕ} (hk : k ≤ n) (z : Fin n → Phase) : Fin k → Phase :=
  fun i => z (Fin.castLE hk i)

/-- Pull-back of a `k`-particle test to `n` particles. -/
noncomputable def trkH2_psiPre {n k : ℕ} (hk : k ≤ n)
    (ψ : (Fin k → Phase) → ℝ) (z : Fin n → Phase) : ℝ :=
  ψ (trkH2_sub hk z)

/-- The exterior exponential phase `∑_{j>k}(u(s,z_j)-m_t)`. -/
noncomputable def trkH2_extPhi (k : ℕ) {n : ℕ} (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ)
    (t s : ℝ) (z : Fin n → Phase) : ℝ :=
  ∑ j : Fin n, if k ≤ (j : ℕ) then (u s (z j) - mfun t) else 0

/-- The weighted test `ψ(Z_{1:k}) exp(α ∑_{j>k}(u(s,Z_j)-m_t))` before the rate integral. -/
noncomputable def trkH2_weightedTest {n k : ℕ} (hk : k ≤ n)
    (ψ : (Fin k → Phase) → ℝ) (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ) (t α s : ℝ)
    (z : Fin n → Phase) : ℝ :=
  trkH2_psiPre hk ψ z * Real.exp (α * trkH2_extPhi k u mfun t s z)

/-- The flux density of the `k`-particle forward equation, evaluated on a configuration. -/
noncomputable def trkH2_fluxAt (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n k : ℕ} (hk : k ≤ n) (s : ℝ) (ψ : (Fin k → Phase) → ℝ) (z : Fin n → Phase) : ℝ :=
  ∑ i : Fin k, inner ℝ
    (trkH2_c φ a N E (fun _ => z) s (Fin.castLE hk i)
      + (N : ℝ)⁻¹ • ∑ j : Fin n, if k ≤ (j : ℕ) then
          trkH2_A φ a ((z (Fin.castLE hk i)).1 - (z j).1) else 0)
    (gradient (fun v : Pos => ψ (Function.update (trkH2_sub hk z) i
      (((trkH2_sub hk z) i).1, v))) ((trkH2_sub hk z) i).2)

/-- The scalar source density of the H2 forward equation, evaluated on a configuration. -/
noncomputable def trkH2_sourceAt (φ : Pos → ℝ) (N : ℕ) (ν : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ) (Gfun : ℝ → Phase → Pos)
    (s : ℝ) (z : Fin n → Phase) : ℝ :=
  -α * ∑ i : Fin k,
      inner ℝ (trkH2_c φ (trkH2_a N) N E (fun _ => z) s (Fin.castLE hk i))
        (Gfun s (z (Fin.castLE hk i)))
    + (α / (N : ℝ)) * (∑ j : Fin n,
        if k ≤ (j : ℕ) then
          ∑ i : Fin n,
            if i ≠ j then
              inner ℝ (trkH2_A φ (trkH2_a N) ((z j).1 - (z i).1))
                (Gfun s (z j))
            else 0
        else 0)
    + ν * α ^ 2 * ∑ j : Fin n,
        if k ≤ (j : ℕ) then ‖Gfun s (z j)‖ ^ 2 else 0

/-- The signed rate `α ∑_j c_j · G_j` coming from the exponential integral of the weight. -/
noncomputable def trkH2_rate (φ : Pos → ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    (Gfun : ℝ → Phase → Pos) {n : ℕ} (α : ℝ) (s : ℝ) (z : Fin n → Phase) : ℝ :=
  α * ∑ j : Fin n,
    inner ℝ (trkH2_c φ (trkH2_a N) N E (fun _ => z) s j) (Gfun s (z j))

/-- After the interface parenthesization repair, the scalar source on a fixed
configuration is exactly the intended TeX source `trkH2_sourceAt`. -/
lemma trkH2_source_const (φ : Pos → ℝ) (N : ℕ) (ν : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ) (u : ℝ → Phase → ℝ)
    (Gfun : ℝ → Phase → Pos) (s : ℝ) (z : Fin n → Phase)
    (ω : Config n × Noise n) :
    trkH2_source φ N ν E k hk α u Gfun (fun _ _ => z) s ω =
      trkH2_sourceAt φ N ν E k hk α Gfun s z := rfl

/-- Gradient of a constant multiple of a scalar function on `Pos`. -/
lemma trkH2_gradient_const_mul {f : Pos → ℝ} (c : ℝ) {x : Pos}
    (hf : DifferentiableAt ℝ f x) :
    gradient (fun y : Pos => c * f y) x = c • gradient f x := by
  have hfd : HasFDerivAt (fun y : Pos => c * f y) (c • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_mul c
  refine ext_inner_left ℝ fun d => ?_
  rw [trkX2_inner_gradient_eq, hfd.fderiv]
  change c * fderiv ℝ f x d = inner ℝ d (c • gradient f x)
  rw [real_inner_smul_right, trkX2_inner_gradient_eq]


/-- Gradient of a pointwise product on `Pos`. -/
lemma trkH2_gradient_mul_pos {f g : Pos → ℝ} {x : Pos}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y : Pos => f y * g y) x =
      f x • gradient g x + g x • gradient f x := by
  have hfd : HasFDerivAt (fun y : Pos => f y * g y)
      (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  refine ext_inner_left ℝ fun c => ?_
  rw [trkX2_inner_gradient_eq, hfd.fderiv]
  change f x * fderiv ℝ g x c + g x * fderiv ℝ f x c =
    inner ℝ c (f x • gradient g x + g x • gradient f x)
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    trkX2_inner_gradient_eq, trkX2_inner_gradient_eq]

/-- Gradient is unchanged by adding a constant. -/
lemma trkH2_gradient_add_const {f : Pos → ℝ} (c : ℝ) (x : Pos) :
    gradient (fun y : Pos => f y + c) x = gradient f x := by
  unfold gradient
  rw [fderiv_add_const]

/-- Gradient is unchanged by adding a constant on the left. -/
lemma trkH2_gradient_const_add {f : Pos → ℝ} (c : ℝ) (x : Pos) :
    gradient (fun y : Pos => c + f y) x = gradient f x := by
  have h : (fun y : Pos => c + f y) = fun y : Pos => f y + c := by
    funext y; ring
  rw [h, trkH2_gradient_add_const]

/-- Laplacian of a constant multiple of a scalar function on `Pos`. -/
lemma trkH2_laplacian_const_mul {f : Pos → ℝ} (c : ℝ) {x : Pos}
    (hf : ContDiffAt ℝ 2 f x) :
    Laplacian.laplacian (fun y : Pos => c * f y) x =
      c * Laplacian.laplacian f x := by
  have h := InnerProductSpace.laplacian_smul (𝕜 := ℝ) c hf
  have hfun : (c • f : Pos → ℝ) = fun y : Pos => c * f y := by
    funext y
    simp
  rw [hfun] at h
  simpa [smul_eq_mul] using h

/-- Laplacian is unchanged by adding a constant. -/
lemma trkH2_laplacian_add_const {f : Pos → ℝ} (c : ℝ) {x : Pos}
    (hf : ContDiffAt ℝ 2 f x) :
    Laplacian.laplacian (fun y : Pos => f y + c) x =
      Laplacian.laplacian f x := by
  have hconst : ContDiffAt ℝ 2 (fun _ : Pos => c) x := contDiffAt_const
  have h := hf.laplacian_add hconst
  have hfun : f + (fun _ : Pos => c) = fun y : Pos => f y + c := by
    funext y
    simp
  rw [hfun] at h
  simpa using h

/-- Laplacian is unchanged by adding a constant on the left. -/
lemma trkH2_laplacian_const_add {f : Pos → ℝ} (c : ℝ) {x : Pos}
    (hf : ContDiffAt ℝ 2 f x) :
    Laplacian.laplacian (fun y : Pos => c + f y) x =
      Laplacian.laplacian f x := by
  have h : (fun y : Pos => c + f y) = fun y : Pos => f y + c := by
    funext y; ring
  rw [h, trkH2_laplacian_add_const c hf]

/-- A `C²` function on phase space has `C²` slices. -/
lemma trkH2_contDiffAt_sliceX {f : Phase → ℝ} (hf : ContDiff ℝ 2 f)
    (z : Phase) : ContDiff ℝ 2 (fun x : Pos => f (x, z.2)) := by
  have hline : ContDiff ℝ 2 (fun x : Pos => ((x, z.2) : Phase)) :=
    contDiff_id.prodMk contDiff_const
  exact hf.comp hline

/-- A `C²` function on phase space has `C²` velocity slices. -/
lemma trkH2_contDiffAt_sliceV {f : Phase → ℝ} (hf : ContDiff ℝ 2 f)
    (z : Phase) : ContDiff ℝ 2 (fun v : Pos => f (z.1, v)) := by
  have hline : ContDiff ℝ 2 (fun v : Pos => ((z.1, v) : Phase)) :=
    contDiff_const.prodMk contDiff_id
  exact hf.comp hline

end VPFPChaos.Tracking.H2
