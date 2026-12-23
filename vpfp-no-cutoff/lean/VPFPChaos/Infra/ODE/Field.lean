module

public import VPFPChaos.Setting.Particles
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The particle vector field: smoothness, continuity and Lipschitz bounds

Infrastructure for gate G1 (PLAN D2). With `c = √(2σ)`, the particle system (C4) becomes an
ODE for the phase-space state `S i = (X_i, Y_i)`, where `Y_i = V_i - c w_i(t)`:
`X_i' = Y_i + c w_i(t)`, `Y_i' = F_i(X)`. This file gives the vector field `partField` and its
properties on the open set `𝒪` (`collisionFree`): continuity in `(t, S)`, and Lipschitz bounds
in `S` uniform in `t` on compact subsets of `𝒪`. The kernel is `C^1` off the periods
(`g_smooth`, `K_eq`).

Main declarations: `isOpen_collisionFree`, `kernel_contDiffOn`, `force_contDiffOn`,
`partField`, `partField_continuousOn`, `partField_lipschitzOn`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

/-- The periods form a closed set. -/
theorem isClosed_periods (G : Geometry) : IsClosed G.periods := by
  cases G with
  | whole => exact isClosed_singleton
  | torus =>
    have hL : Geometry.lattice = ⋂ i : Fin 3, (fun y : Pos => y i) ⁻¹'
        Set.range (fun n : ℤ => (n : ℝ)) := by
      ext y
      simp only [Geometry.lattice, Set.mem_iInter, Set.mem_preimage, Set.mem_range, eq_comm]
      rfl
    show IsClosed Geometry.lattice
    rw [hL]
    refine isClosed_iInter fun i => ?_
    exact Real.isClosed_range_intCast.preimage (by fun_prop)

/-- The collision-free set `𝒪` is open in configuration space (paper L81-88). -/
theorem isOpen_collisionFree (G : Geometry) (N : ℕ) : IsOpen (collisionFree G N) := by
  have hO : IsOpen (G.periods)ᶜ := (isClosed_periods G).isOpen_compl
  have hset : collisionFree G N = ⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i ≠ j),
      (fun z : Config N => (z i).1 - (z j).1) ⁻¹' (G.periods)ᶜ := by
    ext z
    simp [collisionFree]
  rw [hset]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, Set.iInter_true]
    exact hO.preimage (by fun_prop)

/-- The kernel is `C^1` off the periods (decision C2: `K = -∇g` there, `g` smooth off them). -/
theorem kernel_contDiffOn (I : Interaction) : ContDiffOn ℝ 1 I.K I.geom.periodsᶜ := by
  have hopen : IsOpen I.geom.periodsᶜ := (isClosed_periods I.geom).isOpen_compl
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ I.g) I.geom.periodsᶜ :=
    I.g_smooth.fderiv_of_isOpen hopen (m := 1) (by norm_cast)
  have hgrad : ContDiffOn ℝ 1 (fun x => -gradient I.g x) I.geom.periodsᶜ := by
    have hT : ContDiff ℝ 1 (InnerProductSpace.toDual ℝ Pos).symm :=
      (InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.contDiff
    have : (fun x => -gradient I.g x) = fun x => -((InnerProductSpace.toDual ℝ Pos).symm
        (fderiv ℝ I.g x)) := rfl
    rw [this]
    exact (hT.comp_contDiffOn hfd).neg
  refine hgrad.congr fun x hx => ?_
  exact I.K_eq x hx

/-- The position difference `X_i - X_j` is smooth as a function of the configuration. -/
theorem diff_contDiff (N : ℕ) (i j : Fin N) :
    ContDiff ℝ ⊤ (fun z : Config N => (z i).1 - (z j).1) := by
  have hi : ContDiff ℝ ⊤ (fun z : Config N => (z i).1) :=
    contDiff_fst.comp (contDiff_apply ℝ (fun _ : Fin N => Phase) i)
  have hj : ContDiff ℝ ⊤ (fun z : Config N => (z j).1) :=
    contDiff_fst.comp (contDiff_apply ℝ (fun _ : Fin N => Phase) j)
  exact hi.sub hj

/-- The force is `C^1` on the collision-free set. -/
theorem force_contDiffOn (I : Interaction) (N : ℕ) :
    ContDiffOn ℝ 1 (fun z : Config N => fun i => force I N z i) (collisionFree I.geom N) := by
  refine contDiffOn_pi' (fun i => ?_)
  show ContDiffOn ℝ 1 (fun z : Config N => ((N : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i,
    I.K ((z i).1 - (z j).1)) (collisionFree I.geom N)
  refine ContDiffOn.const_smul _ (ContDiffOn.sum fun j hj => ?_)
  refine (kernel_contDiffOn I).comp ((diff_contDiff N i j).contDiffOn.of_le (by simp)) ?_
  intro z hz
  exact hz i j (Finset.ne_of_mem_erase hj).symm

/-- A `C^1` map on an open set is locally Lipschitz there. -/
theorem locallyLipschitzOn_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {f : E → F} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 1 f s) : LocallyLipschitzOn s f := by
  intro x hx
  obtain ⟨K, t, ht, hL⟩ := (hf.contDiffAt (hs.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩

/-- The phase-space particle field at time `t`: `(X, Y) ↦ (Y + c w(t), F(X))` with `c = √(2σ)`,
componentwise on `Config N = Fin N → Phase`. Its default values are never used: it is only
evaluated on `𝒪`, where `force` is the genuine force. -/
noncomputable def partField (I : Interaction) (N : ℕ) (w : Fin N → C(ℝ≥0, Pos)) (t : ℝ)
    (S : Config N) : Config N :=
  fun i => ((S i).2 + Real.sqrt (2 * I.σ) • noiseAt (w i) t, force I N S i)

/-- The particle field is jointly continuous in `(t, S)` on `ℝ × 𝒪`. -/
theorem partField_continuousOn (I : Interaction) (N : ℕ) (w : Fin N → C(ℝ≥0, Pos)) :
    ContinuousOn (fun p : ℝ × Config N => partField I N w p.1 p.2)
      (univ ×ˢ collisionFree I.geom N) := by
  have hforce : ContinuousOn (fun p : ℝ × Config N => fun i => force I N p.2 i)
      (univ ×ˢ collisionFree I.geom N) :=
    (force_contDiffOn I N).continuousOn.comp continuousOn_snd fun p hp => hp.2
  refine continuousOn_pi.2 fun i => ?_
  refine ContinuousOn.prodMk ?_ ?_
  · refine Continuous.continuousOn ?_
    have hn : Continuous (fun t : ℝ => noiseAt (w i) t) :=
      (w i).continuous.comp continuous_real_toNNReal
    exact (((continuous_apply i).comp continuous_snd).snd).add
      ((continuous_const (y := Real.sqrt (2 * I.σ))).smul (hn.comp continuous_fst))
  · exact (continuous_apply i).comp_continuousOn hforce

/-- On a compact subset of `𝒪`, the particle field is Lipschitz in `S`, uniformly in `t`. -/
theorem partField_lipschitzOn (I : Interaction) (N : ℕ) (w : Fin N → C(ℝ≥0, Pos))
    {Kc : Set (Config N)} (hKc : IsCompact Kc) (hsub : Kc ⊆ collisionFree I.geom N) :
    ∃ M : ℝ≥0, ∀ t : ℝ, LipschitzOnWith M (partField I N w t) Kc := by
  have hLL : LocallyLipschitzOn (collisionFree I.geom N) (fun z : Config N => fun i => force I N z i) :=
    locallyLipschitzOn_of_contDiffOn (isOpen_collisionFree I.geom N) (force_contDiffOn I N)
  obtain ⟨Lf, hLf⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKc (hLL.mono hsub)
  refine ⟨Lf + 1, fun t => ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have hF : dist (fun i => force I N x i) (fun i => force I N y i) ≤ (Lf : ℝ) * dist x y :=
    hLf.dist_le_mul x hx y hy
  have hd : 0 ≤ dist x y := dist_nonneg
  rw [NNReal.coe_add, NNReal.coe_one]
  refine dist_pi_le_iff (by positivity) |>.2 fun i => ?_
  unfold partField
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · rw [dist_add_right]
    have h1 : dist (x i).2 (y i).2 ≤ dist (x i) (y i) := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    have h2 : dist (x i) (y i) ≤ dist x y := dist_le_pi_dist x y i
    nlinarith [mul_nonneg (NNReal.coe_nonneg Lf) hd]
  · have h3 : dist (force I N x i) (force I N y i) ≤ dist (fun i => force I N x i) (fun i => force I N y i) :=
      dist_le_pi_dist _ _ i
    nlinarith [mul_nonneg (NNReal.coe_nonneg Lf) hd]

end VPFPChaos
