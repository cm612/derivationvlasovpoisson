module

public import RieszChaos.ProofsB.S10.Corrected.Defs
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-! # Analytic layer of the step identities (IDN part B, file A)

Joint `C¹` primitives, the directional formula `mathcalTsGen G = D G (1,-1,dir)`
for jointly `C¹` integrands, and the linear/chain/FTC rules for `mathcalTsGen`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-- The Newton direction of a configuration: each mark moves with its velocity
and with its Newton acceleration. -/
noncomputable def idnb_dir (α : ℝ) (N : ℕ) (Z : Config N) : Config N :=
  fun k => (velocity (Z k), newtonAccel α N Z k)

/-- Joint `C¹` regularity of the upper-limit primitive of a jointly `C¹` integrand. -/
theorem idnb_primitive_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {g : ℝ → ℝ → Config N → E}
    (hg : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => g p.1 p.2.1 p.2.2)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => ∫ q in (0 : ℝ)..p.2.1, g p.1 q p.2.2) := by
  have h2 : ContDiff ℝ 1 (fun z : (ℝ × ℝ × Config N) × ℝ =>
      (z.1.1, z.1.2.1 * z.2, z.1.2.2)) := by fun_prop
  have h3 := hg.comp h2
  have hf : ContDiff ℝ 1 (fun z : (ℝ × ℝ × Config N) × ℝ =>
      z.1.2.1 • g z.1.1 (z.1.2.1 * z.2) z.1.2.2) :=
    (by fun_prop : ContDiff ℝ 1 (fun z : (ℝ × ℝ × Config N) × ℝ => z.1.2.1)).smul h3
  have hP := ContDiff.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1) (n := 1) hf
  have key : (fun p : ℝ × ℝ × Config N => ∫ q in (0 : ℝ)..p.2.1, g p.1 q p.2.2) =
      (fun x : ℝ × ℝ × Config N => ∫ t in (0 : ℝ)..1,
        (fun z : (ℝ × ℝ × Config N) × ℝ => z.1.2.1 • g z.1.1 (z.1.2.1 * z.2) z.1.2.2) (x, t)) := by
    funext x
    have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun q => g x.1 q x.2.2) x.2.1
    simp only [mul_zero, mul_one] at h
    rw [← h]
    show _ = ∫ t in (0 : ℝ)..1, x.2.1 • g x.1 (x.2.1 * t) x.2.2
    rw [intervalIntegral.integral_smul]
  rw [key]
  exact hP

/-- Directional formula for the primitive: derivative in the `(σ, Z)` and upper-limit directions. -/
theorem idnb_primitive_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {g : ℝ → ℝ → Config N → E}
    (hg : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => g p.1 p.2.1 p.2.2))
    (σ u : ℝ) (Z : Config N) (h1 h2 : ℝ) (h3 : Config N) :
    fderiv ℝ (fun p : ℝ × ℝ × Config N => ∫ q in (0 : ℝ)..p.2.1, g p.1 q p.2.2)
        (σ, u, Z) (h1, h2, h3) =
      (∫ q in (0 : ℝ)..u,
        fderiv ℝ (fun p : ℝ × ℝ × Config N => g p.1 p.2.1 p.2.2) (σ, q, Z) (h1, 0, h3)) +
        h2 • g σ u Z := by
  set P : ℝ × ℝ × Config N → E := fun p => ∫ q in (0 : ℝ)..p.2.1, g p.1 q p.2.2 with hPdef
  have hP : ContDiff ℝ 1 P := idnb_primitive_contDiff hg
  have hPd : HasFDerivAt P (fderiv ℝ P (σ, u, Z)) (σ, u, Z) :=
    ((hP.differentiable (by norm_num)) _).hasFDerivAt
  -- continuity of the integrand in the integration variable
  have hcont : ∀ (x : ℝ) (y : Config N), Continuous (fun q : ℝ => g x q y) := by
    intro x y
    have hc : Continuous (fun q : ℝ => ((x, q, y) : ℝ × ℝ × Config N)) := by fun_prop
    exact (hg.continuous.comp hc)
  -- the upper-limit direction
  have hu : fderiv ℝ P (σ, u, Z) (0, 1, 0) = g σ u Z := by
    have hl : HasDerivAt (fun t : ℝ => ((σ, t, Z) : ℝ × ℝ × Config N))
        ((0, 1, 0) : ℝ × ℝ × Config N) u :=
      (hasDerivAt_const u σ).prodMk ((hasDerivAt_id u).prodMk (hasDerivAt_const u Z))
    have h1 := hPd.comp_hasDerivAt u hl
    have h2 : HasDerivAt (fun t : ℝ => ∫ q in (0 : ℝ)..t, g σ q Z) (g σ u Z) u :=
      (((hcont σ Z).integral_hasStrictDerivAt 0 u)).hasDerivAt
    exact h1.unique h2
  -- the `(σ, Z)` directions, at fixed upper limit
  have hx : fderiv ℝ P (σ, u, Z) (h1, 0, h3) =
      ∫ q in (0 : ℝ)..u,
        fderiv ℝ (fun p : ℝ × ℝ × Config N => g p.1 p.2.1 p.2.2) (σ, q, Z) (h1, 0, h3) := by
    set ℓ : ℝ → ℝ × ℝ × Config N := fun t => (σ + t * h1, u, Z + t • h3) with hℓ
    have hℓd : HasDerivAt ℓ ((h1, 0, h3) : ℝ × ℝ × Config N) 0 := by
      have a1 : HasDerivAt (fun t : ℝ => σ + t * h1) h1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h1).const_add σ
      have a3 : HasDerivAt (fun t : ℝ => Z + t • h3) h3 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h3).const_add Z
      exact a1.prodMk ((hasDerivAt_const (0 : ℝ) u).prodMk a3)
    have hℓ0 : ℓ 0 = (σ, u, Z) := by simp [hℓ]
    -- right-hand side: differentiation under the integral in the parameter `t`
    set F : ℝ → ℝ → E := fun t q => g (σ + t * h1) q (Z + t • h3) with hF
    set F' : ℝ → ℝ → E := fun t q =>
      fderiv ℝ (fun p : ℝ × ℝ × Config N => g p.1 p.2.1 p.2.2)
        (σ + t * h1, q, Z + t • h3) (h1, 0, h3) with hF'
    have hFd : ∀ t q, HasDerivAt (fun t' => F t' q) (F' t q) t := by
      intro t q
      have hl : HasDerivAt (fun t' : ℝ => ((σ + t' * h1, q, Z + t' • h3) : ℝ × ℝ × Config N))
          ((h1, 0, h3) : ℝ × ℝ × Config N) t := by
        have a1 : HasDerivAt (fun t' : ℝ => σ + t' * h1) h1 t := by
          simpa using ((hasDerivAt_id t).mul_const h1).const_add σ
        have a3 : HasDerivAt (fun t' : ℝ => Z + t' • h3) h3 t := by
          simpa using ((hasDerivAt_id t).smul_const h3).const_add Z
        exact a1.prodMk ((hasDerivAt_const t q).prodMk a3)
      have hgd : HasFDerivAt (fun p : ℝ × ℝ × Config N => g p.1 p.2.1 p.2.2)
          (fderiv ℝ (fun p : ℝ × ℝ × Config N => g p.1 p.2.1 p.2.2)
            (σ + t * h1, q, Z + t • h3))
          (σ + t * h1, q, Z + t • h3) :=
        ((hg.differentiable (by norm_num)) _).hasFDerivAt
      exact hgd.comp_hasDerivAt t hl
    have hcontF' : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) := by
      have hfd : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ × Config N => g p.1 p.2.1 p.2.2)
          (σ + p.1 * h1, p.2, Z + p.1 • h3)) := by
        have hc := hg.continuous_fderiv (by norm_num)
        have hm : Continuous (fun p : ℝ × ℝ => ((σ + p.1 * h1, p.2, Z + p.1 • h3) :
            ℝ × ℝ × Config N)) := by fun_prop
        exact hc.comp hm
      exact hfd.clm_apply continuous_const
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.prod
      (isCompact_uIcc (a := (0 : ℝ)) (b := u))).exists_bound_of_continuousOn
      hcontF'.continuousOn
    have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (F := F) (F' := F') (x₀ := (0 : ℝ)) (s := Icc (-1 : ℝ) 1) (a := 0) (b := u)
      (bound := fun _ => C) (Icc_mem_nhds (by norm_num) (by norm_num))
      (Filter.Eventually.of_forall (fun t => (hcont (σ + t * h1) (Z + t • h3)).aestronglyMeasurable))
      (Continuous.intervalIntegrable (hcont (σ + (0 : ℝ) * h1) (Z + (0 : ℝ) • h3)) 0 u)
      (by
        have hc0 : Continuous (fun q : ℝ => F' 0 q) :=
          hcontF'.comp (by fun_prop : Continuous fun q : ℝ => ((0 : ℝ), q))
        exact hc0.aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun t ht x hx =>
        hC (x, t) ⟨hx, Set.uIoc_subset_uIcc ht⟩))
      intervalIntegrable_const
      (Filter.Eventually.of_forall (fun t _ x _ => hFd x t))
    have hA := hPd.comp_hasDerivAt_of_eq (0 : ℝ) hℓd hℓ0.symm
    have hfin := hA.unique hderiv.2
    simpa [hF'] using hfin
  have hsplit : ((h1, h2, h3) : ℝ × ℝ × Config N) = (h1, 0, h3) + h2 • ((0, 1, 0) : ℝ × ℝ × Config N) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, hx, hu]

/-- The operator `mathcalTsGen` of a jointly `C¹` function is the derivative in the
direction `(1, -1, dir Z)`. -/
theorem idnb_tsGen_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α T s u : ℝ} {N : ℕ} {Z : Config N} {G : ℝ → ℝ → Config N → E}
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hG : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => G p.1 p.2.1 p.2.2)) :
    mathcalTsGen α T N s u Z G =
      fderiv ℝ (fun p : ℝ × ℝ × Config N => G p.1 p.2.1 p.2.2) (s, u, Z)
        ((1 : ℝ), (-1 : ℝ), idnb_dir α N Z) := by
  classical
  have hHd : HasFDerivAt (fun p : ℝ × ℝ × Config N => G p.1 p.2.1 p.2.2)
      (fderiv ℝ (fun p : ℝ × ℝ × Config N => G p.1 p.2.1 p.2.2) (s, u, Z)) (s, u, Z) :=
    ((hG.differentiable (by norm_num)) _).hasFDerivAt
  set H : ℝ × ℝ × Config N → E := fun p => G p.1 p.2.1 p.2.2 with hH
  set D := fderiv ℝ H (s, u, Z) with hD
  have hσ : HasDerivAt (fun σ : ℝ => G σ u Z) (D (1, 0, 0)) s := by
    have hl : HasDerivAt (fun σ : ℝ => ((σ, u, Z) : ℝ × ℝ × Config N))
        ((1, 0, 0) : ℝ × ℝ × Config N) s :=
      (hasDerivAt_id s).prodMk ((hasDerivAt_const s u).prodMk (hasDerivAt_const s Z))
    exact hHd.comp_hasDerivAt s hl
  have hu : HasDerivAt (fun r : ℝ => G s r Z) (D (0, 1, 0)) u := by
    have hl : HasDerivAt (fun r : ℝ => ((s, r, Z) : ℝ × ℝ × Config N))
        ((0, 1, 0) : ℝ × ℝ × Config N) u :=
      (hasDerivAt_const u s).prodMk ((hasDerivAt_id u).prodMk (hasDerivAt_const u Z))
    exact hHd.comp_hasDerivAt u hl
  have hmem : s ∈ profileTimeInterval T := by
    unfold profileTimeInterval
    exact ⟨hs.1, by linarith [hs.2]⟩
  have huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s := by
    apply UniqueDiffOn.uniqueDiffWithinAt _ hmem
    unfold profileTimeInterval
    exact uniqueDiffOn_Icc (by linarith [hs.1, hs.2])
  have hderivW : derivWithin (fun σ : ℝ => G σ u Z) (profileTimeInterval T) s = D (1, 0, 0) :=
    hσ.hasDerivWithinAt.derivWithin huniq
  have hderivU : deriv (fun r : ℝ => G s r Z) u = D (0, 1, 0) := hu.deriv
  set Lw : Config N →L[ℝ] ℝ × ℝ × Config N :=
    (ContinuousLinearMap.inr ℝ ℝ (ℝ × Config N)).comp (ContinuousLinearMap.inr ℝ ℝ (Config N))
    with hLw
  have hLw_apply : ∀ w : Config N, Lw w = ((0 : ℝ), (0 : ℝ), w) := fun w => by
    simp [hLw]
  set M : Config N →L[ℝ] E := D.comp Lw with hM
  have hk : ∀ k : Fin N,
      fderiv ℝ (fun z : Phase => G s u (Function.update Z k z)) (Z k)
          (idnb_dir α N Z k) =
        M (Function.update 0 k (idnb_dir α N Z k)) := by
    intro k
    have hupd := hasFDerivAt_update (𝕜 := ℝ) (E := fun _ : Fin N => Phase) Z (i := k) (Z k)
    have hf0 := (hasFDerivAt_const u (Z k) : HasFDerivAt (fun _ : Phase => u) _ (Z k)).prodMk hupd
    have hf : HasFDerivAt (fun z : Phase => ((s, u, Function.update Z k z) : ℝ × ℝ × Config N))
        _ (Z k) :=
      (hasFDerivAt_const s (Z k) : HasFDerivAt (fun _ : Phase => s) _ (Z k)).prodMk hf0
    have hHk : HasFDerivAt H D (s, u, Function.update Z k (Z k)) := by
      rw [Function.update_eq_self]
      exact hHd
    have hcomp := hHk.comp (Z k) hf
    rw [show (fun z : Phase => G s u (Function.update Z k z)) =
      H ∘ (fun z : Phase => ((s, u, Function.update Z k z) : ℝ × ℝ × Config N)) from rfl,
      hcomp.fderiv]
    show D _ = D _
    congr 1
    refine Eq.trans ?_ (hLw_apply _).symm
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    funext j
    by_cases hj : j = k
    · subst hj
      simp [Function.update_apply, idnb_dir]
    · simp [Function.update_apply, Pi.single_apply, hj, idnb_dir]
  have hsum : ∑ k : Fin N, M (Function.update 0 k (idnb_dir α N Z k)) = M (idnb_dir α N Z) := by
    rw [← map_sum]
    congr 1
    funext j
    simp [Finset.sum_apply, Function.update_apply]
  have hphase : phaseNewtonGen α N Z (G s u) = M (idnb_dir α N Z) := by
    unfold phaseNewtonGen
    rw [← hsum]
    exact Finset.sum_congr rfl (fun k _ => hk k)
  have hdec : ((1 : ℝ), (-1 : ℝ), idnb_dir α N Z) =
      ((1 : ℝ), (0 : ℝ), (0 : Config N)) + (-1 : ℝ) • ((0 : ℝ), (1 : ℝ), (0 : Config N)) +
        Lw (idnb_dir α N Z) := by
    rw [hLw_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  have hD' : D ((1 : ℝ), (-1 : ℝ), idnb_dir α N Z) =
      D ((1 : ℝ), (0 : ℝ), (0 : Config N)) + (-1 : ℝ) • D ((0 : ℝ), (1 : ℝ), (0 : Config N)) +
        M (idnb_dir α N Z) := by
    rw [hdec]
    simp only [map_add, map_smul]
    rfl
  unfold mathcalTsGen
  rw [hphase, hderivW, hderivU, hD']
  simp only [neg_smul, one_smul]
  abel


/-- Continuity of the directional derivative along a line in the offset variable. -/
theorem idnb_cont_fderiv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {G : ℝ → ℝ → Config N → E}
    (hG : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => G p.1 p.2.1 p.2.2))
    (s : ℝ) (Z : Config N) (w : ℝ × ℝ × Config N) :
    Continuous (fun q : ℝ => fderiv ℝ (fun p : ℝ × ℝ × Config N => G p.1 p.2.1 p.2.2)
      (s, q, Z) w) := by
  have hm : Continuous (fun q : ℝ => ((s, q, Z) : ℝ × ℝ × Config N)) := by fun_prop
  exact ((hG.continuous_fderiv one_ne_zero).comp hm).clm_apply continuous_const

/-- Continuous linear maps commute with the operator `mathcalTsGen`. -/
theorem idnb_tsGen_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {α T s u : ℝ} {N : ℕ} {Z : Config N} {G : ℝ → ℝ → Config N → E}
    (L : E →L[ℝ] F) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hG : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => G p.1 p.2.1 p.2.2)) :
    mathcalTsGen α T N s u Z (fun σ r Z' => L (G σ r Z')) =
      L (mathcalTsGen α T N s u Z G) := by
  have hG' : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => L (G p.1 p.2.1 p.2.2)) :=
    L.contDiff.comp hG
  rw [idnb_tsGen_eq hs hG', idnb_tsGen_eq hs hG]
  have hHd : HasFDerivAt (fun p : ℝ × ℝ × Config N => G p.1 p.2.1 p.2.2)
      (fderiv ℝ (fun p : ℝ × ℝ × Config N => G p.1 p.2.1 p.2.2) (s, u, Z)) (s, u, Z) :=
    ((hG.differentiable (by norm_num)) _).hasFDerivAt
  have hfd : fderiv ℝ (fun p : ℝ × ℝ × Config N => L (G p.1 p.2.1 p.2.2)) (s, u, Z) =
      L.comp (fderiv ℝ (fun p : ℝ × ℝ × Config N => G p.1 p.2.1 p.2.2) (s, u, Z)) :=
    (L.hasFDerivAt.comp (s, u, Z) hHd).fderiv
  rw [hfd]
  rfl

/-- Chain rule for `mathcalTsGen` through a `C¹` map. -/
theorem idnb_tsGen_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {α T s u : ℝ} {N : ℕ} {Z : Config N} {G : ℝ → ℝ → Config N → E} {Ψ : E → F}
    (hΨ : ContDiff ℝ 1 Ψ) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hG : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => G p.1 p.2.1 p.2.2)) :
    mathcalTsGen α T N s u Z (fun σ r Z' => Ψ (G σ r Z')) =
      fderiv ℝ Ψ (G s u Z) (mathcalTsGen α T N s u Z G) := by
  have hG' : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => Ψ (G p.1 p.2.1 p.2.2)) :=
    hΨ.comp hG
  rw [idnb_tsGen_eq hs hG', idnb_tsGen_eq hs hG]
  have hHd : HasFDerivAt (fun p : ℝ × ℝ × Config N => G p.1 p.2.1 p.2.2)
      (fderiv ℝ (fun p : ℝ × ℝ × Config N => G p.1 p.2.1 p.2.2) (s, u, Z)) (s, u, Z) :=
    ((hG.differentiable (by norm_num)) _).hasFDerivAt
  have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ (G s u Z)) (G s u Z) :=
    ((hΨ.differentiable (by norm_num)) _).hasFDerivAt
  have hfd : fderiv ℝ (fun p : ℝ × ℝ × Config N => Ψ (G p.1 p.2.1 p.2.2)) (s, u, Z) =
      (fderiv ℝ Ψ (G s u Z)).comp (fderiv ℝ (fun p : ℝ × ℝ × Config N => G p.1 p.2.1 p.2.2) (s, u, Z)) :=
    (hΨd.comp (s, u, Z) hHd).fderiv
  rw [hfd]
  rfl

/-- The `k`-th mark of a configuration under `mathcalTsGen`. -/
theorem idnb_tsGen_mark {α T s u : ℝ} {N : ℕ} {Z : Config N} (k : Fin N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    mathcalTsGen α T N s u Z (fun _ _ Z' => Z' k) = idnb_dir α N Z k := by
  have hG : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => (fun (_ : ℝ) (_ : ℝ) (Z' : Config N) => Z' k)
      p.1 p.2.1 p.2.2) := by
    fun_prop
  rw [idnb_tsGen_eq hs hG]
  let Λ : ℝ × ℝ × Config N →L[ℝ] Pos × Pos :=
    (ContinuousLinearMap.proj k).comp
      ((ContinuousLinearMap.snd ℝ ℝ (Config N)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Config N)))
  have hΛ : HasFDerivAt (fun p : ℝ × ℝ × Config N => (fun (_ : ℝ) (_ : ℝ) (Z' : Config N) => Z' k)
      p.1 p.2.1 p.2.2) Λ (s, u, Z) := Λ.hasFDerivAt
  rw [hΛ.fderiv]
  rfl

/-- The position/velocity components of `mathcalTsGen` on a configuration. -/
theorem idnb_tsGen_velocity {α T s u : ℝ} {N : ℕ} {Z : Config N} (k : Fin N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    mathcalTsGen α T N s u Z (fun _ _ Z' => velocity (Z' k)) = newtonAccel α N Z k := by
  have h := idnb_tsGen_clm (α := α) (T := T) (N := N) (s := s) (u := u) (Z := Z)
    (ContinuousLinearMap.snd ℝ Pos Pos) (G := fun _ _ Z' => Z' k) hs (by fun_prop)
  have h2 := idnb_tsGen_mark (α := α) (T := T) (s := s) (u := u) (Z := Z) k hs
  change mathcalTsGen α T N s u Z (fun _ _ Z' => (ContinuousLinearMap.snd ℝ Pos Pos) (Z' k)) = _
  rw [h, h2]
  rfl

/-- Evaluation of a finite sum of continuous linear maps. -/
theorem idnb_clm_sum_apply {X Y ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (S : Finset ι) (A : ι → X →L[ℝ] Y) (v : X) :
    (∑ i ∈ S, A i) v = ∑ i ∈ S, A i v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Additivity of `mathcalTsGen` for a finite sum of jointly `C¹` integrands. -/
theorem idnb_tsGen_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α T s u : ℝ} {N : ℕ} {Z : Config N} {ι : Type*} (S : Finset ι)
    {G : ι → ℝ → ℝ → Config N → E} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hG : ∀ i ∈ S, ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => G i p.1 p.2.1 p.2.2)) :
    mathcalTsGen α T N s u Z (fun σ r Z' => ∑ i ∈ S, G i σ r Z') =
      ∑ i ∈ S, mathcalTsGen α T N s u Z (G i) := by
  have hsum : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => ∑ i ∈ S, G i p.1 p.2.1 p.2.2) :=
    ContDiff.sum (fun i hi => hG i hi)
  rw [idnb_tsGen_eq hs hsum]
  have hd : ∀ i ∈ S, HasFDerivAt (fun p : ℝ × ℝ × Config N => G i p.1 p.2.1 p.2.2)
      (fderiv ℝ (fun p : ℝ × ℝ × Config N => G i p.1 p.2.1 p.2.2) (s, u, Z)) (s, u, Z) :=
    fun i hi => ((hG i hi).differentiable (by norm_num) _).hasFDerivAt
  rw [Finset.sum_congr rfl (fun i hi => idnb_tsGen_eq hs (hG i hi))]
  have hfd : fderiv ℝ (fun p : ℝ × ℝ × Config N => ∑ i ∈ S, G i p.1 p.2.1 p.2.2) (s, u, Z) =
      ∑ i ∈ S, fderiv ℝ (fun p : ℝ × ℝ × Config N => G i p.1 p.2.1 p.2.2) (s, u, Z) :=
    by
      have h2 := (HasFDerivAt.sum hd).fderiv
      rw [Finset.sum_fn] at h2
      exact h2
  rw [hfd]
  rw [idnb_clm_sum_apply]

/-- The FTC commutation identity for `mathcalTsGen` (the primitive in the offset). -/
theorem idnb_tsGen_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {α T s u : ℝ} {N : ℕ} {Z : Config N} {g : ℝ → ℝ → Config N → E}
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hg : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => g p.1 p.2.1 p.2.2)) :
    mathcalTsGen α T N s u Z (fun σ r Z' => ∫ q in (0 : ℝ)..r, g σ q Z') =
      (∫ r in (0 : ℝ)..u, mathcalTsGen α T N s r Z g) - g s 0 Z := by
  rw [idnb_tsGen_eq hs (idnb_primitive_contDiff hg)]
  rw [idnb_primitive_fderiv hg s u Z 1 (-1) (idnb_dir α N Z)]
  simp only [idnb_tsGen_eq hs hg]
  have hsplit : ∀ q : ℝ,
      fderiv ℝ (fun p : ℝ × ℝ × Config N => g p.1 p.2.1 p.2.2) (s, q, Z)
          ((1 : ℝ), (0 : ℝ), idnb_dir α N Z) =
        fderiv ℝ (fun p : ℝ × ℝ × Config N => g p.1 p.2.1 p.2.2) (s, q, Z)
          ((1 : ℝ), (-1 : ℝ), idnb_dir α N Z) +
        fderiv ℝ (fun p : ℝ × ℝ × Config N => g p.1 p.2.1 p.2.2) (s, q, Z)
          ((0 : ℝ), (1 : ℝ), (0 : Config N)) := by
    intro q
    rw [← map_add]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  have hFTC : (∫ q in (0 : ℝ)..u,
      fderiv ℝ (fun p : ℝ × ℝ × Config N => g p.1 p.2.1 p.2.2) (s, q, Z)
        ((0 : ℝ), (1 : ℝ), (0 : Config N))) = g s u Z - g s 0 Z := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro q _
      have hl : HasDerivAt (fun q' : ℝ => ((s, q', Z) : ℝ × ℝ × Config N))
          ((0 : ℝ), (1 : ℝ), (0 : Config N)) q :=
        (hasDerivAt_const q s).prodMk ((hasDerivAt_id q).prodMk (hasDerivAt_const q Z))
      have hgd : HasFDerivAt (fun p : ℝ × ℝ × Config N => g p.1 p.2.1 p.2.2)
          (fderiv ℝ (fun p : ℝ × ℝ × Config N => g p.1 p.2.1 p.2.2) (s, q, Z)) (s, q, Z) :=
        ((hg.differentiable (by norm_num)) _).hasFDerivAt
      exact hgd.comp_hasDerivAt q hl
    · exact Continuous.intervalIntegrable (idnb_cont_fderiv_line hg s Z _) 0 u
  simp only [hsplit]
  rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (idnb_cont_fderiv_line hg s Z
      ((1 : ℝ), (-1 : ℝ), idnb_dir α N Z)) 0 u)
    (Continuous.intervalIntegrable (idnb_cont_fderiv_line hg s Z
      ((0 : ℝ), (1 : ℝ), (0 : Config N))) 0 u), hFTC]
  simp only [neg_smul, one_smul]
  abel

end RieszChaos.ProofsB.S11Migrate.M7
