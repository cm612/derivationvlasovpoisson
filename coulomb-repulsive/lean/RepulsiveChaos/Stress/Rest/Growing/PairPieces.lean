module
public import RepulsiveChaos.Stress.Rest.Growing.Chord
public import RepulsiveChaos.Stress.Rest.Growing.Bounds
public import RepulsiveChaos.Stress.Rest.Growing.RadialAC
public import RepulsiveChaos.Stress.Rest.Growing.Remainder

/-! # Growing work: continuity and pointwise splitting of the pair integrands (helpers of `G11`).

For one pair and one time, with `n = relN`, `r' = ⟨n, relV⟩`, `H = ∫_u ⟨n, D²g(z_u) n⟩`, `P = ∫_u ⟨n, D²g(z_u) perpV⟩`
and `Y = ⟨n, ∫_u D²g(z_u) relV⟩ = r' H + P`, the pointwise identity is
`F ⟨n, Δ velGrad⟩ = F ⟨n, ∫ D_x D_vg[relX]⟩ + F r' K + F ψ P + F (1-ψ) Y`, with `K = scalarK = ψ H`. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

/-- The first projection maps `[0,T] × [0,1]` into `[0,T]`. -/
theorem mapsTo_fst_Icc {T : ℝ} : MapsTo (fun q : ℝ × ℝ => q.1) (Icc 0 T ×ˢ Icc (0:ℝ) 1) (Icc 0 T) :=
  fun _ hq => hq.1

/-- A parametric integral over `u ∈ [0,1]` of a jointly continuous family is continuous in `t ∈ [0,T]`. -/
theorem paramInt_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : ℝ → ℝ → E} {T : ℝ}
    (hh : ContinuousOn (fun q : ℝ × ℝ => h q.1 q.2) (Icc 0 T ×ˢ Icc (0:ℝ) 1)) :
    ContinuousOn (fun t => ∫ u in Icc (0:ℝ) 1, h t u) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hh
  have hslice : ∀ t ∈ Icc 0 T, ContinuousOn (fun u => h t u) (Icc (0:ℝ) 1) := fun t ht =>
    hh.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨ht, hu⟩)
  refine continuousOn_of_dominated (bound := fun _ => M)
    (fun t ht => (hslice t ht).aestronglyMeasurable measurableSet_Icc) ?_ (integrable_const M) ?_
  · intro t ht
    refine ae_restrict_of_forall_mem measurableSet_Icc (fun u hu => ?_)
    exact hM (t, u) ⟨ht, hu⟩
  · refine ae_restrict_of_forall_mem measurableSet_Icc (fun u hu => ?_)
    exact hh.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, hu⟩)

/-- The slice map `(τ, z) ↦ D_z[velGrad g τ](z)` is continuous when `velGrad` is `C¹`. -/
theorem velGrad_slice_fderiv_continuous {g : ℝ × Phase → ℝ}
    (hg : ContDiff ℝ 1 (fun z : ℝ × Phase => velGrad g z.1 z.2)) :
    Continuous (fun q : ℝ × Phase => fderiv ℝ (fun w : Phase => velGrad g q.1 w) q.2) := by
  have hfd : Continuous (fderiv ℝ (fun z : ℝ × Phase => velGrad g z.1 z.2)) :=
    hg.continuous_fderiv (by norm_num)
  have heq : (fun q : ℝ × Phase => fderiv ℝ (fun w : Phase => velGrad g q.1 w) q.2) =
      fun q => (fderiv ℝ (fun z : ℝ × Phase => velGrad g z.1 z.2) q).comp
        (ContinuousLinearMap.inr ℝ ℝ Phase) := by
    funext q
    have hD : DifferentiableAt ℝ (fun z : ℝ × Phase => velGrad g z.1 z.2) q :=
      (hg.differentiable (by norm_num)) q
    have hφ : HasFDerivAt (fun w : Phase => (q.1, w)) (ContinuousLinearMap.inr ℝ ℝ Phase) q.2 :=
      hasFDerivAt_prodMk_right q.1 q.2
    have hc := hD.hasFDerivAt.comp q.2 hφ
    have hcomp : (fun w : Phase => velGrad g q.1 w) =
        (fun z : ℝ × Phase => velGrad g z.1 z.2) ∘ (fun w : Phase => (q.1, w)) := rfl
    rw [hcomp, hc.fderiv]
  rw [heq]
  exact hfd.clm_comp continuous_const

/-- The `x`-derivative of `x ↦ velGrad g t (x, v_u)` is the slice derivative in direction `(dx, 0)`. -/
theorem fderiv_x_eq_slice {g : ℝ × Phase → ℝ}
    (hg : ContDiff ℝ 1 (fun z : ℝ × Phase => velGrad g z.1 z.2)) (t : ℝ) (zi zj : Phase) (u : ℝ) :
    fderiv ℝ (fun x : Pos => velGrad g t (x, chord u zi.2 zj.2)) (chord u zi.1 zj.1) (zi.1 - zj.1) =
      fderiv ℝ (fun w : Phase => velGrad g t w) (chord u zi.1 zj.1, chord u zi.2 zj.2) (zi.1 - zj.1, 0) := by
  have hGc := velGrad_contDiff_slice hg t
  rw [fderiv_prod_split hGc (chord u zi.1 zj.1, chord u zi.2 zj.2) (zi.1 - zj.1) 0, map_zero, add_zero]

/-- The chord point `(x_u, v_u)` is jointly continuous in `(t,u)` on `[0,T] × [0,1]`. -/
theorem chordPt_joint_continuousOn {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    (i j : Fin n) :
    ContinuousOn (fun q : ℝ × ℝ => chordPt a q.1 i j q.2) (Icc 0 p.T ×ˢ Icc (0:ℝ) 1) := by
  have hch : Continuous (fun w : ℝ × Pos × Pos => chord w.1 w.2.1 w.2.2) := by
    unfold chord; fun_prop
  have hX : ContinuousOn (fun q : ℝ × ℝ => (q.2, a.x q.1 i, a.x q.1 j)) (Icc 0 p.T ×ˢ Icc (0:ℝ) 1) :=
    continuousOn_snd.prodMk (((ha.continuous_x i).comp continuousOn_fst mapsTo_fst_Icc).prodMk
      ((ha.continuous_x j).comp continuousOn_fst mapsTo_fst_Icc))
  have hV : ContinuousOn (fun q : ℝ × ℝ => (q.2, a.v q.1 i, a.v q.1 j)) (Icc 0 p.T ×ˢ Icc (0:ℝ) 1) :=
    continuousOn_snd.prodMk (((ha.continuous_v i).comp continuousOn_fst mapsTo_fst_Icc).prodMk
      ((ha.continuous_v j).comp continuousOn_fst mapsTo_fst_Icc))
  exact (hch.comp_continuousOn hX).prodMk (hch.comp_continuousOn hV)

/-- For fixed `t`, `u ↦ chordPt a t i j u` is continuous. -/
theorem chordPt_continuous_u {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n) :
    Continuous (fun u : ℝ => chordPt a t i j u) := by
  unfold chordPt chord; fun_prop

/-- The pair spatial integrand `u ↦ D_x D_vg(chordPt)[relX]` is continuous. -/
theorem spatial_u_continuous {n : ℕ} (a : StressPaths n) {g : ℝ × Phase → ℝ}
    (hg : ContDiff ℝ 1 (fun z : ℝ × Phase => velGrad g z.1 z.2)) (t : ℝ) (i j : Fin n) :
    Continuous (fun u : ℝ => fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j)))
      (chord u (a.x t i) (a.x t j)) (relX a t i j)) := by
  have e : (fun u : ℝ => fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j)))
      (chord u (a.x t i) (a.x t j)) (relX a t i j)) =
      fun u => fderiv ℝ (fun w : Phase => velGrad g t w) (chordPt a t i j u) (relX a t i j, 0) := by
    funext u
    exact fderiv_x_eq_slice hg t (a.x t i, a.v t i) (a.x t j, a.v t j) u
  rw [e]
  exact ((velGrad_slice_fderiv_continuous hg).comp (continuous_const.prodMk
    (chordPt_continuous_u a t i j))).clm_apply continuous_const

/-- The velocity Hessian integrand `u ↦ D²g(chordPt)[v]` is continuous, for a fixed vector `v`. -/
theorem velHess_chordPt_continuous {n : ℕ} (a : StressPaths n) {g : ℝ × Phase → ℝ}
    (hH : ContDiff ℝ 1 (fun z : ℝ × Phase => velHess g z.1 z.2)) (t : ℝ) (i j : Fin n) (v : Pos) :
    Continuous (fun u : ℝ => velHess g t (chordPt a t i j u) v) :=
  ((hH.continuous.comp (continuous_const.prodMk (chordPt_continuous_u a t i j))).clm_apply
    continuous_const)

/-- The spatial integrand, jointly in `(t,u)`, is continuous on `[0,T] × [0,1]`. -/
theorem spatial_joint_continuousOn {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    {g : ℝ × Phase → ℝ} (hg : ContDiff ℝ 1 (fun z : ℝ × Phase => velGrad g z.1 z.2)) (i j : Fin n) :
    ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ (fun w : Phase => velGrad g q.1 w)
      (chordPt a q.1 i j q.2) (relX a q.1 i j, 0)) (Icc 0 p.T ×ˢ Icc (0:ℝ) 1) := by
  have hΦ : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ (fun w : Phase => velGrad g q.1 w)
      (chordPt a q.1 i j q.2)) (Icc 0 p.T ×ˢ Icc (0:ℝ) 1) :=
    (velGrad_slice_fderiv_continuous hg).comp_continuousOn
      (continuousOn_fst.prodMk (chordPt_joint_continuousOn a ha i j))
  have hX : ContinuousOn (fun q : ℝ × ℝ => (relX a q.1 i j, (0 : Pos))) (Icc 0 p.T ×ˢ Icc (0:ℝ) 1) :=
    ((((ha.continuous_x i).sub (ha.continuous_x j)).comp continuousOn_fst mapsTo_fst_Icc).prodMk
      continuousOn_const)
  exact hΦ.clm_apply hX

/-- `t ↦ F ⟨n, ∫_u D_x D_vg[relX]⟩` is continuous on `[0,T]` for a pair `i ≠ j`. -/
theorem pair_spatial_continuousOn {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    {g : ℝ × Phase → ℝ} (hg : ContDiff ℝ 1 (fun z : ℝ × Phase => velGrad g z.1 z.2)) {i j : Fin n} (hij : i ≠ j) :
    ContinuousOn (fun t => dimForce p (relR a t i j) * inner ℝ (relN a t i j) (∫ u in Icc (0 : ℝ) 1,
      fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j))) (chord u (a.x t i) (a.x t j))
        (relX a t i j))) (Icc 0 p.T) := by
  have hint : ContinuousOn (fun t => ∫ u in Icc (0 : ℝ) 1, fderiv ℝ (fun w : Phase => velGrad g t w)
      (chordPt a t i j u) (relX a t i j, 0)) (Icc 0 p.T) :=
    paramInt_continuousOn (h := fun t u => fderiv ℝ (fun w : Phase => velGrad g t w)
      (chordPt a t i j u) (relX a t i j, 0)) (spatial_joint_continuousOn a ha hg i j)
  have hF := (StressRest.budget_pair_cont p a ha i j hij).1
  have hN : ContinuousOn (fun t => relN a t i j) (Icc 0 p.T) := by
    have hX : ContinuousOn (fun t => relX a t i j) (Icc 0 p.T) := (ha.continuous_x i).sub (ha.continuous_x j)
    have hR : ContinuousOn (fun t => relR a t i j) (Icc 0 p.T) := hX.norm
    exact (hR.inv₀ (fun t ht => (ha.distinct t ht i j hij).ne')).smul hX
  have hsp : ContinuousOn (fun t => ∫ u in Icc (0 : ℝ) 1, fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j)))
      (chord u (a.x t i) (a.x t j)) (relX a t i j)) (Icc 0 p.T) := by
    refine hint.congr (fun t _ => ?_)
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    exact fderiv_x_eq_slice hg t (a.x t i, a.v t i) (a.x t j, a.v t j) u
  exact hF.mul (hN.inner hsp)

/-- `t ↦ ∫_u D²g(chordPt)[relV]` is continuous on `[0,T]` (vector valued). -/
theorem pair_vel_continuousOn {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    {g : ℝ × Phase → ℝ} (hH : ContDiff ℝ 1 (fun z : ℝ × Phase => velHess g z.1 z.2)) (i j : Fin n) :
    ContinuousOn (fun t => ∫ u in Icc (0 : ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)) (Icc 0 p.T) := by
  have hVH : ContinuousOn (fun q : ℝ × ℝ => velHess g q.1 (chordPt a q.1 i j q.2)) (Icc 0 p.T ×ˢ Icc (0:ℝ) 1) :=
    hH.continuous.comp_continuousOn (continuousOn_fst.prodMk (chordPt_joint_continuousOn a ha i j))
      |>.congr (fun q _ => rfl)
  have hV : ContinuousOn (fun q : ℝ × ℝ => velHess g q.1 (chordPt a q.1 i j q.2) (relV a q.1 i j))
      (Icc 0 p.T ×ˢ Icc (0:ℝ) 1) := by
    have hRV : ContinuousOn (fun q : ℝ × ℝ => relV a q.1 i j) (Icc 0 p.T ×ˢ Icc (0:ℝ) 1) :=
      (((ha.continuous_v i).sub (ha.continuous_v j)).comp continuousOn_fst mapsTo_fst_Icc)
    exact hVH.clm_apply hRV
  exact paramInt_continuousOn (h := fun t u => velHess g t (chordPt a t i j u) (relV a t i j)) hV

/-- `t ↦ ∫_u ⟨n, D²g(chordPt) perpV⟩` is continuous on `[0,T]` for a pair `i ≠ j`. -/
theorem pair_perp_continuousOn {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    {g : ℝ × Phase → ℝ} (hH : ContDiff ℝ 1 (fun z : ℝ × Phase => velHess g z.1 z.2)) {i j : Fin n} (hij : i ≠ j) :
    ContinuousOn (fun t => ∫ u in Icc (0 : ℝ) 1,
      inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (perpV a t i j))) (Icc 0 p.T) := by
  have hP := (StressRest.budget_pair_cont p a ha i j hij).2.2.2
  have hN : ContinuousOn (fun t => relN a t i j) (Icc 0 p.T) := by
    have hX : ContinuousOn (fun t => relX a t i j) (Icc 0 p.T) := (ha.continuous_x i).sub (ha.continuous_x j)
    have hR : ContinuousOn (fun t => relR a t i j) (Icc 0 p.T) := hX.norm
    exact (hR.inv₀ (fun t ht => (ha.distinct t ht i j hij).ne')).smul hX
  have hVH : ContinuousOn (fun q : ℝ × ℝ => velHess g q.1 (chordPt a q.1 i j q.2)) (Icc 0 p.T ×ˢ Icc (0:ℝ) 1) :=
    hH.continuous.comp_continuousOn (continuousOn_fst.prodMk (chordPt_joint_continuousOn a ha i j))
      |>.congr (fun q _ => rfl)
  have hPj : ContinuousOn (fun q : ℝ × ℝ => velHess g q.1 (chordPt a q.1 i j q.2) (perpV a q.1 i j))
      (Icc 0 p.T ×ˢ Icc (0:ℝ) 1) := hVH.clm_apply (((hP.comp continuousOn_fst mapsTo_fst_Icc)))
  have hjoint : ContinuousOn (fun q : ℝ × ℝ => inner ℝ (relN a q.1 i j)
      (velHess g q.1 (chordPt a q.1 i j q.2) (perpV a q.1 i j))) (Icc 0 p.T ×ˢ Icc (0:ℝ) 1) :=
    ((hN.comp continuousOn_fst mapsTo_fst_Icc).inner hPj)
  exact paramInt_continuousOn (h := fun t u => inner ℝ (relN a t i j)
    (velHess g t (chordPt a t i j u) (perpV a t i j))) hjoint

/-- Decomposition `relV = ⟨n, relV⟩ n + perpV` (definition of `perpV`, `real_inner_comm`). -/
theorem relV_decomp {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n) :
    relV a t i j = inner ℝ (relN a t i j) (relV a t i j) • relN a t i j + perpV a t i j := by
  unfold perpV
  rw [real_inner_comm (relN a t i j) (relV a t i j)]
  abel

/-- Pointwise splitting of one pair at one time (identities (I1), (I2) of the notes, valid for all `t`). -/
theorem pair_split_pointwise {n : ℕ} (p : StressParams) (a : StressPaths n) {g : ℝ × Phase → ℝ}
    (hg : ContDiff ℝ 1 (fun z : ℝ × Phase => velGrad g z.1 z.2))
    (hH : ContDiff ℝ 1 (fun z : ℝ × Phase => velHess g z.1 z.2)) (t : ℝ) (i j : Fin n) :
    dimForce p (relR a t i j) * inner ℝ (relN a t i j)
        (velGrad g t (a.x t i, a.v t i) - velGrad g t (a.x t j, a.v t j)) =
      dimForce p (relR a t i j) * inner ℝ (relN a t i j) (∫ u in Icc (0:ℝ) 1,
        fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j))) (chord u (a.x t i) (a.x t j))
          (relX a t i j)) +
      dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j +
      dimForce p (relR a t i j) * stressPsi (relV a t i j) *
        (∫ u in Icc (0:ℝ) 1, inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (perpV a t i j))) +
      dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
        inner ℝ (relN a t i j) (∫ u in Icc (0:ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)) := by
  -- (I1) chord interpolation along `u`
  have hc := chord_interpolation g hg t (a.x t i, a.v t i) (a.x t j, a.v t j)
  dsimp only at hc
  have hA := (spatial_u_continuous a hg t i j).continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := (0:ℝ)) (b := 1))
  have hB := (velHess_chordPt_continuous a hH t i j (relV a t i j)).continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := (0:ℝ)) (b := 1))
  have hI1 : inner ℝ (relN a t i j) (velGrad g t (a.x t i, a.v t i) - velGrad g t (a.x t j, a.v t j)) =
      inner ℝ (relN a t i j) (∫ u in Icc (0:ℝ) 1,
        fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j))) (chord u (a.x t i) (a.x t j))
          (relX a t i j)) +
      inner ℝ (relN a t i j) (∫ u in Icc (0:ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)) := by
    rw [← inner_add_right]
    congr 1
    rw [hc, ← integral_add hA hB]
    rfl
  -- (I2) `⟨n, ∫ D²g relV⟩ = r' H + P`
  have hI2 : inner ℝ (relN a t i j) (∫ u in Icc (0:ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)) =
      inner ℝ (relN a t i j) (relV a t i j) * (∫ u in Icc (0:ℝ) 1,
        inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (relN a t i j))) +
      ∫ u in Icc (0:ℝ) 1, inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (perpV a t i j)) := by
    have hBi := (velHess_chordPt_continuous a hH t i j (relV a t i j)).continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := (0:ℝ)) (b := 1))
    have hNi := (velHess_chordPt_continuous a hH t i j (relN a t i j)).continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := (0:ℝ)) (b := 1))
    have hPi : IntegrableOn (fun u => inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (perpV a t i j)))
        (Icc 0 1) :=
      (continuous_const.inner (velHess_chordPt_continuous a hH t i j (perpV a t i j))).continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := (0:ℝ)) (b := 1))
    have hNi' : IntegrableOn (fun u => inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (relN a t i j)))
        (Icc 0 1) :=
      (continuous_const.inner (velHess_chordPt_continuous a hH t i j (relN a t i j))).continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := (0:ℝ)) (b := 1))
    have hL := (innerSL ℝ (relN a t i j)).integral_comp_comm hBi
    simp only [coe_innerSL_apply] at hL
    rw [← hL, ← integral_const_mul, ← integral_add (hNi'.const_mul _) hPi]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    dsimp only
    conv_lhs => rw [relV_decomp a t i j]
    rw [map_add, map_smul,
      inner_add_right, real_inner_smul_right]
  rw [hI1, hI2]
  simp only [scalarK, hessNN]
  ring

end RepulsiveChaos
