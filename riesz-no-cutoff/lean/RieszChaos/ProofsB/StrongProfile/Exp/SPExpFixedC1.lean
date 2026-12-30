module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpConvLimit
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpFieldMap
public import RieszChaos.ProofsB.StrongProfile.Jet.FlowJet

/-!
# `JetH` from uniform derivative bounds, and the `C¹` fixed field

We prove the general lemma `jetH_of_uniform`: uniform bounds and joint
continuity of all iterated derivatives of a family `g : ι → V → W` imply the
jet regularity `JetH unitW 0 m`.  We then combine the fixed point of
`spExpFieldMap` with the exponential-weight `C¹` theory of `SPExpConvLimit`
to obtain a self-consistent bounded Lipschitz `C¹` field for `spExpTransDens`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace
open RepulsiveChaos.ExampleSplit

namespace RieszChaos.I1

open RieszChaos

/-! ## `JetH` from uniform bounds -/

set_option maxHeartbeats 600000 in
lemma jetH_of_uniform {ι V W : Type} [TopologicalSpace ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {m : ℕ} {g : ι → V → W}
    (hcd : ∀ i, ContDiff ℝ m (g i))
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ j ≤ m, ∀ i x, ‖iteratedFDeriv ℝ j (g i) x‖ ≤ K)
    (hcont : ∀ j ≤ m, Continuous (fun p : ι × V => iteratedFDeriv ℝ j (g p.1) p.2)) :
    JetH unitW 0 m W g := by
  induction m generalizing W with
  | zero =>
    obtain ⟨K, hK0, hK⟩ := hbound
    rw [JetH]
    refine ⟨?_, ⟨K, fun i x => ?_⟩, 2 * K, fun i x x' _ => ?_⟩
    · have h := hcont 0 le_rfl
      let e0 := continuousMultilinearCurryFin0 ℝ V W
      have hcomp : Continuous (fun p : ι × V => e0 (iteratedFDeriv ℝ 0 (g p.1) p.2)) :=
        e0.continuous.comp h
      refine hcomp.congr fun p => ?_
      show e0 (iteratedFDeriv ℝ 0 (g p.1) p.2) = g p.1 p.2
      simp only [e0, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply]
    · have h1 := hK 0 le_rfl i x
      simpa [unitW, norm_iteratedFDeriv_zero] using h1
    · simp only [unitW, Real.rpow_zero, one_mul]
      have hx1 : ‖g i x‖ ≤ K := by simpa [norm_iteratedFDeriv_zero] using hK 0 le_rfl i x
      have hx2 : ‖g i x'‖ ≤ K := by simpa [norm_iteratedFDeriv_zero] using hK 0 le_rfl i x'
      exact (norm_sub_le _ _).trans (by linarith)
  | succ m ih =>
    obtain ⟨K, hK0, hK⟩ := hbound
    have hcont0 : Continuous (fun p : ι × V => g p.1 p.2) := by
      have h := hcont 0 (Nat.zero_le (m + 1))
      let e0 := continuousMultilinearCurryFin0 ℝ V W
      have hcomp : Continuous (fun p : ι × V => e0 (iteratedFDeriv ℝ 0 (g p.1) p.2)) :=
        e0.continuous.comp h
      refine hcomp.congr fun p => ?_
      show e0 (iteratedFDeriv ℝ 0 (g p.1) p.2) = g p.1 p.2
      simp only [e0, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply]
    have hd : ∀ i, Differentiable ℝ (g i) :=
      fun i => (hcd i).differentiable (by norm_num)
    have hfd : ∀ i x, ‖fderiv ℝ (g i) x‖ ≤ K := by
      intro i x
      have h1 := hK 1 (Nat.succ_le_succ (Nat.zero_le m)) i x
      simpa [norm_iteratedFDeriv_one] using h1
    rw [JetH]
    refine ⟨hcont0, hd, ⟨K, fun i x => by simpa [unitW] using hfd i x⟩, ?_⟩
    refine ih (g := fun i => fderiv ℝ (g i)) ?_ ?_ ?_
    · exact fun i => (contDiff_succ_iff_fderiv.mp (hcd i)).2.2
    · refine ⟨K, hK0, fun j hj i x => ?_⟩
      rw [norm_iteratedFDeriv_fderiv]
      exact hK (j + 1) (Nat.succ_le_succ hj) i x
    · intro j hj
      let e := continuousMultilinearCurryRightEquiv' ℝ j V W
      have h := e.continuous.comp (hcont (j + 1) (Nat.succ_le_succ hj))
      refine h.congr fun p => ?_
      show e (iteratedFDeriv ℝ (j + 1) (g p.1) p.2) =
        iteratedFDeriv ℝ j (fun y => fderiv ℝ (g p.1) y) p.2
      have hstep := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := g p.1) (x := p.2) (n := j)
      have h2 := congrArg (fun z => e z) hstep
      simpa [e, Function.comp_apply] using h2

/-! ## The fixed field is a bounded Lipschitz `C¹` field -/

/-- The fixed field of `spExpFieldMap` produced by `spExp_exists_fixedField`,
with its fixed-point identities. -/
theorem spExp_fixedField_spec (α : ℝ) (hα : 1 < α) (hα2 : α < 2) :
    ∃ E : ℝ → Pos → Pos,
      (∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ spExpM α hα hα2) ∧
      (∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ spExpL α hα hα2 * ‖x - y‖) ∧
      Continuous (fun p : ℝ × Pos => E p.1 p.2) ∧
      (∀ (t : ℝ) (x : Pos), E t x = spExpFieldMap α (spExpTau α hα hα2) E t x) ∧
      (∀ (t : ℝ), t ∈ Set.Icc 0 (spExpTau α hα hα2) → ∀ x : Pos,
        E t x = rieszField α (spExpTransDens E) t x) :=
  spExp_exists_fixedField α hα hα2

/-- The exponential-decay bound for the marginal of the fixed field,
uniform in the clamped time. -/
lemma spExp_fixedField_marginal_bound {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {E : ℝ → Pos → Pos}
    (hbound : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ spExpM α hα hα2)
    (hlip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ spExpL α hα hα2 * ‖x - y‖)
    (hcont : Continuous (fun p : ℝ × Pos => E p.1 p.2)) :
    ∀ (t : ℝ) (y : Pos),
      ‖spatialDensity (spExpTransDens E) (spClamp (spExpTau α hα hα2) t) y‖ ≤
        spExpDensC * Real.exp (-(spExpDensA * ‖y‖)) := by
  obtain ⟨hM0, hL0, hτpos, hτ1, hMτ, -⟩ := spExpConsts_spec α hα hα2
  intro t y
  have hm := spClamp_mem hτpos.le t
  exact spExp_density_boundC (E := E) (M := spExpM α hα hα2) (L := spExpL α hα hα2)
    (τ := spExpTau α hα hα2) hL0 hcont hlip hbound hτ1 hMτ (spClamp (spExpTau α hα hα2) t)
    ⟨hm.1, hm.2⟩ y

lemma spExp_fixedField_marginal_joint {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {E : ℝ → Pos → Pos}
    (hbound : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ spExpM α hα hα2)
    (hlip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ spExpL α hα hα2 * ‖x - y‖)
    (hcont : Continuous (fun p : ℝ × Pos => E p.1 p.2)) :
    Continuous (fun p : ℝ × Pos =>
      spatialDensity (spExpTransDens E) (spClamp (spExpTau α hα hα2) p.1) p.2) := by
  obtain ⟨hM0, hL0, hτpos, hτ1, hMτ, -⟩ := spExpConsts_spec α hα hα2
  have hjt := spExp_density_continuous_t (E := E) (M := spExpM α hα hα2)
    (L := spExpL α hα hα2) (τ := spExpTau α hα hα2) hL0 hcont hlip hbound hτ1 hMτ
  -- joint continuity on `Icc 0 τ × univ` from the parametric-density result
  have hjoint : ContinuousOn (fun p : ℝ × Pos =>
      spatialDensity (spExpTransDens E) p.1 p.2)
      (Set.Icc 0 (spExpTau α hα hα2) ×ˢ (Set.univ : Set Pos)) := by
    -- dominated convergence with the uniform exponential bound
    let F : (ℝ × Pos) → Pos → ℝ := fun p v => spExpTransDens E p.1 (p.2, v)
    let bound : Pos → ℝ := fun v =>
      (∫ w : Phase, spExpRaw w)⁻¹ * Real.exp (-(1 / 3 : ℝ) * ‖v‖)
    have hbound_int : Integrable bound volume := by
      have h := (spExp_integrable_exp_neg_norm (a := 1 / 3) (by norm_num)).const_mul
        (∫ w : Phase, spExpRaw w)⁻¹
      simpa [bound] using h
    have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
      spFlow_isFlow (spFlow_exists hL0 hcont hlip)
    have hF_lip : ∀ r : ℝ, LipschitzWith (Real.toNNReal (max 1 (spExpL α hα hα2))) (spVF E r) :=
      fun r => spVF_lipschitzWith hL0 hlip r
    have hjoint_flow : Continuous (fun p : (ℝ × ℝ) × Phase => spFlow E p.1.1 p.1.2 p.2) := by
      have h := hφ.continuous_joint hF_lip
      exact h.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × Phase =>
        (p.1.1, (p.1.2, p.2)))
    have htrans_joint : Continuous (fun p : ℝ × Phase => spExpTransDens E p.1 p.2) := by
      have h1 : Continuous (fun p : ℝ × Phase => spFlow E 0 p.1 p.2) := by
        have hpath : Continuous (fun p : ℝ × Phase => (((0 : ℝ), p.1), p.2)) := by fun_prop
        exact hjoint_flow.comp hpath
      exact spExpDatum_contDiff.continuous.comp h1
    have hcc := continuousOn_of_dominated (μ := (volume : Measure Pos))
      (X := ℝ × Pos) (α := Pos) (G := ℝ)
      (s := Set.Icc 0 (spExpTau α hα hα2) ×ˢ (Set.univ : Set Pos))
      (F := F) (bound := bound) ?_ ?_ hbound_int ?_
    · simpa [F, spatialDensity] using hcc
    · intro p hp
      have hvc : Continuous (fun v : Pos => F p v) := by
        have hmap : Continuous (fun v : Pos => ((p.1, (p.2, v)) : ℝ × Phase)) :=
          continuous_const.prodMk (continuous_const.prodMk continuous_id)
        have := htrans_joint.comp hmap
        simpa [F, Function.comp_def] using this
      exact hvc.aestronglyMeasurable
    · intro p hp
      filter_upwards with v
      have h := spExp_transDens_point_bound (E := E) (M := spExpM α hα hα2)
        (L := spExpL α hα hα2) (τ := spExpTau α hα hα2)
        hL0 hcont hlip hbound hτ1 hMτ hp.1.1 hp.1.2 (p.2, v)
      have hnn : 0 ≤ spExpTransDens E p.1 (p.2, v) := by
        unfold spExpTransDens spExpDatum
        exact mul_nonneg (inv_pos.mpr spExpRaw_integral_pos).le (spExpRaw_pos _).le
      rw [Real.norm_of_nonneg hnn]
      refine h.trans ?_
      apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr spExpRaw_integral_pos).le
      apply Real.exp_le_exp.mpr
      have hjbs : ‖v‖ ≤ japaneseBracket (p.2, v) := le_japaneseBracket_snd (p.2, v)
      nlinarith
    · apply Filter.Eventually.of_forall
      intro v
      have hpath : ContinuousOn (fun p : ℝ × Pos => (((p.1, (p.2, v)) : ℝ × Phase)))
          (Set.Icc 0 (spExpTau α hα hα2) ×ˢ (Set.univ : Set Pos)) := by fun_prop
      simpa [F, Function.comp_def] using htrans_joint.comp_continuousOn hpath
  have hmap : Continuous (fun p : ℝ × Pos => ((spClamp (spExpTau α hα hα2) p.1, p.2) : ℝ × Pos)) :=
    ((continuous_spClamp (spExpTau α hα hα2)).comp continuous_fst).prodMk continuous_snd
  have hmaps : Set.MapsTo (fun p : ℝ × Pos => ((spClamp (spExpTau α hα hα2) p.1, p.2) : ℝ × Pos))
      (Set.univ : Set (ℝ × Pos))
      (Set.Icc 0 (spExpTau α hα hα2) ×ˢ (Set.univ : Set Pos)) :=
    fun p _ => ⟨spClamp_mem hτpos.le p.1, Set.mem_univ p.2⟩
  have hcomp := hjoint.comp hmap.continuousOn hmaps
  simpa [Function.comp_def] using hcomp

set_option maxHeartbeats 600000 in
/-- **The fixed field of `spExpFieldMap` is `C¹`** with jointly continuous and
uniformly bounded spatial derivative: `JetH unitW 0 1`. -/
theorem spExp_exists_fixedField_C1 (α : ℝ) (hα : 1 < α) (hα2 : α < 2) :
    ∃ E : ℝ → Pos → Pos,
      (∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ spExpM α hα hα2) ∧
      (∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ spExpL α hα hα2 * ‖x - y‖) ∧
      Continuous (fun p : ℝ × Pos => E p.1 p.2) ∧
      (∀ (t : ℝ) (x : Pos), E t x = spExpFieldMap α (spExpTau α hα hα2) E t x) ∧
      (∀ (t : ℝ), t ∈ Set.Icc 0 (spExpTau α hα hα2) → ∀ x : Pos,
        E t x = rieszField α (spExpTransDens E) t x) ∧
      JetH unitW 0 1 Pos (fun t : ℝ => fun x : Pos => E t x) := by
  obtain ⟨hM0, hL0, hτpos, hτ1, hMτ, -⟩ := spExpConsts_spec α hα hα2
  obtain ⟨E, hbound, hlip, hcont, hfixed, hself⟩ := spExp_exists_fixedField α hα hα2
  set τ := spExpTau α hα hα2 with hτ_def
  let ρ : ℝ → Pos → ℝ := fun t y =>
    spatialDensity (spExpTransDens E) (spClamp τ t) y
  have hρb : ∀ (t : ℝ) (y : Pos), ‖ρ t y‖ ≤ spExpDensC * Real.exp (-(spExpDensA * ‖y‖)) :=
    fun t y => spExp_fixedField_marginal_bound hα hα2 hbound hlip hcont t y
  have hρj : Continuous (fun p : ℝ × Pos => ρ p.1 p.2) :=
    spExp_fixedField_marginal_joint hα hα2 hbound hlip hcont
  have hEeq : ∀ (t : ℝ) (x : Pos), E t x = spConv α (ρ t) x := by
    intro t x
    change E t x = ∫ y : Pos, spatialDensity (spExpTransDens E) (spClamp τ t) y •
      rieszKernel α (x - y)
    rw [hfixed t x]
    rfl
  have hC1 : ∀ t : ℝ,
      ContDiff ℝ 1 (E t) ∧
        (∀ x : Pos, fderiv ℝ (E t) x = spConvDeriv α (ρ t) x) ∧
        (∀ x : Pos, ‖fderiv ℝ (E t) x‖ ≤
          spExpDensC * spExpKernelDerivC α spExpDensA hα hα2 spExpDensA_pos) := by
    intro t
    have hfun : E t = spConv α (ρ t) := funext (hEeq t)
    rw [hfun]
    have hρcont : Continuous (ρ t) := by
      have h := hρj.comp (f := fun y : Pos => ((t, y) : ℝ × Pos))
        (continuous_const.prodMk continuous_id)
      simpa [Function.comp_def] using h
    exact spExpConv_contDiff hα hα2 spExpDensC_nonneg spExpDensA_pos hρcont (hρb t)
  -- joint continuity of `fderiv (E t) x`
  have hDcont : Continuous (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2) := by
    have hj : Continuous (fun p : ℝ × Pos => spConvDeriv α (ρ p.1) p.2) := by
      have hc := spExpConvDeriv_continuousOn_joint (α := α) (C := spExpDensC)
        (a := spExpDensA) hα hα2 spExpDensC_nonneg spExpDensA_pos
        (S := Set.univ) (ρ := ρ) hρj.continuousOn (fun s _ y => hρb s y)
      have hc2 : ContinuousOn (fun p : ℝ × Pos => spConvDeriv α (ρ p.1) p.2)
          (Set.univ : Set (ℝ × Pos)) := by simpa using hc
      rwa [continuousOn_univ] at hc2
    refine hj.congr fun p => ?_
    exact ((hC1 p.1).2.1 p.2).symm
  have hderiv_bound : ∀ (t : ℝ) (x : Pos),
      ‖fderiv ℝ (E t) x‖ ≤ spExpDensC * spExpKernelDerivC α spExpDensA hα hα2 spExpDensA_pos :=
    fun t x => (hC1 t).2.2 x
  refine ⟨E, hbound, hlip, hcont, hfixed, hself, ?_⟩
  -- assemble `JetH unitW 0 1`
  have hcd : ∀ t : ℝ, ContDiff ℝ 1 (E t) := fun t => (hC1 t).1
  have hK0 : 0 ≤ spExpDensC * spExpKernelDerivC α spExpDensA hα hα2 spExpDensA_pos :=
    mul_nonneg spExpDensC_nonneg (spExpKernelDerivC_spec α spExpDensA hα hα2 spExpDensA_pos).1
  let Kmax : ℝ := max (spExpM α hα hα2)
    (spExpDensC * spExpKernelDerivC α spExpDensA hα hα2 spExpDensA_pos)
  have hbound_it : ∃ K : ℝ, 0 ≤ K ∧ ∀ j ≤ 1, ∀ (t : ℝ) (x : Pos),
      ‖iteratedFDeriv ℝ j (E t) x‖ ≤ K := by
    refine ⟨Kmax, le_trans hM0 (le_max_left _ _), fun j hj t x => ?_⟩
    interval_cases j
    · rw [norm_iteratedFDeriv_zero]
      exact (hbound t x).trans (le_max_left _ _)
    · rw [norm_iteratedFDeriv_one]
      exact (hderiv_bound t x).trans (le_max_right _ _)
  have hcont_it : ∀ j ≤ 1, Continuous (fun p : ℝ × Pos => iteratedFDeriv ℝ j (E p.1) p.2) := by
    intro j hj
    interval_cases j
    · let e0 := continuousMultilinearCurryFin0 ℝ Pos Pos
      have h := e0.symm.continuous.comp hcont
      exact h.congr (fun p => (by
        show iteratedFDeriv ℝ 0 (E p.1) p.2 = e0.symm (E p.1 p.2)
        rfl))
    · let e1 := continuousMultilinearCurryFin1 ℝ Pos Pos
      have hcomp : Continuous (fun p : ℝ × Pos => e1.symm (fderiv ℝ (E p.1) p.2)) :=
        e1.symm.continuous.comp hDcont
      refine hcomp.congr fun p => ?_
      show e1.symm (fderiv ℝ (E p.1) p.2) = iteratedFDeriv ℝ 1 (E p.1) p.2
      have h1 : e1 (iteratedFDeriv ℝ 1 (E p.1) p.2) = fderiv ℝ (E p.1) p.2 := by
        ext v
        simp [e1, continuousMultilinearCurryFin1, iteratedFDeriv_one_apply]
      rw [← h1, LinearIsometryEquiv.symm_apply_apply]
  exact jetH_of_uniform hcd hbound_it hcont_it

end RieszChaos.I1
