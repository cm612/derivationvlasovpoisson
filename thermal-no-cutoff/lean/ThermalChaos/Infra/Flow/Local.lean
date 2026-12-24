module

public import ThermalChaos.Infra.FlowDefs
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Local autonomous particle flow. The closed-period, compact-domain
Lipschitz and Picard proofs adapt the checked Part C
`VPFPChaos/Infra/ODE/{Field,LocalExistence,Uniqueness,Continuation}.lean`
to the noise-free field, adding the trap force. -/

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal ContDiff

/-- FA1. -/
theorem fa_singular_closed (g : Geometry) : IsClosed (singularSet g) := by
  cases g with
  | trap => exact isClosed_singleton
  | torus =>
    have he : lattice = ⋂ i : Fin 3, (fun x : Pos=>x i) ⁻¹' Set.range (fun n : ℤ=>(n:ℝ)) := by
      ext x
      simp only [lattice,Set.mem_iInter,Set.mem_preimage,Set.mem_range,eq_comm]
      rfl
    change IsClosed lattice
    rw [he]
    exact isClosed_iInter fun i=>Real.isClosed_range_intCast.preimage (by fun_prop)

/-- FA2: the torus convention in the absence of a Green spec is the
constant zero function, so smoothness alone does not need existence. -/
theorem fa_green_smooth (g : Geometry) (hg : ValidGeometry g) :
    ContDiffOn ℝ (⊤ : ℕ∞) (green g) (singularSet g)ᶜ := by
  cases g with
  | torus =>
    change ContDiffOn ℝ (⊤ : ℕ∞) torusGreen latticeᶜ
    unfold torusGreen
    split_ifs with h
    · exact (Classical.choose_spec h).smooth
    · exact contDiff_const.contDiffOn
  | trap w =>
    change ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Pos=>‖x‖⁻¹) ({0} : Set Pos)ᶜ
    apply ContDiffOn.inv
    · intro x hx
      exact (contDiffAt_norm ℝ (show x≠0 from hx)).contDiffWithinAt
    · intro x hx
      exact norm_ne_zero_iff.mpr (show x≠0 from hx)

theorem fa_W_smooth (g : Geometry) : ContDiff ℝ (⊤ : ℕ∞) (W g) := by
  cases g with
  | torus => exact contDiff_const
  | trap w =>
    unfold W
    exact (contDiff_const.mul (contDiff_norm_sq ℝ)).div_const _

theorem fa_gradient_smooth {f : Pos→ℝ} {U : Set Pos} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) : ContDiffOn ℝ (⊤ : ℕ∞) (gradient f) U := by
  have hfd := hf.fderiv_of_isOpen hU (m:=(⊤ : ℕ∞)) (by simp)
  exact ((InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.contDiff).comp_contDiffOn hfd

/-- FA3. -/
theorem fa_open_smooth (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) :
    IsOpen {Z : LiftConfig N | distinct g Z} ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (particleField g s (N := N)) {Z | distinct g Z} := by
  have hO : IsOpen (singularSet g)ᶜ := (fa_singular_closed g).isOpen_compl
  have hset : {Z : LiftConfig N | distinct g Z} = ⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i ≠ j),
      (fun Z : LiftConfig N=>(Z i).1-(Z j).1) ⁻¹' (singularSet g)ᶜ := by
    ext z
    simp [distinct]
  refine ⟨?_,?_⟩
  · rw [hset]
    refine isOpen_iInter_of_finite fun i=>isOpen_iInter_of_finite fun j=>?_
    by_cases hij : i=j
    · simp [hij]
    · simp only [hij,ne_eq,not_false_eq_true,Set.iInter_true]
      exact hO.preimage (by fun_prop)
  · have hgrad := fa_gradient_smooth hO (fa_green_smooth g hg)
    have hW := fa_gradient_smooth (U:=univ) isOpen_univ (fa_W_smooth g).contDiffOn
    apply contDiffOn_pi'
    intro i
    apply ContDiffOn.prodMk
    · exact (contDiff_snd.comp (contDiff_apply ℝ (fun _ : Fin N=>LiftPhase) i)).contDiffOn
    · unfold particleAcceleration
      apply ContDiffOn.add
      · apply ContDiffOn.neg
        exact hW.comp ((contDiff_fst.comp (contDiff_apply ℝ (fun _ : Fin N=>LiftPhase) i)).contDiffOn) (fun _ _=>mem_univ _)
      · apply ContDiffOn.const_smul
        apply ContDiffOn.sum
        intro j hj
        have hij := (Finset.mem_filter.mp hj).2.symm
        have hd : ContDiff ℝ (⊤ : ℕ∞) (fun Z : LiftConfig N=>(Z i).1-(Z j).1) :=
          (contDiff_fst.comp (contDiff_apply ℝ (fun _ : Fin N=>LiftPhase) i)).sub (contDiff_fst.comp (contDiff_apply ℝ (fun _ : Fin N=>LiftPhase) j))
        exact hgrad.comp hd.contDiffOn (fun z hz=>hz i j hij)

/-- Compact-subset Lipschitz bound, as in Part C Field.lean. -/
theorem fa_lipschitz_compact (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ}
    {K : Set (LiftConfig N)} (hK : IsCompact K) (hKd : K⊆{Z | distinct g Z}) :
    ∃ M : NNReal,LipschitzOnWith M (particleField g s) K := by
  obtain ⟨hO,hF⟩ := fa_open_smooth g hg s N
  have hC : ContDiffOn ℝ 1 (particleField g s) {Z : LiftConfig N | distinct g Z} := hF.of_le (by simp)
  have hLL : LocallyLipschitzOn {Z : LiftConfig N | distinct g Z} (particleField g s) := by
    intro x hx
    obtain ⟨M,t,ht,hL⟩ := (hC.contDiffAt (hO.mem_nhds hx)).exists_lipschitzOnWith
    exact ⟨M,t,mem_nhdsWithin_of_mem_nhds ht,hL⟩
  exact LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK (hLL.mono hKd)

section Picard
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Generic Picard lemma copied from Part C LocalExistence.lean. -/
theorem fa_exists_sol_mem_ball {f : ℝ → E → E} {tmin tmax : ℝ} (t₀ : Icc tmin tmax) (x₀ x : E)
    {a r L K : ℝ≥0} (hf : IsPicardLindelof f t₀ x₀ a r L K) (hx : x ∈ closedBall x₀ r) :
    ∃ α : ℝ → E, α t₀ = x ∧ (∀ t ∈ Icc tmin tmax, α t ∈ closedBall x₀ a) ∧
      ∀ t ∈ Icc tmin tmax, HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t := by
  obtain ⟨β, hβ⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx
  refine ⟨β.compProj, ?_, fun t _ => β.compProj_mem_closedBall hf.mul_max_le, ?_⟩
  · rw [ODE.FunSpace.compProj_val, ← hβ, ODE.FunSpace.next_apply₀]
  · intro t ht
    apply (ODE.hasDerivWithinAt_picard_Icc t₀.property hf.continuousOn_uncurry
      β.continuous_compProj.continuousOn (fun _ _ => β.compProj_mem_closedBall hf.mul_max_le) x ht).congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hβ]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
end Picard

/-- Autonomous version of Part C's uniform positive step: any compact
collision-free set has a single existence time, usable at any start time. -/
theorem fa_uniform_step (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ}
    {K : Set (LiftConfig N)} (hK : IsCompact K) (hKd : K⊆{Z | distinct g Z}) :
    ∃ h : ℝ, 0<h ∧ ∀ τ : ℝ,∀ Z∈K,∃ γ : ℝ→LiftConfig N,γ τ=Z ∧
      ∀ t∈Icc τ (τ+h), distinct g (γ t) ∧ HasDerivWithinAt γ (particleField g s (γ t)) (Icc τ (τ+h)) t := by
  obtain ⟨hO,hF⟩ := fa_open_smooth g hg s N
  obtain ⟨δ,hδ,hsub⟩ := hK.exists_cthickening_subset_open hO hKd
  let K₀ := cthickening δ K
  have hK₀ : IsCompact K₀ := hK.cthickening
  obtain ⟨M,hM⟩ := fa_lipschitz_compact g hg s hK₀ hsub
  obtain ⟨Cb,hCb⟩ := hK₀.exists_bound_of_continuousOn (hF.continuousOn.mono hsub)
  let B := max Cb 0
  have hB : 0≤B := le_max_right _ _
  let h := min 1 ((δ/2)/(B+1))
  have hh : 0<h := lt_min one_pos (div_pos (by linarith) (by linarith))
  have hhb : h≤(δ/2)/(B+1) := min_le_right _ _
  have hCh : B*h≤δ/2 := by
    have h1 := mul_le_mul_of_nonneg_left hhb hB
    have h2 : B*((δ/2)/(B+1))≤δ/2 := by
      rw [mul_div_assoc',div_le_iff₀ (by linarith)]
      nlinarith
    exact h1.trans h2
  refine ⟨h,hh,?_⟩
  intro τ Z hZ
  let a : ℝ≥0 := Real.toNNReal δ
  let r : ℝ≥0 := Real.toNNReal (δ/2)
  let L : ℝ≥0 := Real.toNNReal B
  have ha : (a:ℝ)=δ := Real.coe_toNNReal _ hδ.le
  have hr : (r:ℝ)=δ/2 := Real.coe_toNNReal _ (by linarith)
  have hL : (L:ℝ)=B := Real.coe_toNNReal _ hB
  have hball : closedBall Z δ⊆K₀ := closedBall_subset_cthickening hZ δ
  let t₀ : Icc τ (τ+h) := ⟨τ,left_mem_Icc.mpr (by linarith)⟩
  have hP : IsPicardLindelof (fun (_ : ℝ) (x : LiftConfig N)=>particleField g s x) t₀ Z a r L M :=
    { lipschitzOnWith := fun t _=>by rw [ha];exact hM.mono hball
      continuousOn := fun _ _=>continuousOn_const
      norm_le := fun t ht x hx=>by rw [ha] at hx;rw [hL];exact (hCb x (hball hx)).trans (le_max_left _ _)
      mul_max_le := by
        rw [ha,hr,hL]
        change B*max (τ+h-τ) (τ-τ)≤δ-δ/2
        rw [add_sub_cancel_left,sub_self,max_eq_left hh.le]
        linarith }
  obtain ⟨γ,hγ0,hγball,hγd⟩ := fa_exists_sol_mem_ball t₀ Z Z hP (mem_closedBall_self (by rw [hr];linarith))
  refine ⟨γ,hγ0,fun t ht=>⟨hsub (hball (by rw [←ha];exact hγball t ht)),hγd t ht⟩⟩

/-- FA4. -/
theorem fa_local_exist (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (Z : LiftConfig N)
    (hZ : distinct g Z) : ∃ S : ℝ, ∃ γ, TrajectoryOn g s Z S γ := by
  have hsub : ({Z} : Set (LiftConfig N))⊆{Z | distinct g Z} := by simpa using hZ
  obtain ⟨h,hh,hstep⟩ := fa_uniform_step g hg s isCompact_singleton hsub
  obtain ⟨γ,hγ0,hγd⟩ := hstep 0 Z (mem_singleton _)
  simp only [zero_add] at hγd
  exact ⟨h,γ,hh,hγ0,(fun t ht=>(hγd t ht).2.continuousWithinAt),hγd⟩

/-- FA5. -/
theorem fa_unique (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (Z : LiftConfig N)
    (S S' : ℝ) (γ γ' : ℝ → LiftConfig N) (h : TrajectoryOn g s Z S γ) (h' : TrajectoryOn g s Z S' γ') :
    ∀ t ∈ Icc 0 (min S S'), γ t = γ' t := by
  let T := min S S'
  have hsub : Icc 0 T⊆Icc 0 S := Icc_subset_Icc le_rfl (min_le_left _ _)
  have hsub' : Icc 0 T⊆Icc 0 S' := Icc_subset_Icc le_rfl (min_le_right _ _)
  have hc := h.2.2.1.mono hsub
  have hc' := h'.2.2.1.mono hsub'
  let K := γ '' Icc 0 T ∪ γ' '' Icc 0 T
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hc).union (isCompact_Icc.image_of_continuousOn hc')
  have hKd : K⊆{Z | distinct g Z} := by
    rintro x (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact (h.2.2.2 t (hsub ht)).1
    · exact (h'.2.2.2 t (hsub' ht)).1
  obtain ⟨M,hM⟩ := fa_lipschitz_compact g hg s hK hKd
  have hnhds (t : ℝ) (ht : t∈Ico 0 T) : Icc 0 T ∈ 𝓝[Ici t] t :=
    mem_of_superset (Ico_mem_nhdsGE ht.2) fun x hx=>⟨ht.1.trans hx.1,hx.2.le⟩
  have hd (t : ℝ) (ht : t∈Ico 0 T) : HasDerivWithinAt γ (particleField g s (γ t)) (Ici t) t :=
    (((h.2.2.2 t (hsub ⟨ht.1,ht.2.le⟩)).2).mono hsub).mono_of_mem_nhdsWithin (hnhds t ht)
  have hd' (t : ℝ) (ht : t∈Ico 0 T) : HasDerivWithinAt γ' (particleField g s (γ' t)) (Ici t) t :=
    (((h'.2.2.2 t (hsub' ⟨ht.1,ht.2.le⟩)).2).mono hsub').mono_of_mem_nhdsWithin (hnhds t ht)
  exact ODE_solution_unique_of_mem_Icc_right (v:=fun _=>particleField g s)
    (s:=fun _=>K) (K:=M) (a:=0) (b:=T) (fun _ _=>hM) hc hd
    (fun t ht=>Or.inl ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩) hc' hd'
    (fun t ht=>Or.inr ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩) (h.2.1.trans h'.2.1.symm)

/-- Assembly of the frozen local-particle-flow theorem, without importing
the statement file. -/
theorem fa_assembled (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (N : ℕ) (hN : 2≤N) :
    IsOpen {Z : LiftConfig N | distinct g Z} ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (particleField g s (N := N)) {Z | distinct g Z} ∧
      (∀ Z : LiftConfig N, distinct g Z →
        ∃ S : ℝ, ∃ γ, TrajectoryOn g s Z S γ) ∧
      ∀ (Z : LiftConfig N) (S S' : ℝ) (γ γ' : ℝ → LiftConfig N),
        TrajectoryOn g s Z S γ → TrajectoryOn g s Z S' γ' →
          ∀ t ∈ Icc 0 (min S S'), γ t = γ' t :=
  ⟨(fa_open_smooth g hg s N).1,(fa_open_smooth g hg s N).2,
    fa_local_exist g hg s N,fa_unique g hg s N⟩

end ThermalChaos.FlowProofs
