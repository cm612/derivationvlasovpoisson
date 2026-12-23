module

public import VPFPChaos.Forward.Duality
public import VPFPChaos.Forward.Mollify
public import VPFPChaos.Infra.Dynkin.GenK
public import VPFPChaos.Infra.Dynkin.Formula
public import VPFPChaos.Infra.Dynkin.Glue
public import VPFPChaos.Infra.Dynkin.Hitting
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! The weak backward equation via the stopped Dynkin formula. -/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Set Metric Topology
open scoped NNReal ENNReal

variable {N : ℕ}

/-- Translation of one position slot by a period leaves every iterated derivative unchanged. -/
theorem smoothTest_iterated_periodic {G : Geometry} {χ : Config N → ℝ}
    (hχ : IsPeriodicConfig G N χ) (m : ℕ) (z : Config N)
    (i : Fin N) (p : Pos) (hp : p ∈ G.periods) :
    iteratedFDeriv ℝ m χ (Function.update z i ((z i).1+p,(z i).2)) = iteratedFDeriv ℝ m χ z := by
  classical
  let a : Config N := Pi.single i (p,0)
  have ha (q : Config N) : q+a = Function.update q i ((q i).1+p,(q i).2) := by
    funext k
    by_cases hk : k=i
    · subst k
      simp [a]
      apply Prod.ext <;> simp [Prod.fst_add,Prod.snd_add]
    · simp [a,hk]
  have he : (fun q => χ (q+a)) = χ := funext fun q => by rw [ha,hχ q i p hp]
  rw [← ha, ← iteratedFDeriv_comp_add_right m a z, he]

private theorem smoothTest_lattice_periodic {V : Type*} {f : Config N → V}
    (hf : ∀ z i p, p ∈ Geometry.torus.periods →
      f (Function.update z i ((z i).1+p,(z i).2)) = f z)
    (n : MollifyLattice N) (z : Config N) : f (mollifyShift n+z) = f z := by
  classical
  let Y (s : Finset (Fin N)) : Config N := fun i =>
    if i ∈ s then (mollifyShift n + z) i else z i
  have hY (s : Finset (Fin N)) : f (Y s) = f z := by
    induction s using Finset.induction_on with
    | empty => simp [Y]
    | insert i s hi ih =>
      let p : Pos := (mollifyShift n i).1
      have hp : p ∈ Geometry.torus.periods := fun a => ⟨n i a, rfl⟩
      have heq : Y (insert i s) = Function.update (Y s) i (((Y s) i).1 + p, ((Y s) i).2) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [Y, hi, mollifyShift, p, add_comm, Prod.add_def]
        · simp [Y, hj]
      rw [heq, hf _ _ _ hp, ih]
  have he : Y Finset.univ = mollifyShift n + z := by
    funext i; simp [Y]
  rw [← he]
  exact hY Finset.univ

private theorem smoothTest_cell_bound (x : Pos) (hx : x ∈ Geometry.cell .torus) : ‖x‖ ≤ 2 := by
  change ∀ i, 0 ≤ x i ∧ x i < 1 at hx
  have h3 : ∀ i, x i ^ 2 ≤ 1 := fun i => by nlinarith [(hx i).1, (hx i).2]
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.2
  refine ⟨by norm_num, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  have hsum : ∑ i : Fin 3, x i ^ 2 ≤ ∑ _i : Fin 3, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => h3 i
  simp at hsum; linarith

/-- Iterated derivatives vanish where any velocity is outside the velocity
support. The same is true for positions in whole space. -/
theorem smoothTest_iterated_zero_vel {χ : Config N → ℝ} {R : ℝ}
    (hχ : ∀ z, (∃ i, R < ‖(z i).2‖) → χ z = 0)
    (m : ℕ) (z : Config N) (i : Fin N) (hi : R < ‖(z i).2‖) :
    iteratedFDeriv ℝ m χ z = 0 := by
  have he : χ =ᶠ[𝓝 z] (fun _ => 0) := by
    have hc : Continuous (fun z : Config N => ‖(z i).2‖) := by fun_prop
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hi] with y hy
    exact hχ y ⟨i,hy⟩
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds]
  simp

private theorem smoothTest_iterated_zero_pos {χ : Config N → ℝ} {R : ℝ}
    (hχ : ∀ z, (∃ i, R < ‖(z i).1‖) → χ z = 0)
    (m : ℕ) (z : Config N) (i : Fin N) (hi : R < ‖(z i).1‖) :
    iteratedFDeriv ℝ m χ z = 0 := by
  have he : χ =ᶠ[𝓝 z] (fun _ => 0) := by
    have hc : Continuous (fun z : Config N => ‖(z i).1‖) := by fun_prop
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hi] with y hy
    exact hχ y ⟨i,hy⟩
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds]
  simp

/-- A smooth test on either geometry has bounded iterated derivatives of all orders. -/
theorem smoothTest_iterated_bound {G : Geometry} {χ : Config N → ℝ}
    (hχ : IsSmoothTest G N χ) (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖iteratedFDeriv ℝ m χ z‖ ≤ K := by
  obtain ⟨R,hR⟩ := hχ.2.2.1
  have hc := (hχ.1.continuous_iteratedFDeriv (m := m) (by simp)).norm
  cases hgeom : G with
  | whole =>
    obtain ⟨S,hS⟩ := hχ.2.2.2 hgeom
    let M := max 0 (max R S)
    obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Config N) M).bddAbove_image hc.continuousOn
    refine ⟨max K 0,le_max_right _ _, fun z => ?_⟩
    by_cases hz : z ∈ closedBall (0:Config N) M
    · exact (hK (mem_image_of_mem _ hz)).trans (le_max_left _ _)
    · by_cases hv : ∀ i, ‖(z i).2‖ ≤ R
      · have hi : ∃ i, S < ‖(z i).1‖ := by
          by_contra! hh
          apply hz
          rw [mem_closedBall_zero_iff]
          apply (pi_norm_le_iff_of_nonneg (le_max_left _ _)).2
          intro i
          rw [Prod.norm_def]
          exact max_le ((hh i).trans ((le_max_right _ _).trans (le_max_right _ _)))
            ((hv i).trans ((le_max_left _ _).trans (le_max_right _ _)))
        obtain ⟨i,hi⟩ := hi
        rw [smoothTest_iterated_zero_pos hS m z i hi, norm_zero]
        exact le_max_right _ _
      · push_neg at hv
        obtain ⟨i,hi⟩ := hv
        rw [smoothTest_iterated_zero_vel hR m z i hi,norm_zero]
        exact le_max_right _ _
  | torus =>
    let M := max 2 R
    obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Config N) M).bddAbove_image hc.continuousOn
    refine ⟨max K 0,le_max_right _ _,fun z => ?_⟩
    by_cases hv : ∀ i, ‖(z i).2‖ ≤ R
    · let n : MollifyLattice N := fun i a => ⌈-(z i).1 a⌉
      let y := mollifyShift n+z
      have hy : y ∈ closedBall (0:Config N) M := by
        rw [mem_closedBall_zero_iff]
        apply (pi_norm_le_iff_of_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _))).2
        intro i
        rw [Prod.norm_def]
        apply max_le
        · have hcell : (y i).1 ∈ Geometry.cell .torus := by
            intro a
            change 0 ≤ ((n i a:ℤ):ℝ) + (z i).1 a ∧ ((n i a:ℤ):ℝ) + (z i).1 a < 1
            dsimp [n]
            constructor
            · linarith [Int.le_ceil (-(z i).1 a)]
            · linarith [Int.ceil_lt_add_one (-(z i).1 a)]
          exact (smoothTest_cell_bound _ hcell).trans (le_max_left _ _)
        · simpa [y,mollifyShift] using (hv i).trans (le_max_right (2:ℝ) R)
      have hp : iteratedFDeriv ℝ m χ y = iteratedFDeriv ℝ m χ z :=
        smoothTest_lattice_periodic
          (fun z i p hp => smoothTest_iterated_periodic (by simpa [hgeom] using hχ.2.1) m z i p hp) n z
      rw [← hp]
      exact (hK (mem_image_of_mem _ hy)).trans (le_max_left _ _)
    · push_neg at hv
      obtain ⟨i,hi⟩ := hv
      rw [smoothTest_iterated_zero_vel hR m z i hi,norm_zero]
      exact le_max_right _ _

/-- Smooth tests meet the global bounded C³ hypothesis of Dynkin. -/
theorem smoothTest_isC3b {G : Geometry} {χ : Config N → ℝ}
    (hχ : IsSmoothTest G N χ) : ∃ K : ℝ, Dynkin.IsC3b χ K := by
  obtain ⟨K0,hK0,h0⟩ := smoothTest_iterated_bound hχ 0
  obtain ⟨K1,hK1,h1⟩ := smoothTest_iterated_bound hχ 1
  obtain ⟨K2,hK2,h2⟩ := smoothTest_iterated_bound hχ 2
  obtain ⟨K3,hK3,h3⟩ := smoothTest_iterated_bound hχ 3
  refine ⟨K0+K1+K2+K3, hχ.1.of_le (by simp),?_,?_,?_,?_⟩
  · intro z
    have h := h0 z
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
    linarith
  · intro z
    have h := h1 z
    rw [norm_iteratedFDeriv_one] at h
    linarith
  · intro z; linarith [h2 z]
  · intro z; linarith [h3 z]

/-- Velocity reflection as a continuous linear map. -/
noncomputable def flipVCLM (N : ℕ) : Config N →L[ℝ] Config N :=
  ContinuousLinearMap.pi fun i =>
    ((ContinuousLinearMap.fst ℝ Pos Pos).comp (ContinuousLinearMap.proj i)).prod
      (-((ContinuousLinearMap.snd ℝ Pos Pos).comp (ContinuousLinearMap.proj i)))

@[simp] theorem flipVCLM_apply (z : Config N) : flipVCLM N z = flipV z := rfl

private theorem flip_smoothTest {G : Geometry} {χ : Config N → ℝ}
    (hχ : IsSmoothTest G N χ) : IsSmoothTest G N (fun z => χ (flipV z)) := by
  refine ⟨hχ.1.comp (flipVCLM N).contDiff,periodic_comp_flipV hχ.2.1,?_,?_⟩
  · obtain ⟨R,hR⟩ := hχ.2.2.1
    refine ⟨R,fun z hz => hR (flipV z) ?_⟩
    obtain ⟨i,hi⟩ := hz
    exact ⟨i,by simpa [flipV] using hi⟩
  · intro h
    obtain ⟨R,hR⟩ := hχ.2.2.2 h
    exact ⟨R,fun z hz => hR (flipV z) hz⟩

private theorem flip_slot_X (i : Fin N) (x : Pos) :
    flipVCLM N (Dynkin.slotCLM i (ContinuousLinearMap.inl ℝ Pos Pos x)) =
      Dynkin.slotCLM i (ContinuousLinearMap.inl ℝ Pos Pos x) := by
  funext k
  by_cases h : k=i
  · subst k
    simp [flipVCLM, Dynkin.slotCLM]
  · simp [flipVCLM, Dynkin.slotCLM,h]

private theorem flip_slot_V (i : Fin N) (x : Pos) :
    flipVCLM N (Dynkin.slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos x)) =
      -Dynkin.slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos x) := by
  funext k
  by_cases h : k=i
  · subst k
    simp [flipVCLM, Dynkin.slotCLM]
  · simp [flipVCLM, Dynkin.slotCLM,h]

private theorem flip_liftPV (i : Fin N) (a : Fin 3) :
    flipVCLM N (Dynkin.liftPV 0 (Pi.single i (EuclideanSpace.single a 1))) =
      -Dynkin.liftPV 0 (Pi.single i (EuclideanSpace.single a 1)) := by
  funext k
  simp [flipVCLM,Dynkin.liftPV]

/-- The time-reversed generator is the formal adjoint in the forward equation. -/
theorem genAdj_eq_genReg_flip (I : Interaction) (ρ : ℝ) {χ : Config N → ℝ}
    (hχ : ContDiff ℝ 2 χ) (z : Config N) :
    genReg I N ρ (fun z => χ (flipV z)) (flipV z) = genAdj I N ρ χ z := by
  have hcd : ContDiff ℝ 2 (fun z => χ (flipV z)) := hχ.comp (flipVCLM N).contDiff
  have hd : fderiv ℝ (fun z => χ (flipV z)) (flipV z) =
      (fderiv ℝ χ z).comp (flipVCLM N) := by
    change fderiv ℝ (χ ∘ flipVCLM N) (flipV z) = _
    rw [fderiv_comp _ (hχ.differentiable (by norm_num) _ ) (flipVCLM N).differentiableAt,
      ContinuousLinearMap.fderiv, flipVCLM_apply, flipV_flipV]
  have hdd : iteratedFDeriv ℝ 2 (fun z => χ (flipV z)) (flipV z) =
      (iteratedFDeriv ℝ 2 χ z).compContinuousLinearMap (fun _ => flipVCLM N) := by
    change iteratedFDeriv ℝ 2 (χ ∘ flipVCLM N) (flipV z) = _
    rw [(flipVCLM N).iteratedFDeriv_comp_right hχ _ (by norm_num),
      flipVCLM_apply, flipV_flipV]
  have hF : forceReg I N ρ (flipV z) = forceReg I N ρ z :=
    forceReg_congr_pos I ρ (fun _ => rfl)
  have hneg (D : Config N [×2]→L[ℝ] ℝ) (v : Config N) :
      D ![-v,-v] = D ![v,v] := by
    have he : ![-v,-v] = (fun k : Fin 2 => (-1:ℝ) • (![v,v] k)) := by
      funext k
      fin_cases k <;> simp
    rw [he,D.map_smul_univ]
    norm_num
  rw [genReg,Dynkin.genK_eq_closed hcd,hd,hdd,hF]
  simp only [ContinuousLinearMap.comp_apply,flip_slot_X,flip_slot_V,ContinuousLinearMap.map_neg]
  have heX (i : Fin N) :
      (flipV z i).2 = -(z i).2 := rfl
  simp_rw [heX, map_neg]
  have heD (i : Fin N) (a : Fin 3) :
      (fun k : Fin 2 => flipVCLM N (![Dynkin.liftPV 0 (Pi.single i (EuclideanSpace.single a 1)),
        Dynkin.liftPV 0 (Pi.single i (EuclideanSpace.single a 1))] k)) =
        ![-Dynkin.liftPV 0 (Pi.single i (EuclideanSpace.single a 1)),
          -Dynkin.liftPV 0 (Pi.single i (EuclideanSpace.single a 1))] := by
    funext k
    fin_cases k <;> exact flip_liftPV i a
  simp_rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,heD,hneg]
  unfold genAdj
  simp_rw [Dynkin.inner_gradX (hχ.differentiable (by norm_num)),
    Dynkin.inner_gradV (hχ.differentiable (by norm_num))]
  simp_rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  rw [← Finset.mul_sum,Dynkin.sum_hessian_basis hχ]
  ring

/-- Boundedness follows from compact velocity support, not from a global bound on velocities. -/
theorem genReg_bounded (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ) {χ : Config N → ℝ}
    (hχ : IsSmoothTest I.geom N χ) : ∃ B, ∀ z, |genReg I N ρ χ z| ≤ B := by
  obtain ⟨K,hK⟩ := smoothTest_isC3b hχ
  obtain ⟨R,hR⟩ := hχ.2.2.1
  obtain ⟨C,hC⟩ := (regKernel_isRegKernel I hρ).bdd
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK.bound0 0)
  refine ⟨N*K*(max R 0 + max C 0 + 3*|I.σ|),fun z => ?_⟩
  by_cases hv : ∀ i, ‖(z i).2‖ ≤ R
  · exact Dynkin.abs_genK_le hK I.σ z _ (fun i => (hv i).trans (le_max_left _ _))
      (fun i => Dynkin.forceKt_norm_le _ N (fun x => (hC x).trans (le_max_left _ _))
        (le_max_right _ _) z i)
  · push Not at hv
    obtain ⟨i,hi⟩ := hv
    have h1 := smoothTest_iterated_zero_vel hR 1 z i hi
    have h2 := smoothTest_iterated_zero_vel hR 2 z i hi
    have hd : fderiv ℝ χ z = 0 := by
      have hn := norm_iteratedFDeriv_one (𝕜 := ℝ) (f := χ) (x := z)
      rw [h1,norm_zero] at hn
      exact norm_eq_zero.mp hn.symm
    rw [genReg,Dynkin.genK_eq_closed (hχ.1.of_le (by norm_num)) I.σ z _,hd,h2]
    simp only [zero_apply,add_zero,Finset.sum_const_zero,mul_zero,abs_zero]
    positivity

theorem genReg_continuous (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ) {χ : Config N → ℝ}
    (hχ : IsSmoothTest I.geom N χ) : Continuous (genReg I N ρ χ) := by
  obtain ⟨L,hL⟩ := forceReg_lipschitz I (N := N) hρ
  have H : ContDiff ℝ 2 χ := hχ.1.of_le (by norm_num)
  have hc : Continuous (fun z : Config N => (z,forceReg I N ρ z)) := continuous_id.prodMk hL.continuous
  have hc' := (Dynkin.continuous_genK H I.σ).comp hc
  have e : genReg I N ρ χ = (fun z => Dynkin.genK I.σ χ z (forceReg I N ρ z)) := rfl
  rw [e]
  exact hc'

theorem genReg_periodic (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ) {χ : Config N → ℝ}
    (hχ : IsSmoothTest I.geom N χ) : IsPeriodicConfig I.geom N (genReg I N ρ χ) := by
  intro z i p hp
  let y := Function.update z i ((z i).1+p,(z i).2)
  have hy : ∀ l, (y l).2 = (z l).2 := fun l => by
    by_cases h : l=i
    · subst l; simp [y]
    · simp [y,h]
  have hd : fderiv ℝ χ y = fderiv ℝ χ z := by
    have h := smoothTest_iterated_periodic hχ.2.1 1 z i p hp
    have he := congrArg (fun D : Config N [×1]→L[ℝ] ℝ => fun v : Config N => D ![v]) h
    apply ContinuousLinearMap.ext
    intro v
    simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero] using congrFun he v
  change genReg I N ρ χ y = genReg I N ρ χ z
  rw [genReg,Dynkin.genK_eq_closed (hχ.1.of_le (by norm_num)),genReg,
    Dynkin.genK_eq_closed (hχ.1.of_le (by norm_num)),hd,
    forceReg_periodic_update I hρ z i p hp,
    smoothTest_iterated_periodic hχ.2.1 2 z i p hp]
  simp_rw [hy]

end VPFPChaos

namespace VPFPChaos.Dynkin

open CoulombCutoff MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped NNReal ENNReal

/-- The concrete regular flow satisfies the process equations (explicit witness of O1). -/
theorem isRegProcess_regSol {U : Type*} [MeasurableSpace U] {N : ℕ} (I : Interaction) {ρ : ℝ}
    {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) {ν : Measure U} [IsFiniteMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (_hW : IsWienerMeasure W) (z0 : U → Config N)
    (hz0 : Measurable z0) :
    IsRegProcess Kt z0 I.σ ν W (fun t p => regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) (t : ℝ)) := by
  obtain ⟨L, hL⟩ := forceKt_lipschitz hK N
  refine
    { cont := fun p => (regSol_continuous hL _ p.2 (z0 p.1)).comp NNReal.continuous_coe
      adapted := fun t => ?_
      start := fun p => ?_
      position := Filter.Eventually.of_forall fun p t i => ?_
      velocity := Filter.Eventually.of_forall fun p t i => ?_ }
  · -- adaptedness: the process at time `t` is a measurable function of the past at time `t`
    have hGm : Measurable fun q : Samp U N =>
        regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) q.2 (z0 q.1) (t : ℝ) :=
      (regSol_continuous_init hL _ (t := (t : ℝ)) t.2).measurable.comp
        ((hz0.comp measurable_fst).prodMk measurable_snd)
    show Measurable[filt t] fun p : Samp U N =>
        regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) (t : ℝ)
    have hfun : (fun p : Samp U N => regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) (t : ℝ))
        = (fun q : Samp U N => regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) q.2 (z0 q.1) (t : ℝ))
          ∘ past t := by
      funext p
      exact (regSol_past hL _ t p.2 (z0 p.1)).symm
    rw [hfun]
    exact hGm.comp (comap_measurable (past t))
  · show regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) ((0 : ℝ≥0) : ℝ) = z0 p.1
    rw [NNReal.coe_zero]
    exact regSol_zero hL _ p.2 (z0 p.1)
  · -- position equation
    show (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) (t : ℝ) i).1 =
      (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) ((0 : ℝ≥0) : ℝ) i).1 +
        ∫ u in (0 : ℝ)..(t : ℝ),
          (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) ((u.toNNReal : ℝ≥0) : ℝ) i).2
    rw [NNReal.coe_zero, regSol_zero hL _ p.2 (z0 p.1),
      regSol_position hL _ p.2 (z0 p.1) i (t : ℝ)]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu' := hu
    rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hu'
    simp only [Real.coe_toNNReal u hu'.1]
  · -- velocity equation
    show (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) (t : ℝ) i).2 =
      (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) ((0 : ℝ≥0) : ℝ) i).2 +
        (∫ u in (0 : ℝ)..(t : ℝ),
          forceKt Kt N (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1)
            ((u.toNNReal : ℝ≥0) : ℝ)) i) +
        Real.sqrt (2 * I.σ) • (p.2 i t - p.2 i 0)
    have hn : noiseInc (Real.sqrt (2 * I.σ)) p.2 (t : ℝ) i =
        Real.sqrt (2 * I.σ) • (p.2 i t - p.2 i 0) := by
      simp only [noiseInc, noiseAt, Real.toNNReal_coe, Real.toNNReal_zero]
    have hint : (∫ u in (0 : ℝ)..(t : ℝ),
          forceKt Kt N (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1)
            ((u.toNNReal : ℝ≥0) : ℝ)) i) =
        ∫ u in (0 : ℝ)..(t : ℝ), forceKt Kt N (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2
          (z0 p.1) u) i := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have h := coe_toNNReal_eqOn t hu
      simp only [id] at h
      simp only [h]
    rw [NNReal.coe_zero, regSol_zero hL _ p.2 (z0 p.1),
      regSol_velocity hL (fun z z' h => forceKt_congr_pos Kt N h) _ p.2 (z0 p.1) i (t : ℝ),
      hint, hn]

open Classical in
/-- At regularised collisions the stopped system is still valid. The proof of O4
does not use separation; only the velocity bound is required. -/
theorem stoppedSys_of_regProcess_no_sep {U : Type*} [MeasurableSpace U] {N : ℕ} (I : Interaction)
    {ρ : ℝ} {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) {ν : Measure U} [IsFiniteMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) {z0 : U → Config N}
    {Zr : ℝ≥0 → Samp U N → Config N} (hZ : IsRegProcess Kt z0 I.σ ν W Zr)
    {k : ℕ} (hk : k ≤ N) (ζ : Samp U N → ℝ≥0∞) (hstop : IsStopTime ζ)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ p (t : ℝ≥0), (t : ℝ≥0∞) < ζ p → ∀ i, ‖(Zr t p i).2‖ ≤ M) :
    ∃ C : ℝ, StoppedSys hk I.σ ν W ζ
      (fun t p i => Zr (stopT (ζ p) t) p (Fin.castLE hk i))
      (fun t p i => if (t : ℝ≥0∞) < ζ p then forceKt Kt N (Zr t p) (Fin.castLE hk i) else 0)
      C M := by
  obtain ⟨B, hB⟩ := hK.bdd
  have hB' : ∀ x, ‖Kt x‖ ≤ max B 0 := fun x => (hB x).trans (le_max_left _ _)
  obtain ⟨L, hL⟩ := forceKt_lipschitz hK N
  have hforceC : Continuous (forceKt Kt N) := hL.continuous
  have hcontZ : ∀ p, Continuous fun t => Zr t p := hZ.cont
  have hcoord : ∀ p (j : Fin N), Continuous fun u : ℝ => Zr u.toNNReal p j := fun p j =>
    (continuous_apply j).comp ((hcontZ p).comp continuous_real_toNNReal)
  have hforceZ : ∀ p, Continuous fun u : ℝ => forceKt Kt N (Zr u.toNNReal p) := fun p =>
    hforceC.comp ((hcontZ p).comp continuous_real_toNNReal)
  have hcoordF : ∀ p (i : Fin k),
      Continuous fun u : ℝ => forceKt Kt N (Zr u.toNNReal p) (Fin.castLE hk i) := fun p i =>
    (continuous_apply (Fin.castLE hk i)).comp (hforceZ p)
  have hJoint : Measurable fun q : ℝ≥0 × Samp U N => Zr q.1 q.2 :=
    measurable_uncurry_of_continuous_of_measurable (fun p => hcontZ p)
      (fun t => (hZ.adapted t).mono (filt_le t) le_rfl)
  have hζm : Measurable ζ := measurable_stopTime' hstop
  have hset : MeasurableSet {q : ℝ≥0 × Samp U N | (q.1 : ℝ≥0∞) < ζ q.2} :=
    measurableSet_lt (Measurable.coe_nnreal_ennreal measurable_fst) (hζm.comp measurable_snd)
  have hbM : ∀ i : Fin k, Measurable fun q : ℝ≥0 × Samp U N =>
      if (q.1 : ℝ≥0∞) < ζ q.2 then forceKt Kt N (Zr q.1 q.2) (Fin.castLE hk i) else 0 := fun i =>
    Measurable.ite hset
      ((measurable_pi_apply (Fin.castLE hk i)).comp (hforceC.measurable.comp hJoint))
      measurable_const
  have hAd : ∀ t : ℝ≥0, Measurable[filt t] (fun p : Samp U N => Zr (stopT (ζ p) t) p) := by
    intro t
    have hSA : MeasureTheory.StronglyAdapted (sampFilt U N) Zr :=
      fun s => (hZ.adapted s).stronglyMeasurable
    have hSP := hSA.isStronglyProgressive_of_continuous hcontZ
    have hτ := isStoppingTime_stopT' hstop t
    have hle : ∀ p, ((stopT (ζ p) t : ℝ≥0) : WithTop ℝ≥0) ≤ ((t : ℝ≥0) : WithTop ℝ≥0) :=
      fun p => WithTop.coe_le_coe.2 (stopT_le' _ t)
    have hSM := MeasureTheory.stronglyMeasurable_stoppedValue_of_le hSP hτ hle
    exact hSM.measurable
  have hA : ∀ t : ℝ≥0, Measurable[filt t]
      (fun p : Samp U N => fun i : Fin k => Zr (stopT (ζ p) t) p (Fin.castLE hk i)) :=
    fun t => measurable_fn_fin fun i => (measurable_pi_apply (Fin.castLE hk i)).comp (hAd t)
  have hbA : ∀ t : ℝ≥0, Measurable[filt t] (fun p : Samp U N => fun i : Fin k =>
      if (t : ℝ≥0∞) < ζ p then forceKt Kt N (Zr t p) (Fin.castLE hk i) else 0) := by
    intro t
    have hsetT : MeasurableSet[filt t] {p : Samp U N | (t : ℝ≥0∞) < ζ p} := by
      have heq : {p : Samp U N | (t : ℝ≥0∞) < ζ p} = {p | ζ p ≤ (t : ℝ≥0∞)}ᶜ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      rw [heq]
      exact (hstop t).compl
    have hF : Measurable[filt t] fun p : Samp U N => forceKt Kt N (Zr t p) :=
      hforceC.measurable.comp (hZ.adapted t)
    exact measurable_fn_fin fun i =>
      Measurable.ite hsetT ((measurable_pi_apply (Fin.castLE hk i)).comp hF) measurable_const
  -- the position integrand, rewritten on the live set
  have hint : ∀ p (i : Fin k) (t : ℝ≥0), ∫ u in (0 : ℝ)..(t : ℝ),
      (if live (ζ p) u then (Zr (stopT (ζ p) u.toNNReal) p (Fin.castLE hk i)).2 else 0) =
      ∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then (Zr u.toNNReal p (Fin.castLE hk i)).2 else 0) :=
    fun p i t => intervalIntegral.integral_congr fun u _ =>
      live_stopT_congr (ζ' := ζ p) u (fun s => (Zr s p (Fin.castLE hk i)).2)
  have hvelint : ∀ p (i : Fin k) (t : ℝ≥0), ∫ u in (0 : ℝ)..(t : ℝ),
      (if live (ζ p) u then (if (u.toNNReal : ℝ≥0∞) < ζ p then
        forceKt Kt N (Zr u.toNNReal p) (Fin.castLE hk i) else 0) else 0) =
      ∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then forceKt Kt N (Zr u.toNNReal p) (Fin.castLE hk i)
        else 0) :=
    fun p i t => intervalIntegral.integral_congr fun u _ =>
      live_ite_ite (ζ' := ζ p) u (fun u => forceKt Kt N (Zr u.toNNReal p) (Fin.castLE hk i))
  refine ⟨max B 0, ?_⟩
  refine
    { C_nonneg := le_max_right _ _
      M_nonneg := hM0
      stop := hstop
      adapted := fun t => hA t
      cont := ?_
      frozen := ?_
      b_meas := ?_
      b_adapted := fun t => hbA t
      b_cont := ?_
      b_bdd := ?_
      v_bdd := ?_
      position := ?_
      velocity := ?_ }
  · intro p
    exact continuous_pi fun i =>
      (continuous_apply (Fin.castLE hk i)).comp ((hcontZ p).comp (stopT_continuous' (ζ p)))
  · intro p t ht
    have hne : ζ p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
    show (fun i : Fin k => Zr (stopT (ζ p) t) p (Fin.castLE hk i)) =
      fun i : Fin k => Zr (stopT (ζ p) (ζ p).toNNReal) p (Fin.castLE hk i)
    rw [stopT_eq_of_le' ht, stopT_eq_of_le' (ENNReal.coe_toNNReal hne).symm.le]
  · exact Measurable.of_eval fun i => hbM i
  · intro p s hs
    have hev : ∀ᶠ u : ℝ≥0 in nhds s, (u : ℝ≥0∞) < ζ p :=
      (ENNReal.continuous_coe.tendsto s).eventually (gt_mem_nhds hs)
    have hFc : ContinuousAt
        (fun u : ℝ≥0 => fun i : Fin k => forceKt Kt N (Zr u p) (Fin.castLE hk i)) s :=
      (continuous_pi fun i =>
        (continuous_apply (Fin.castLE hk i)).comp (hforceC.comp (hcontZ p))).continuousAt
    refine hFc.congr ?_
    filter_upwards [hev] with u hu
    simp only [hu, ↓reduceIte]
  · intro p s i hs
    simp only [hs, ↓reduceIte]
    exact forceKt_norm_le Kt N hB' (le_max_right _ _) (Zr s p) (Fin.castLE hk i)
  · intro p s i hs
    show ‖(Zr (stopT (ζ p) s) p (Fin.castLE hk i)).2‖ ≤ M
    rw [stopT_of_lt' hs]
    exact hM p s hs _
  · filter_upwards [hZ.position] with p hpos
    intro t i
    rw [stopT_zero' (ζ p), hpos (stopT (ζ p) t) (Fin.castLE hk i), hint p i t,
      live_integral_stopT (ζ' := ζ p) t (hcoord p (Fin.castLE hk i)).snd]
  · filter_upwards [hZ.velocity] with p hvel
    intro t i
    rw [stopT_zero' (ζ p), hvel (stopT (ζ p) t) (Fin.castLE hk i), hvelint p i t,
      live_integral_stopT (ζ' := ζ p) t (hcoordF p i)]


end VPFPChaos.Dynkin

namespace VPFPChaos.Dynkin

open CoulombCutoff MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U] {N : ℕ}

private theorem min_stop_measurable (ζ : Samp U N → ℝ≥0∞) (hζ : IsStopTime ζ) (t : ℝ≥0) :
    Measurable[filt t] (fun p => min (t : ℝ≥0∞) (ζ p)) := by
  refine measurable_of_Iic fun x => ?_
  by_cases hx : (t : ℝ≥0∞) ≤ x
  · have hu : (fun p => min (t : ℝ≥0∞) (ζ p)) ⁻¹' Iic x = univ := by
      ext p
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (min_le_left _ _).trans hx
    rw [hu]
    exact MeasurableSet.univ
  · push Not at hx
    have hxt : x ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hx le_top)
    obtain ⟨x', rfl⟩ : ∃ x' : ℝ≥0, x = (x' : ℝ≥0∞) :=
      ⟨x.toNNReal, (ENNReal.coe_toNNReal hxt).symm⟩
    have hx't : x' ≤ t := (ENNReal.coe_lt_coe.1 hx).le
    have hset : (fun p => min (t : ℝ≥0∞) (ζ p)) ⁻¹' Iic (x' : ℝ≥0∞) =
        {p | ζ p ≤ (x' : ℝ≥0∞)} := by
      ext p
      simp only [mem_preimage, mem_Iic, mem_setOf_eq]
      constructor
      · intro h
        rcases min_le_iff.1 h with h1 | h1
        · exact absurd h1 (not_le.2 hx)
        · exact h1
      · intro h
        exact (min_le_right _ _).trans h
    rw [hset]
    exact (filt_mono hx't) _ (hζ x')

open Classical in
/-- Stopped accumulated killing for any bounded measurable state-dependent rate. -/
noncomputable def stateClock (ζ : Samp U N → ℝ≥0∞) (Z : ℝ≥0 → Samp U N → Config N)
    (c : Config N → ℝ) (t : ℝ≥0) (p : Samp U N) : ℝ :=
  ∫ u in (0 : ℝ)..(t : ℝ), if live (ζ p) u then c (Z u.toNNReal p) else 0

theorem stateClock_adapted (ζ : Samp U N → ℝ≥0∞) (hstop : IsStopTime ζ)
    (Z : ℝ≥0 → Samp U N → Config N)
    (hZc : ∀ p, Continuous fun t => Z t p) (hZa : ∀ t, Measurable[filt t] (Z t))
    {c : Config N → ℝ} (hc : Measurable c) (t : ℝ≥0) :
    Measurable[filt t] (stateClock ζ Z c t) := by
  classical
  letI : MeasurableSpace (Samp U N) := filt t
  have hE : Measurable (fun p : Samp U N => min (t : ℝ≥0∞) (ζ p)) :=
    min_stop_measurable ζ hstop t
  have hZt : Measurable fun q : ℝ≥0 × Samp U N => Z (min q.1 t) q.2 :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun s p => Z (min s t) p)
      (fun p => (hZc p).comp (continuous_id.min continuous_const))
      (fun s => (hZa (min s t)).mono (filt_mono (min_le_right s t)) le_rfl)
  have hcomp : Measurable fun q : ℝ × Samp U N => (q.1.toNNReal, q.2) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  have hcZ : Measurable fun q : ℝ × Samp U N => c (Z (min q.1.toNNReal t) q.2) :=
    hc.comp (hZt.comp hcomp)
  set Φ : ℝ × Samp U N → ℝ := fun q =>
    if min (t : ℝ≥0∞) (ζ q.2) ≤ (q.1.toNNReal : ℝ≥0∞) then 0
    else c (Z (min q.1.toNNReal t) q.2) with hΦdef
  have hΦ : Measurable Φ := by
    refine Measurable.ite ?_ measurable_const hcZ
    exact measurableSet_le (hE.comp measurable_snd)
      (Measurable.coe_nnreal_ennreal (measurable_real_toNNReal.comp measurable_fst))
  have hint : Measurable fun p : Samp U N => ∫ u in Set.Ioc (0 : ℝ) t, Φ (u, p) := by
    have hsw : Measurable fun q : Samp U N × ℝ => Φ (q.2,q.1) := hΦ.comp measurable_swap
    exact (hsw.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)))).measurable
  have hEq : stateClock ζ Z c t = fun p => ∫ u in Set.Ioc (0 : ℝ) t, Φ (u, p) := by
    funext p
    unfold stateClock
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(Set.countable_singleton (t : ℝ)).ae_notMem volume] with u hut hu
    have hu' : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu.1.le
    have hlt : (u.toNNReal : ℝ) < (t : ℝ) := by
      rw [hu']
      exact lt_of_le_of_ne hu.2 (fun h => hut (by simpa using h))
    have hlt' : u.toNNReal < t := NNReal.coe_lt_coe.1 hlt
    have hmin : min u.toNNReal t = u.toNNReal := min_eq_left hlt'.le
    simp only [hΦdef]
    by_cases hl : (u.toNNReal : ℝ≥0∞) < ζ p
    · have hl' : live (ζ p) u := hl
      rw [if_pos hl', if_neg, hmin]
      exact not_le.2 (lt_min (ENNReal.coe_lt_coe.2 hlt') hl)
    · have hl' : ¬ live (ζ p) u := hl
      rw [if_neg hl', if_pos]
      exact (min_le_right _ _).trans (not_lt.1 hl)
  rw [hEq]
  exact hint

theorem killRate_state (ζ : Samp U N → ℝ≥0∞) (hstop : IsStopTime ζ)
    (Z : ℝ≥0 → Samp U N → Config N)
    (hZc : ∀ p, Continuous fun t => Z t p) (hZa : ∀ t, Measurable[filt t] (Z t))
    {c : Config N → ℝ} (hc : Measurable c) {B : ℝ} (hc0 : ∀ z, 0 ≤ c z)
    (hcB : ∀ z, c z ≤ B) :
    KillRate ζ (fun u p => c (Z u p)) B (stateClock ζ Z c) where
  nonneg := fun u p => hc0 _
  bdd := fun u p => hcB _
  meas := hc.comp (measurable_uncurry_of_continuous_of_measurable hZc
    (fun t => (hZa t).mono (filt_le t) le_rfl))
  A_def := fun p t => rfl
  A_adapted := stateClock_adapted ζ hstop Z hZc hZa hc

end VPFPChaos.Dynkin

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Set Metric Topology Dynkin
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U] {N : ℕ}

/-- Velocity truncation of a continuous regular process; there is no separation condition. -/
noncomputable def velStop (Z : ℝ≥0 → Samp U N → Config N) (m : ℕ)
    (p : Samp U N) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : ∃ i : Fin N, (m : ℝ) ≤ ‖(Z s p i).2‖), (s : ℝ≥0∞)

theorem velStop_isStopTime (Z : ℝ≥0 → Samp U N → Config N)
    (hZc : ∀ p, Continuous fun t => Z t p) (hZa : ∀ t, Measurable[filt t] (Z t))
    (m : ℕ) : IsStopTime (velStop Z m) := by
  let S : Set (Config N) := {z | ∃ i : Fin N, (m : ℝ) ≤ ‖(z i).2‖}
  have hS : IsClosed S := by
    have h : S = ⋃ i : Fin N, {z : Config N | (m : ℝ) ≤ ‖(z i).2‖} := by
      ext z; simp [S]
    rw [h]
    exact isClosed_iUnion_of_finite fun i => isClosed_le continuous_const
      ((continuous_snd.comp (continuous_apply i)).norm)
  exact isStopTime_hitting Z hZa hZc (fun _ => S) (fun _ => hS)
    (fun _ => measurable_const)

theorem velStop_bound (Z : ℝ≥0 → Samp U N → Config N) (m : ℕ)
    (p : Samp U N) (s : ℝ≥0) (hs : (s : ℝ≥0∞) < velStop Z m p) (i : Fin N) :
    ‖(Z s p i).2‖ ≤ m := by
  by_contra! h
  have hle : velStop Z m p ≤ s := iInf_le_of_le s (iInf_le_of_le ⟨i,h.le⟩ le_rfl)
  exact not_le_of_gt hs hle

theorem velStop_eventually (Z : ℝ≥0 → Samp U N → Config N)
    (hZc : ∀ p, Continuous fun t => Z t p) (p : Samp U N) (r : ℝ≥0) :
    ∀ᶠ m : ℕ in atTop, (r : ℝ≥0∞) < velStop Z m p := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := r+1)).bddAbove_image
    ((hZc p).norm.continuousOn)
  obtain ⟨m,hm⟩ := exists_nat_gt B
  filter_upwards [eventually_ge_atTop m] with n hn
  have hle : ((r+1 : ℝ≥0) : ℝ≥0∞) ≤ velStop Z n p := by
    refine le_iInf fun s => le_iInf fun hs => ?_
    by_contra! h
    obtain ⟨i,hi⟩ := hs
    have hsn : s ≤ r+1 := (ENNReal.coe_lt_coe.mp h).le
    have hb := hB (Set.mem_image_of_mem _ (show s ∈ Icc (0:ℝ≥0) (r+1) from ⟨zero_le,hsn⟩))
    have hv : ‖(Z s p i).2‖ ≤ ‖Z s p‖ := (norm_snd_le _).trans (norm_le_pi_norm _ _)
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right r zero_lt_one)).trans_le hle

open Classical in
/-- The localised regular process, with the live drift made zero after a velocity stop. -/
theorem velStop_system (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ)
    {ν : Measure U} [IsFiniteMeasure ν] {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {z0 : U → Config N} {Z : ℝ≥0 → Samp U N → Config N}
    (hZ : IsRegProcess (regKernel I ρ) z0 I.σ ν W Z) (m : ℕ) :
    ∃ C, StoppedSys (k := N) (N := N) (le_refl N) I.σ ν W (velStop Z m)
      (fun t p => Z (stopT (velStop Z m p) t) p)
      (fun t p i => if (t : ℝ≥0∞) < velStop Z m p then forceReg I N ρ (Z t p) i else 0)
      C m := by
  obtain ⟨C,hC⟩ := stoppedSys_of_regProcess_no_sep I (regKernel_isRegKernel I hρ) hW hZ
    (le_refl N) (velStop Z m) (velStop_isStopTime Z hZ.cont hZ.adapted m)
    m (Nat.cast_nonneg _) (velStop_bound Z m)
  exact ⟨C,by simpa only [Fin.castLE_rfl,id_eq,forceKt_regKernel] using hC⟩

end VPFPChaos

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Set Metric Topology Dynkin
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U] {N : ℕ}

open Classical in
/-- The full, unstopped killed Dynkin identity on arbitrary finite initial laws,
obtained by removing velocity localisation while using compactly supported test
derivatives to dominate the generator uniformly. -/
theorem regProcess_killed (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ)
    {ν : Measure U} [IsFiniteMeasure ν] {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {z0 : U → Config N} {Z : ℝ≥0 → Samp U N → Config N}
    (hZ : IsRegProcess (regKernel I ρ) z0 I.σ ν W Z)
    {c : Config N → ℝ} (hc : Measurable c) {B : ℝ} (hc0 : ∀ z, 0 ≤ c z)
    (hcB : ∀ z, c z ≤ B) {χ : Config N → ℝ} (hχ : IsSmoothTest I.geom N χ) (r : ℝ≥0) :
    (∫ p, Real.exp (-stateClock (fun _ => ⊤) Z c r p) * χ (Z r p) ∂(Pr ν W))
      - (∫ p : Samp U N, χ (z0 p.1) ∂(Pr ν W)) =
    ∫ p, (∫ s in (0 : ℝ)..(r : ℝ),
      Real.exp (-stateClock (fun _ => ⊤) Z c s.toNNReal p) *
        (genReg I N ρ χ (Z s.toNNReal p) - c (Z s.toNNReal p) * χ (Z s.toNNReal p))) ∂(Pr ν W) := by
  haveI := hW.isProbabilityMeasure
  obtain ⟨K,hK⟩ := smoothTest_isC3b hχ
  obtain ⟨D,hD⟩ := genReg_bounded I hρ hχ
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK.bound0 0)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hB0 := (hc0 0).trans (hcB 0)
  let ζ := velStop Z
  let A (m : ℕ) := stateClock (ζ m) Z c
  let Zm (m : ℕ) (s : ℝ≥0) (p : Samp U N) := Z (stopT (ζ m p) s) p
  let bm (m : ℕ) (s : ℝ≥0) (p : Samp U N) (i : Fin N) :=
    if (s : ℝ≥0∞) < ζ m p then forceReg I N ρ (Z s p) i else 0
  have hS (m : ℕ) : ∃ C, StoppedSys (le_refl N) I.σ ν W (ζ m) (Zm m) (bm m) C m :=
    velStop_system I hρ hW hZ m
  choose C hC using hS
  have hrate (m : ℕ) : KillRate (ζ m) (fun s p => c (Z s p)) B (A m) :=
    killRate_state (ζ m) (velStop_isStopTime Z hZ.cont hZ.adapted m) Z
      hZ.cont hZ.adapted hc hc0 hcB
  let Lm (m : ℕ) (p : Samp U N) := Real.exp (-A m r p) * χ (Zm m r p)
  let Jm (m : ℕ) (s : ℝ) (p : Samp U N) :=
    if live (ζ m p) s then Real.exp (-A m s.toNNReal p) *
      (genK I.σ χ (Zm m s.toNNReal p) (bm m s.toNNReal p) -
        c (Z s.toNNReal p) * χ (Zm m s.toNNReal p)) else 0
  let Rm (m : ℕ) (p : Samp U N) := ∫ s in (0 : ℝ)..(r : ℝ), Jm m s p
  let L (p : Samp U N) := Real.exp (-stateClock (fun _ => ⊤) Z c r p) * χ (Z r p)
  let R (p : Samp U N) := ∫ s in (0 : ℝ)..(r : ℝ),
    Real.exp (-stateClock (fun _ => ⊤) Z c s.toNNReal p) *
      (genReg I N ρ χ (Z s.toNNReal p) - c (Z s.toNNReal p) * χ (Z s.toNNReal p))
  have hid (m : ℕ) : (∫ p, Lm m p ∂(Pr ν W)) -
      (∫ p : Samp U N, χ (z0 p.1) ∂(Pr ν W)) = ∫ p, Rm m p ∂(Pr ν W) := by
    have h := dynkin_killed hW (hC m) I.σ_pos.le (hrate m) hK (s := 0) (t := r)
      zero_le (G := fun _ => 1) measurable_const (B := 1) (fun _ => by norm_num)
    have hZero (p : Samp U N) : A m 0 p = 0 := by simp [A,stateClock]
    have hIni (p : Samp U N) : Zm m 0 p = z0 p.1 := by
      simp only [Zm,stopT_zero']; exact hZ.start p
    simp only [one_mul,NNReal.coe_zero,hZero,neg_zero,Real.exp_zero,hIni] at h
    exact h
  have hLm (m : ℕ) : Measurable (Lm m) :=
    (measurable_expA_path (hrate m) r).mul (measurable_psi_path (hC m) hK r)
  have hJm (m : ℕ) : Measurable (fun q : ℝ × Samp U N => Jm m q.1 q.2) := by
    have hcm : Measurable (fun q : ℝ × Samp U N => c (Z q.1.toNNReal q.2)) :=
      measurable_jointC (hrate m)
    have hψm := measurable_jointZ (hC m)
    exact Measurable.ite (measurableSet_jointLive (hC m))
      ((Real.measurable_exp.comp (measurable_jointA (hrate m)).neg).mul
        ((measurable_jointGen (hC m) hK).sub
          (hcm.mul (hχ.1.continuous.measurable.comp hψm)))) measurable_const
  have hRm (m : ℕ) : Measurable (Rm m) :=
    measurable_intervalIntegral_path (hJm m) r.2
  have hLb (m : ℕ) (p : Samp U N) : ‖Lm m p‖ ≤ K := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hK.bound0 _) (Real.exp_nonneg _)).trans
      (by simpa using mul_le_mul_of_nonneg_right (expA_bounds (hrate m) r p).2 hK0)
  have hJb (m : ℕ) (s : ℝ) (p : Samp U N) : ‖Jm m s p‖ ≤ D + B*K := by
    rw [Real.norm_eq_abs]
    unfold Jm
    split_ifs with hs
    · have hs' : (s.toNNReal : ℝ≥0∞) < ζ m p := hs
      have hZm : Zm m s.toNNReal p = Z s.toNNReal p := by
        simp only [Zm,stopT_of_lt' hs']
      have hbm : bm m s.toNNReal p = forceReg I N ρ (Z s.toNNReal p) := by
        funext i; simp [bm,hs']
      rw [hZm,hbm,← genReg,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
      have hh : |genReg I N ρ χ (Z s.toNNReal p) - c (Z s.toNNReal p) * χ (Z s.toNNReal p)| ≤ D+B*K := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul,abs_of_nonneg (hc0 _)]
        exact add_le_add (hD _) (mul_le_mul (hcB _) (hK.bound0 _) (abs_nonneg _) hB0)
      exact (mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _)).trans
        (by simpa using (mul_le_mul_of_nonneg_right (expA_bounds (hrate m) s.toNNReal p).2
          (show 0 ≤ D+B*K by positivity)))
    · simp; positivity
  have hRb (m : ℕ) (p : Samp U N) : ‖Rm m p‖ ≤ (D+B*K)*(r:ℝ) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (a := (0:ℝ)) (b := (r:ℝ)) (C := D+B*K) (f := fun s => Jm m s p)
      (ae_of_all _ fun s _ => hJb m s p)
    simpa [Rm,abs_of_nonneg r.2] using h
  have hClock (m : ℕ) (p : Samp U N) (hm : (r : ℝ≥0∞) < ζ m p)
      (a : ℝ≥0) (ha : a ≤ r) : A m a p = stateClock (fun _ => ⊤) Z c a p := by
    unfold A stateClock
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu0 : u ∈ Icc (0:ℝ) (a:ℝ) := by simpa only [Set.uIcc_of_le (show (0:ℝ) ≤ (a:ℝ) from a.2)] using hu

    have hu' : u.toNNReal ≤ a := by
      exact NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal u hu0.1]; exact hu0.2)
    have hl : live (ζ m p) u := (ENNReal.coe_le_coe.mpr (hu'.trans ha)).trans_lt hm
    have ht : live ⊤ u := ENNReal.coe_lt_top
    rw [if_pos hl,if_pos ht]
  have hLeq (p : Samp U N) : ∀ᶠ m in atTop, Lm m p = L p := by
    filter_upwards [velStop_eventually Z hZ.cont p r] with m hm
    dsimp only [Lm,L,Zm]
    rw [stopT_of_lt' hm,hClock m p hm r le_rfl]
  have hReq (p : Samp U N) : ∀ᶠ m in atTop, Rm m p = R p := by
    filter_upwards [velStop_eventually Z hZ.cont p r] with m hm
    dsimp only [Rm,R]
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu0 : u ∈ Icc (0:ℝ) (r:ℝ) := by simpa only [Set.uIcc_of_le (show (0:ℝ) ≤ (r:ℝ) from r.2)] using hu

    have hu' : u.toNNReal ≤ r := NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal u hu0.1]; exact hu0.2)
    have hl : live (ζ m p) u := (ENNReal.coe_le_coe.mpr hu').trans_lt hm
    have hl' : (u.toNNReal : ℝ≥0∞) < ζ m p := hl
    simp only [Jm,hl,if_pos,Zm,stopT_of_lt' hl',bm,hl',genReg,
      hClock m p hm _ hu']
  have hL := tendsto_integral_of_dominated_convergence (μ := Pr ν W)
    (F := Lm) (f := L) (fun _ => K) (fun m => (hLm m).aestronglyMeasurable)
    (integrable_const _) (fun m => ae_of_all _ (hLb m))
    (ae_of_all _ fun p => tendsto_const_nhds.congr' ((hLeq p).mono fun _ h => h.symm))
  have hR := tendsto_integral_of_dominated_convergence (μ := Pr ν W)
    (F := Rm) (f := R) (fun _ => (D+B*K)*(r:ℝ)) (fun m => (hRm m).aestronglyMeasurable)
    (integrable_const _) (fun m => ae_of_all _ (hRb m))
    (ae_of_all _ fun p => tendsto_const_nhds.congr' ((hReq p).mono fun _ h => h.symm))
  exact tendsto_nhds_unique ((hL.sub_const _).congr hid) hR

end VPFPChaos

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Set Metric Topology Dynkin
open scoped NNReal ENNReal

variable {N : ℕ}

theorem stateClock_top {U : Type*} [MeasurableSpace U]
    (Z : ℝ≥0 → Samp U N → Config N) (c : Config N → ℝ) (r : ℝ≥0) (p : Samp U N) :
    stateClock (fun _ => ⊤) Z c r p = ∫ s in (0 : ℝ)..(r : ℝ), c (Z s.toNNReal p) := by
  classical
  unfold stateClock
  apply intervalIntegral.integral_congr
  intro s _
  exact if_pos (show live ⊤ s from ENNReal.coe_lt_top)

private theorem genAdj_eq_flip (I : Interaction) (ρ : ℝ) {χ : Config N → ℝ}
    (hχ : IsSmoothTest I.geom N χ) :
    genAdj I N ρ χ = fun z => genReg I N ρ (fun z => χ (flipV z)) (flipV z) :=
  funext fun z => (genAdj_eq_genReg_flip I ρ (hχ.1.of_le (by norm_num)) z).symm

private theorem periodic_sub {G : Geometry} {f g : Config N → ℝ}
    (hf : IsPeriodicConfig G N f) (hg : IsPeriodicConfig G N g) :
    IsPeriodicConfig G N (fun z => f z - g z) :=
  fun z i p hp => by dsimp only; rw [hf z i p hp,hg z i p hp]

/-- Pairings of the forward semigroup equal expectations for the reflected process
with finite initial measure weighted by the datum. -/
theorem Pk_pair_eq_expectation (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (j : ℝ) (hj : 0 ≤ j)
    {η ψ g : Config N → ℝ} (hηm : Measurable η) (hηb : ∃ B, ∀ z, |η z| ≤ B)
    (hη0 : ∀ z, 0 ≤ η z) (hηp : IsPeriodicConfig I.geom N η)
    (hψm : Measurable ψ) (hψb : ∃ B, ∀ z, |ψ z| ≤ B)
    (hψ0 : ∀ z, 0 ≤ ψ z) (hψR : ∃ R : ℝ, ∀ z, (∃ i, R < ‖(z i).2‖) → ψ z = 0)
    (hψp : IsPeriodicConfig I.geom N ψ)
    (hψint : Integrable ψ (volume.restrict (domainConfig I.geom N)))
    (hgm : Measurable g) (hgb : ∃ B, ∀ z, |g z| ≤ B)
    (hgp : IsPeriodicConfig I.geom N g) (r : ℝ≥0) :
    (∫ z in domainConfig I.geom N, Pk I N ρ W j η ψ r z * g z) =
      ∫ p : Samp (Config N) N,
        Real.exp (-stateClock (fun _ => ⊤) (fun s p => Phi I N ρ p.2 s (flipV p.1))
          (fun z => j * η (flipV z)) r p) *
        g (flipV (Phi I N ρ p.2 r (flipV p.1)))
      ∂(Pr ((volume.restrict (domainConfig I.geom N)).withDensity
          (fun z => ENNReal.ofReal (ψ z))) W) := by
  haveI := hW.isProbabilityMeasure
  let μ := volume.restrict (domainConfig I.geom N)
  let ν := μ.withDensity (fun z => ENNReal.ofReal (ψ z))
  haveI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hψint.2
  let Z (s : ℝ≥0) (p : Samp (Config N) N) := Phi I N ρ p.2 s (flipV p.1)
  let c (z : Config N) := j * η (flipV z)
  let f (p : Samp (Config N) N) := Real.exp (-stateClock (fun _ => ⊤) Z c r p) *
    g (flipV (Z r p))
  obtain ⟨B,hB⟩ := hηb
  obtain ⟨D,hD⟩ := hgb
  have hZ : IsRegProcess (regKernel I ρ) flipV I.σ ν W Z :=
    isRegProcess_regSol I (regKernel_isRegKernel I hρ) hW flipV flipV_continuous.measurable
  have hstop : IsStopTime (fun _ : Samp (Config N) N => ⊤) := by
    intro t
    have he : {p : Samp (Config N) N | (⊤ : ℝ≥0∞) ≤ t} = ∅ := by
      ext p; simp
    rw [he]; exact @MeasurableSet.empty _ (filt t)
  have hrate : KillRate (fun _ => ⊤) (fun s p => c (Z s p)) (j*B)
      (stateClock (fun _ => ⊤) Z c) :=
    killRate_state _ hstop Z hZ.cont hZ.adapted
      (measurable_const.mul (hηm.comp flipV_continuous.measurable))
      (fun _ => mul_nonneg hj (hη0 _)) (fun _ => mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hB _)) hj)
  have hfm : Measurable f :=
    (measurable_expA_path hrate r).mul (hgm.comp (flipV_continuous.measurable.comp
      ((hZ.adapted r).mono (filt_le r) le_rfl)))
  have hfI : Integrable f (Pr ν W) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable D (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    unfold f
    rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hD _) (Real.exp_nonneg _)).trans
      (by simpa using (mul_le_mul_of_nonneg_right (expA_bounds hrate r p).2
        ((abs_nonneg _).trans (hD 0))))
  change _ = (∫ p, f p ∂(Pr ν W))
  rw [duality I hρ W hW j η ψ g hηm ⟨B,hB⟩ hηp hψm hψb hψR hψp hψint hgm ⟨D,hD⟩ hgp r]
  rw [integral_prod f hfI]
  rw [integral_withDensity_eq_integral_toReal_smul hψm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [ENNReal.toReal_ofReal (hψ0 y)]
  change ψ y * Pk I N ρ W j (fun z => η (flipV z)) (fun z => g (flipV z)) r (flipV y) =
    ψ y * (∫ w, f (y,w) ∂(Measure.pi fun _ : Fin N => W))
  congr 1
  unfold Pk
  apply integral_congr_ae
  filter_upwards [] with w
  unfold f
  rw [stateClock_top]
  simp only [c,Z,intervalIntegral.integral_const_mul]
  ring

end VPFPChaos

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Set Metric Topology Dynkin
open scoped NNReal ENNReal

variable {N : ℕ}

private theorem Pk_pair_nonneg_regular (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (j : ℝ) (hj : 0 ≤ j)
    {η ψ g : Config N → ℝ} (hηm : Measurable η) (hηb : ∃ B, ∀ z, |η z| ≤ B)
    (hη0 : ∀ z, 0 ≤ η z) (hηp : IsPeriodicConfig I.geom N η)
    (hψm : Measurable ψ) (hψb : ∃ B, ∀ z, |ψ z| ≤ B)
    (hψ0 : ∀ z, 0 ≤ ψ z) (hψR : ∃ R : ℝ, ∀ z, (∃ i, R < ‖(z i).2‖) → ψ z = 0)
    (hψp : IsPeriodicConfig I.geom N ψ)
    (hψint : Integrable ψ (volume.restrict (domainConfig I.geom N)))
    (hgm : Measurable g) (hgb : ∃ B, ∀ z, |g z| ≤ B)
    (hgp : IsPeriodicConfig I.geom N g) :
    Measurable (fun a : ℝ => ∫ z in domainConfig I.geom N, Pk I N ρ W j η ψ a.toNNReal z * g z) ∧
    ∃ B, ∀ a : ℝ, |∫ z in domainConfig I.geom N, Pk I N ρ W j η ψ a.toNNReal z * g z| ≤ B := by
  haveI := hW.isProbabilityMeasure
  let μ := volume.restrict (domainConfig I.geom N)
  let ν := μ.withDensity (fun z => ENNReal.ofReal (ψ z))
  haveI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hψint.2
  let Z (s : ℝ≥0) (p : Samp (Config N) N) := Phi I N ρ p.2 s (flipV p.1)
  let c (z : Config N) := j * η (flipV z)
  let E (a : ℝ) (p : Samp (Config N) N) :=
    Real.exp (-stateClock (fun _ => ⊤) Z c a.toNNReal p) * g (flipV (Z a.toNNReal p))
  obtain ⟨B,hB⟩ := hηb
  obtain ⟨D,hD⟩ := hgb
  have hZ : IsRegProcess (regKernel I ρ) flipV I.σ ν W Z :=
    isRegProcess_regSol I (regKernel_isRegKernel I hρ) hW flipV flipV_continuous.measurable
  have hstop : IsStopTime (fun _ : Samp (Config N) N => ⊤) := by
    intro t
    have he : {p : Samp (Config N) N | (⊤ : ℝ≥0∞) ≤ t} = ∅ := by ext p; simp
    rw [he]; exact @MeasurableSet.empty _ (filt t)
  have hrate : KillRate (fun _ => ⊤) (fun s p => c (Z s p)) (j*B)
      (stateClock (fun _ => ⊤) Z c) :=
    killRate_state _ hstop Z hZ.cont hZ.adapted
      (measurable_const.mul (hηm.comp flipV_continuous.measurable))
      (fun _ => mul_nonneg hj (hη0 _)) (fun _ => mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hB _)) hj)
  have hZj : Measurable (fun q : ℝ × Samp (Config N) N => Z q.1.toNNReal q.2) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun p => (hZ.cont p).comp continuous_real_toNNReal)
      (fun a => (hZ.adapted a.toNNReal).mono (filt_le _) le_rfl)
  have hEm : Measurable (Function.uncurry E) :=
    (Real.measurable_exp.comp (measurable_jointA hrate).neg).mul
      (hgm.comp (flipV_continuous.measurable.comp hZj))
  have he (a : ℝ) : (∫ z in domainConfig I.geom N, Pk I N ρ W j η ψ a.toNNReal z * g z)
      = ∫ p, E a p ∂(Pr ν W) :=
    Pk_pair_eq_expectation I hρ W hW j hj hηm ⟨B,hB⟩ hη0 hηp hψm hψb hψ0 hψR
      hψp hψint hgm ⟨D,hD⟩ hgp a.toNNReal
  refine ⟨?_,D*(Pr (N := N) ν W).real univ,fun a => ?_⟩
  · simp_rw [he]
    exact hEm.stronglyMeasurable.integral_prod_right.measurable
  · rw [he,← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const ?_
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]
      unfold E
      rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (hD _) (Real.exp_nonneg _)).trans
        (by simpa using (mul_le_mul_of_nonneg_right (expA_bounds hrate a.toNNReal p).2
          ((abs_nonneg _).trans (hD 0))))

/-- F4 with nonnegative killing; the signed case is obtained with an integrating factor. -/
theorem Pk_weak_nonneg (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (j : ℝ) (hj : 0 ≤ j)
    (η ψ χ : Config N → ℝ)
    (hηm : Measurable η) (hηb : ∃ B, ∀ z, |η z| ≤ B) (hη0 : ∀ z, 0 ≤ η z)
    (hηp : IsPeriodicConfig I.geom N η) (hψm : Measurable ψ) (hψb : ∃ B, ∀ z, |ψ z| ≤ B)
    (hψ0 : ∀ z, 0 ≤ ψ z) (hψR : ∃ R : ℝ, ∀ z, (∃ i, R < ‖(z i).2‖) → ψ z = 0)
    (hψp : IsPeriodicConfig I.geom N ψ)
    (hψint : Integrable ψ (volume.restrict (domainConfig I.geom N)))
    (hχ : IsSmoothTest I.geom N χ) (r : ℝ≥0) :
    (∫ z in domainConfig I.geom N, Pk I N ρ W j η ψ r z * χ z) -
      ∫ z in domainConfig I.geom N, ψ z * χ z =
    ∫ a in (0 : ℝ)..(r : ℝ), ∫ z in domainConfig I.geom N,
      Pk I N ρ W j η ψ a.toNNReal z * (genAdj I N ρ χ z - j * η z * χ z) := by
  haveI := hW.isProbabilityMeasure
  let μ := volume.restrict (domainConfig I.geom N)
  let ν := μ.withDensity (fun z => ENNReal.ofReal (ψ z))
  haveI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hψint.2
  let Z (s : ℝ≥0) (p : Samp (Config N) N) := Phi I N ρ p.2 s (flipV p.1)
  let c (z : Config N) := j * η (flipV z)
  let χR (z : Config N) := χ (flipV z)
  let g (z : Config N) := genAdj I N ρ χ z - j * η z * χ z
  obtain ⟨B,hB⟩ := hηb
  obtain ⟨K,hK⟩ := smoothTest_isC3b hχ
  obtain ⟨D,hD⟩ := genReg_bounded I hρ (flip_smoothTest hχ)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK.bound0 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hc : Measurable c := measurable_const.mul (hηm.comp flipV_continuous.measurable)
  have hc0 (z : Config N) : 0 ≤ c z := mul_nonneg hj (hη0 _)
  have hcB (z : Config N) : c z ≤ j*B := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hB _)) hj
  have hZ : IsRegProcess (regKernel I ρ) flipV I.σ ν W Z :=
    isRegProcess_regSol I (regKernel_isRegKernel I hρ) hW flipV flipV_continuous.measurable
  have hd := regProcess_killed I hρ hW hZ hc hc0 hcB (flip_smoothTest hχ) r
  have hstop : IsStopTime (fun _ : Samp (Config N) N => ⊤) := by
    intro t
    have he : {p : Samp (Config N) N | (⊤ : ℝ≥0∞) ≤ t} = ∅ := by ext p; simp
    rw [he]; exact @MeasurableSet.empty _ (filt t)
  have hrate := killRate_state _ hstop Z hZ.cont hZ.adapted hc hc0 hcB
  have hZj : Measurable (fun q : ℝ × Samp (Config N) N => Z q.1.toNNReal q.2) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun p => (hZ.cont p).comp continuous_real_toNNReal)
      (fun a => (hZ.adapted a.toNNReal).mono (filt_le _) le_rfl)
  have hgm : Measurable g := by
    unfold g
    rw [genAdj_eq_flip I ρ hχ]
    exact ((genReg_continuous I hρ (flip_smoothTest hχ)).measurable.comp
      flipV_continuous.measurable).sub ((measurable_const.mul hηm).mul hχ.1.continuous.measurable)
  have hgb (z : Config N) : |g z| ≤ D+j*B*K := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [genAdj_eq_flip I ρ hχ]; exact hD _
    · rw [abs_mul,abs_mul,abs_of_nonneg hj]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hB _) hj) (hK.bound0 _)
        (abs_nonneg _) (mul_nonneg hj hB0)
  have hgp : IsPeriodicConfig I.geom N g := by
    unfold g
    rw [genAdj_eq_flip I ρ hχ]
    refine periodic_sub (periodic_comp_flipV (genReg_periodic I hρ (flip_smoothTest hχ))) ?_
    intro z i p hp
    dsimp only
    rw [hηp z i p hp,hχ.2.1 z i p hp]
  let E (a : ℝ) (p : Samp (Config N) N) :=
    Real.exp (-stateClock (fun _ => ⊤) Z c a.toNNReal p) * g (flipV (Z a.toNNReal p))
  have hEm : Measurable (Function.uncurry E) :=
    (Real.measurable_exp.comp (measurable_jointA hrate).neg).mul
      (hgm.comp (flipV_continuous.measurable.comp hZj))
  have hEint : Integrable (Function.uncurry E)
      ((volume.restrict (Ioc (0:ℝ) (r:ℝ))).prod (Pr ν W)) := by
    refine Integrable.of_bound hEm.aestronglyMeasurable (D+j*B*K) (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs]
    unfold Function.uncurry E
    rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hgb _) (Real.exp_nonneg _)).trans
      (by simpa using (mul_le_mul_of_nonneg_right (expA_bounds hrate q.1.toNNReal q.2).2
        (show 0 ≤ D+j*B*K by positivity)))
  have hEq (a : ℝ) : (∫ z in domainConfig I.geom N, Pk I N ρ W j η ψ a.toNNReal z * g z) =
      ∫ p, E a p ∂(Pr ν W) :=
    Pk_pair_eq_expectation I hρ W hW j hj hηm ⟨B,hB⟩ hη0 hηp hψm hψb hψ0
      hψR hψp hψint hgm ⟨_,hgb⟩ hgp a.toNNReal
  have hIni : (∫ p : Samp (Config N) N, χR (flipV p.1) ∂(Pr ν W)) =
      ∫ z in domainConfig I.geom N, ψ z * χ z := by
    have he (p : Samp (Config N) N) : χR (flipV p.1) = χ p.1 := by simp [χR,flipV_flipV]
    simp_rw [he]
    have hInt : Integrable (fun p : Samp (Config N) N => χ p.1) (Pr ν W) :=
      Integrable.of_bound (hχ.1.continuous.measurable.comp measurable_fst).aestronglyMeasurable K
        (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hK.bound0 _)
    rw [integral_prod _ hInt]
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    exact integral_withDensity_eq_integral_toReal_smul hψm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) χ |>.trans
        (integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [ENNReal.toReal_ofReal (hψ0 z),smul_eq_mul]))
  rw [Pk_pair_eq_expectation I hρ W hW j hj hηm ⟨B,hB⟩ hη0 hηp hψm hψb
    hψ0 hψR hψp hψint hχ.1.continuous.measurable ⟨K,hK.bound0⟩ hχ.2.1 r]
  change (∫ p, Real.exp (-stateClock (fun _ => ⊤) Z c r p) * χR (Z r p) ∂(Pr ν W)) - _ = _
  rw [← hIni,hd]
  change _ = ∫ a in (0:ℝ)..(r:ℝ), ∫ z in domainConfig I.geom N, Pk I N ρ W j η ψ a.toNNReal z * g z
  have eR : (∫ a in (0:ℝ)..(r:ℝ), ∫ z in domainConfig I.geom N,
      Pk I N ρ W j η ψ a.toNNReal z * g z) =
      ∫ a in Ioc (0:ℝ) (r:ℝ), ∫ p, E a p ∂(Pr ν W) := by
    rw [← intervalIntegral.integral_of_le (show (0:ℝ) ≤ (r:ℝ) from r.2)]
    exact intervalIntegral.integral_congr fun a _ => hEq a
  rw [eR,integral_integral_swap hEint]
  simp_rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ (r:ℝ) from r.2)]
  apply integral_congr_ae
  filter_upwards [] with p
  apply integral_congr_ae
  filter_upwards [] with a
  unfold E g c
  rw [genAdj_eq_flip I ρ hχ]
  simp only [flipV_flipV]

end VPFPChaos

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Set Metric Topology Dynkin
open scoped NNReal ENNReal

variable {N : ℕ}

/-- Absolute integrability of the killed semigroup for a nonnegative rate. -/
theorem Pk_integrable_nonneg (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (j : ℝ) (hj : 0 ≤ j)
    {η ψ : Config N → ℝ} (hηm : Measurable η) (hηb : ∃ B, ∀ z, |η z| ≤ B)
    (hη0 : ∀ z, 0 ≤ η z) (hψm : Measurable ψ)
    (hψb : ∃ B, ∀ z, |ψ z| ≤ B)
    (hψR : ∃ R : ℝ, ∀ z, (∃ i, R < ‖(z i).2‖) → ψ z = 0)
    (hψp : IsPeriodicConfig I.geom N ψ)
    (hψint : Integrable ψ (volume.restrict (domainConfig I.geom N))) (r : ℝ≥0) :
    Integrable (Pk I N ρ W j η ψ r) (volume.restrict (domainConfig I.geom N)) := by
  let μ := Measure.pi fun _ : Fin N => W
  let ν := volume.restrict (domainConfig I.geom N)
  haveI : SigmaFinite (volume : Measure (Config N)) := by
    unfold Config
    exact Measure.pi.sigmaFinite _
  haveI : SigmaFinite ν := by dsimp [ν]; infer_instance
  haveI : IsProbabilityMeasure μ := wienerPi_isProbabilityMeasure hW N
  obtain ⟨B,hB⟩ := hηb
  obtain ⟨P,hP⟩ := hψb
  obtain ⟨R,hR⟩ := hψR
  let f (w : ForwardPaths N) (z : Config N) :=
    ψ (Phi I N ρ w r z) * Real.exp (-(j * ∫ a in (0:ℝ)..(r:ℝ), η (Phi I N ρ w a.toNNReal z)))
  have hfm : Measurable (Function.uncurry f) :=
    Pk_weight_measurable I hρ j hηm hψm r
  have hfbound (w : ForwardPaths N) (z : Config N) : ‖f w z‖ ≤ ‖ψ (Phi I N ρ w r z)‖ := by
    have hc0 : 0 ≤ ∫ a in (0:ℝ)..(r:ℝ), η (Phi I N ρ w a.toNNReal z) :=
      intervalIntegral.integral_nonneg r.2 (fun _ _ => hη0 _)
    unfold f
    rw [norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_nonneg (Real.exp_nonneg _)]
    simpa using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hj hc0))) (norm_nonneg (ψ (Phi I N ρ w r z)))
  have hfrow (w : ForwardPaths N) : Integrable (f w) ν :=
    (Phi_cell_integrable I hρ w r hψm ⟨P,hP⟩ ⟨R,hR⟩ hψint).norm.mono'
      (hfm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (hfbound w))
  have hfint : Integrable (Function.uncurry f) (μ.prod ν) := by
    apply (integrable_prod_iff hfm.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall hfrow,?_⟩
    apply (integrable_const (∫ z, ‖ψ z‖ ∂ν)).mono'
      hfm.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable
    filter_upwards [] with w
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ ≤ ∫ z, ‖ψ (Phi I N ρ w r z)‖ ∂ν :=
        integral_mono (hfrow w).norm (Phi_cell_integrable I hρ w r hψm ⟨P,hP⟩ ⟨R,hR⟩ hψint).norm
          (hfbound w)
      _ = _ := Phi_cell_invariant I hρ w r (fun z => ‖ψ z‖) hψm.norm
        (fun z i p hp => by dsimp only; rw [hψp z i p hp])
        ⟨P,fun z => by simpa [Real.norm_eq_abs,abs_abs] using hP z⟩
        ⟨R,fun z h => by rw [hR z h,norm_zero]⟩ hψint.norm
  exact hfint.integral_prod_right

/-- A constant added to the killing rate produces the deterministic exponential
factor, including for signed measurable rates. -/
theorem Pk_shift (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ)
    (W : Measure C(ℝ≥0, Pos)) (j B : ℝ) {η ψ : Config N → ℝ}
    (hηm : Measurable η) (hηb : ∃ C, ∀ z, |η z| ≤ C) (r : ℝ≥0) (z : Config N) :
    Pk I N ρ W j η ψ r z =
      Real.exp (j*B*r) * Pk I N ρ W j (fun z => η z+B) ψ r z := by
  obtain ⟨C,hC⟩ := hηb
  rw [Pk,Pk,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with w
  have hm : Measurable (fun a : ℝ => η (Phi I N ρ w a.toNNReal z)) :=
    hηm.comp ((Phi_measurable_joint I (N := N) hρ).comp (measurable_id.prodMk (measurable_const (a := (w,z)))))
  have hi : IntervalIntegrable (fun a : ℝ => η (Phi I N ρ w a.toNNReal z)) volume 0 r :=
    IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := C)) hm.aestronglyMeasurable
      (ae_of_all _ fun a => by simpa [Real.norm_eq_abs] using hC (Phi I N ρ w a.toNNReal z))
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul]
  rw [mul_left_comm (Real.exp (j * B * (r:ℝ))) (ψ (Phi I N ρ w r z)), ← Real.exp_add]
  congr 2
  ring

end VPFPChaos

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Set Metric Topology Dynkin
open scoped NNReal ENNReal

variable {N : ℕ}

/-- Integrating factor for a merely integrable right-hand side (no differentiability of the
measurable killing rate is required). -/
private theorem exp_mul_primitive {r b F0 : ℝ} (hr : 0 ≤ r) {H F : ℝ → ℝ}
    (hH : IntervalIntegrable H volume 0 r)
    (hF : ∀ a ∈ Icc (0:ℝ) r, F a = F0 + ∫ s in (0:ℝ)..a, H s) :
    Real.exp (b*r) * F r - F0 =
      ∫ a in (0:ℝ)..r, Real.exp (b*a) * (H a + b*F a) := by
  let G (a : ℝ) := F0 + ∫ s in (0:ℝ)..a, H s
  let e (a : ℝ) := Real.exp (b*a)
  have hzero : (0:ℝ) ∈ uIcc 0 r := by rw [uIcc_of_le hr]; exact ⟨le_rfl,hr⟩
  have hGac : AbsolutelyContinuousOnInterval G 0 r :=
    ((contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => F0)).contDiffOn.absolutelyContinuousOnInterval).add
      (hH.absolutelyContinuousOnInterval_intervalIntegral hzero)
  have heac : AbsolutelyContinuousOnInterval e 0 r :=
    (show ContDiff ℝ 1 e from by unfold e; fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have heder (a : ℝ) : HasDerivAt e (b*e a) a := by
    have h := ((hasDerivAt_id a).const_mul b).exp
    convert h using 1 <;> simp [e,mul_comm]
  have hp := heac.integral_deriv_mul_eq_sub hGac
  have hh : (∫ a in (0:ℝ)..r, deriv e a * G a + e a * deriv G a) =
      ∫ a in (0:ℝ)..r, Real.exp (b*a) * (H a + b*F a) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hH.ae_hasDerivAt_integral] with a ha hmem
    have hin := uIoc_subset_uIcc hmem
    have hGder : HasDerivAt G (H a) a := by
      simpa [G] using (ha hin 0 hzero).const_add F0
    have hF' := hF a (by simpa [uIcc_of_le hr] using hin)
    rw [(heder a).deriv,hGder.deriv,hF']
    dsimp only [e,G]
    ring
  rw [hh] at hp
  rw [hF r ⟨hr,le_rfl⟩]
  simpa [e,G] using hp.symm

/-- F4. The weak backward equation of the killed semigroup, for arbitrary bounded
measurable periodic rates, including signed rates. -/
theorem Pk_weak (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (j : ℝ) (hj : 0 ≤ j)
    (η ψ χ : Config N → ℝ)
    (hηm : Measurable η) (hηb : ∃ B, ∀ z, |η z| ≤ B)
    (hηp : IsPeriodicConfig I.geom N η) (hψm : Measurable ψ) (hψb : ∃ B, ∀ z, |ψ z| ≤ B)
    (hψ0 : ∀ z, 0 ≤ ψ z) (hψR : ∃ R : ℝ, ∀ z, (∃ i, R < ‖(z i).2‖) → ψ z = 0)
    (hψp : IsPeriodicConfig I.geom N ψ)
    (hψint : Integrable ψ (volume.restrict (domainConfig I.geom N)))
    (hχ : IsSmoothTest I.geom N χ) (r : ℝ≥0) :
    (∫ z in domainConfig I.geom N, Pk I N ρ W j η ψ r z * χ z) -
      ∫ z in domainConfig I.geom N, ψ z * χ z =
    ∫ a in (0 : ℝ)..(r : ℝ), ∫ z in domainConfig I.geom N,
      Pk I N ρ W j η ψ a.toNNReal z * (genAdj I N ρ χ z - j * η z * χ z) := by
  obtain ⟨B,hB⟩ := hηb
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0:Config N))
  let η' (z : Config N) := η z+B
  have hη'0 (z : Config N) : 0 ≤ η' z := by have h := neg_abs_le (η z); dsimp [η']; linarith [hB z]
  have hη'm : Measurable η' := hηm.add measurable_const
  have hη'b (z : Config N) : |η' z| ≤ 2*B := by
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hB0]; linarith [hB z])
  have hη'p : IsPeriodicConfig I.geom N η' := fun z i p hp => by simp only [η',hηp z i p hp]
  let g (z : Config N) := genAdj I N ρ χ z - j*η' z*χ z
  let F0 := ∫ z in domainConfig I.geom N, ψ z * χ z
  let F (a : ℝ) := ∫ z in domainConfig I.geom N, Pk I N ρ W j η' ψ a.toNNReal z * χ z
  let H (a : ℝ) := ∫ z in domainConfig I.geom N, Pk I N ρ W j η' ψ a.toNNReal z * g z
  have hweak (a : ℝ) (ha : a ∈ Icc (0:ℝ) (r:ℝ)) : F a = F0 + ∫ s in (0:ℝ)..a, H s := by
    have h := Pk_weak_nonneg I hρ W hW j hj η' ψ χ hη'm ⟨_,hη'b⟩ hη'0 hη'p
      hψm hψb hψ0 hψR hψp hψint hχ a.toNNReal
    have he : ((a.toNNReal : ℝ≥0) : ℝ) = a := Real.coe_toNNReal a ha.1
    rw [he] at h
    dsimp only [F,F0,H,g]
    linarith
  obtain ⟨K,hK⟩ := smoothTest_isC3b hχ
  obtain ⟨D,hD⟩ := genReg_bounded I hρ (flip_smoothTest hχ)
  have hgm : Measurable g := by
    unfold g
    rw [genAdj_eq_flip I ρ hχ]
    exact ((genReg_continuous I hρ (flip_smoothTest hχ)).measurable.comp
      flipV_continuous.measurable).sub ((measurable_const.mul hη'm).mul hχ.1.continuous.measurable)
  have hgb (z : Config N) : |g z| ≤ D+j*(2*B)*K := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [genAdj_eq_flip I ρ hχ]; exact hD _
    · rw [abs_mul,abs_mul,abs_of_nonneg hj]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hη'b _) hj) (hK.bound0 _)
        (abs_nonneg _) (mul_nonneg hj (by positivity))
  have hgp : IsPeriodicConfig I.geom N g := by
    unfold g
    rw [genAdj_eq_flip I ρ hχ]
    refine periodic_sub (periodic_comp_flipV (genReg_periodic I hρ (flip_smoothTest hχ))) ?_
    intro z i p hp
    dsimp only
    rw [hη'p z i p hp,hχ.2.1 z i p hp]
  obtain ⟨hHm,M,hHM⟩ := Pk_pair_nonneg_regular I hρ W hW j hj hη'm ⟨_,hη'b⟩ hη'0 hη'p
    hψm hψb hψ0 hψR hψp hψint hgm ⟨_,hgb⟩ hgp
  have hHint : IntervalIntegrable H volume 0 r :=
    IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M)) hHm.aestronglyMeasurable
      (ae_of_all _ fun a => by simpa only [H, Real.norm_eq_abs] using hHM a)
  have hIF := exp_mul_primitive (b := j*B) (F0 := F0) (F := F)
    (show (0:ℝ) ≤ (r:ℝ) from r.2) hHint hweak
  have hPr (a : ℝ≥0) : Integrable (Pk I N ρ W j η' ψ a) (volume.restrict (domainConfig I.geom N)) :=
    Pk_integrable_nonneg I hρ W hW j hj hη'm ⟨_,hη'b⟩ hη'0 hψm hψb hψR hψp hψint a
  have hiχ (a : ℝ≥0) : Integrable (fun z => Pk I N ρ W j η' ψ a z * χ z)
      (volume.restrict (domainConfig I.geom N)) :=
    (hPr a).mul_bdd hχ.1.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hK.bound0 z)
  have hig (a : ℝ≥0) : Integrable (fun z => Pk I N ρ W j η' ψ a z * g z)
      (volume.restrict (domainConfig I.geom N)) :=
    (hPr a).mul_bdd hgm.aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hgb z)
  have hleft : (∫ z in domainConfig I.geom N, Pk I N ρ W j η ψ r z * χ z) =
      Real.exp (j*B*r) * F (r:ℝ) := by
    unfold F
    simp only [Real.toNNReal_coe]
    simp_rw [Pk_shift I hρ W j B hηm ⟨B,hB⟩ r, mul_assoc, integral_const_mul]
    rfl
  rw [hleft]
  change Real.exp (j*B*r) * F (r:ℝ) - F0 = _
  rw [hIF]
  apply intervalIntegral.integral_congr
  intro a ha
  have ha' : a ∈ Icc (0:ℝ) (r:ℝ) := by
    simpa only [Set.uIcc_of_le (show (0:ℝ) ≤ (r:ℝ) from r.2)] using ha
  have hcoe : ((a.toNNReal : ℝ≥0) : ℝ) = a := Real.coe_toNNReal _ ha'.1
  have hp (z : Config N) : Pk I N ρ W j η ψ a.toNNReal z =
      Real.exp (j*B*a) * Pk I N ρ W j η' ψ a.toNNReal z := by
    rw [Pk_shift I hρ W j B hηm ⟨B,hB⟩,hcoe]
  have he : (∫ z in domainConfig I.geom N,
      Pk I N ρ W j η ψ a.toNNReal z * (genAdj I N ρ χ z - j*η z*χ z)) =
      Real.exp (j*B*a) * (∫ z in domainConfig I.geom N,
        Pk I N ρ W j η' ψ a.toNNReal z * (genAdj I N ρ χ z - j*η z*χ z)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    rw [hp z,mul_assoc]
  dsimp only
  rw [he]
  congr 1
  unfold H F
  rw [← integral_const_mul,← integral_add (hig _) ((hiχ _).const_mul (j*B))]
  apply integral_congr_ae
  filter_upwards [] with z
  dsimp only [g,η']
  ring

end VPFPChaos
