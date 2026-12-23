module

public import VPFPChaos.Stops.Defs
import VPFPChaos.Hierarchy.FluxGeom
import VPFPChaos.Hierarchy.WeightReg
import VPFPChaos.Hierarchy.WeakTop
public import VPFPChaos.Setting.SecondaryStatements
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Repulsive non-explosion: energy localization and the stopped Dynkin formula. -/

@[expose] public section

namespace VPFPChaos.Stops

open CoulombCutoff VPFPChaos.Hierarchy VPFPChaos.Dynkin MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
open InnerProductSpace

/-- The three-dimensional velocity Laplacian of the squared norm. Kept local to avoid a dependency on the occupation group. -/
private theorem rep_laplacian_norm_sq (u : Pos) :
    Laplacian.laplacian (fun v : Pos => ‖v‖^2) u = 6 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,fderiv_norm_sq]
  let M : Pos →L[ℝ] Pos →L[ℝ] ℝ := innerSL ℝ
  have hm : (2 • (⇑M : Pos → Pos →L[ℝ] ℝ)) = ⇑((2 : ℝ) • M) := by
    funext v
    simp [two_smul]
  have he : fderiv ℝ (2 • (⇑M : Pos → Pos →L[ℝ] ℝ)) u = (2 : ℝ) • M := by
    rw [hm]
    exact ((2 : ℝ) • M).hasFDerivAt.fderiv
  change ∑ i : Fin (Module.finrank ℝ Pos),
    (((fderiv ℝ (2 • (⇑M : Pos → Pos →L[ℝ] ℝ)) u : Pos →L[ℝ] Pos →L[ℝ] ℝ)
      (stdOrthonormalBasis ℝ Pos i)) : Pos →L[ℝ] ℝ) (stdOrthonormalBasis ℝ Pos i) = 6
  rw [he]
  have hp (i : Fin (Module.finrank ℝ Pos)) :
      ((2 : ℝ) • M) (stdOrthonormalBasis ℝ Pos i)
        (stdOrthonormalBasis ℝ Pos i) = 2 := by
    change (2 : ℝ) * inner ℝ (stdOrthonormalBasis ℝ Pos i) (stdOrthonormalBasis ℝ Pos i) = 2
    rw [real_inner_self_eq_norm_sq,(stdOrthonormalBasis ℝ Pos).orthonormal.1 i,one_pow,mul_one]
  simp_rw [hp]
  norm_num [Pos,finrank_euclideanSpace]



private theorem rep_pole (I : Interaction) (he : I.ε = 1) (A : ℝ) :
    ∃ r > 0, ∀ x : Pos, 0 < perDist I x → perDist I x ≤ r → A ≤ I.g x := by
  by_cases hw : I.geom = .whole
  · refine ⟨I.c / (|A|+1), by have := I.c_pos; positivity, fun x hx hxr => ?_⟩
    have h : perDist I x = ‖x‖ := by simp [perDist,hw,Geometry.periods]
    rw [h] at hx hxr
    rw [I.g_whole hw x (norm_pos_iff.mp hx),he,one_mul]
    have hm := (le_div_iff₀ (by positivity : 0 < |A|+1)).mp hxr
    apply (le_div_iff₀ hx).mpr
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self A) hx.le]
  · have ht : I.geom = .torus := by cases h : I.geom <;> simp_all
    obtain ⟨r,hr,f,hfd,hf⟩ := I.g_singular ht
    have hs : closedBall (0 : Pos) (r/2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Pos) (r/2)).exists_bound_of_continuousOn
      (hfd.continuousOn.mono hs)
    refine ⟨min (r/2) (I.c/(|A|+|M|+1)), lt_min (by linarith) (by have := I.c_pos; positivity), fun x hx hxr => ?_⟩
    obtain ⟨y,hy,hd⟩ := (isClosed_periods I.geom).exists_infDist_eq_dist (periods_nonempty I) x
    have hdn : perDist I x = ‖x-y‖ := by rw [perDist,hd,dist_eq_norm]
    rw [hdn] at hx hxr
    have hy' : y ∈ Geometry.lattice := by simpa [ht,Geometry.periods] using hy
    have hg := I.g_periodic ht (x-y) y hy'
    rw [sub_add_cancel] at hg
    rw [hg, hf (x-y) (hs (mem_closedBall_zero_iff.mpr (hxr.trans (min_le_left _ _))))
      (norm_pos_iff.mp hx),he,one_mul]
    have hM' := hM (x-y) (mem_closedBall_zero_iff.mpr (hxr.trans (min_le_left _ _)))
    rw [Real.norm_eq_abs] at hM'
    have hMf : -|M| ≤ f (x-y) := by linarith [neg_abs_le (f (x-y)),le_abs_self M]
    have hm := (le_div_iff₀ (by positivity : 0 < |A|+|M|+1)).mp
      (hxr.trans (min_le_right _ _))
    have h' : A+|M| ≤ I.c/‖x-y‖ := (le_div_iff₀ hx).mpr (by
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self A) hx.le])
    linarith

private noncomputable def energyH (I : Interaction) (C : ℝ) {N : ℕ} (z : Config N) : ℝ :=
  Hk I N z + C*N+1

/-- Positive shift: the potential terms can be made nonnegative one by one. -/
private theorem energyH_pair_lower (I : Interaction) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ x, 0 < perDist I x → -C ≤ I.g x)
    {N : ℕ} [NeZero N] (z : Config N) (hz : z ∈ collisionFree I.geom N) :
    1 + ∑ i, ‖(z i).2‖^2 + 2/(N:ℝ) *
      (∑ i, ∑ j, if i < j then I.g ((z i).1-(z j).1)+C else 0) ≤ energyH I C z := by
  classical
  have hn : 0 < (N:ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  let a (i j : Fin N) : ℝ := if i < j then C else 0
  have hsum : ∑ i, ∑ j, a i j = ∑ i, ∑ j, a j i := Finset.sum_comm
  have hcnt : 2*(∑ i, ∑ j, a i j) ≤ (N:ℝ)^2*C := by
    calc
      _ = ∑ i, ∑ j, (a i j+a j i) := by simp only [Finset.sum_add_distrib, ← hsum, two_mul]
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, C := by
        gcongr with i hi j hj
        rcases lt_trichotomy i j with h | rfl | h
        · simp [a,h,not_lt_of_ge h.le]
        · simpa [a] using hC
        · simp [a,h,not_lt_of_ge h.le]
      _ = _ := by simp [pow_two,mul_assoc]
  have hcount : 2/(N:ℝ)*(∑ i, ∑ j, a i j) ≤ C*N := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hn]
    convert hcnt using 1 <;> ring
  unfold energyH Hk
  have heq (i j : Fin N) :
      (if i < j then I.g ((z i).1-(z j).1)+C else 0) =
        (if i < j then I.g ((z i).1-(z j).1) else 0) + a i j := by
    by_cases h : i < j <;> simp [a,h]
  simp only [heq,Finset.sum_add_distrib]
  linarith [hcount]

private theorem energyH_kinetic (I : Interaction) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ x, 0 < perDist I x → -C ≤ I.g x)
    {N : ℕ} [NeZero N] (z : Config N) (hz : z ∈ collisionFree I.geom N) :
    1 + ∑ i, ‖(z i).2‖^2 ≤ energyH I C z := by
  have hp : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, if i < j then I.g ((z i).1-(z j).1)+C else 0 := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    split_ifs with h
    · linarith [hg _ (perDist_pos_of_not_mem I (hz i j h.ne))]
    · norm_num
  have hN : (0:ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have h := energyH_pair_lower I C hC hg z hz
  linarith [mul_nonneg (show 0 ≤ 2/(N:ℝ) by positivity) hp]

private theorem energyH_separation (I : Interaction) (he : I.ε = 1) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ x, 0 < perDist I x → -C ≤ I.g x)
    (N : ℕ) [NeZero N] (E : ℝ) (hE : 1 ≤ E) :
    ∃ r > 0, ∀ z : Config N, z ∈ collisionFree I.geom N → energyH I C z < E →
      ∀ i j, i ≠ j → r < perDist I ((z i).1-(z j).1) := by
  obtain ⟨r,hr,hp⟩ := rep_pole I he ((N:ℝ)*E)
  refine ⟨r,hr,fun z hz henergy i j hij => ?_⟩
  have hpair (i j : Fin N) (hij : i < j) : r < perDist I ((z i).1-(z j).1) := by
    by_contra! h
    have hbig := hp _ (perDist_pos_of_not_mem I (hz i j hij.ne)) h
    let a (i j : Fin N) := if i < j then I.g ((z i).1-(z j).1)+C else 0
    have ha (i j : Fin N) : 0 ≤ a i j := by
      dsimp [a]
      split_ifs with h
      · linarith [hg _ (perDist_pos_of_not_mem I (hz i j h.ne))]
      · norm_num
    have hs : (N:ℝ)*E ≤ ∑ u, ∑ v, a u v := calc
      _ ≤ a i j := by dsimp [a]; rw [if_pos hij]; linarith
      _ ≤ ∑ v, a i v := Finset.single_le_sum (fun v _ => ha i v) (Finset.mem_univ j)
      _ ≤ ∑ u, ∑ v, a u v := Finset.single_le_sum
        (fun u _ => Finset.sum_nonneg fun v _ => ha u v) (Finset.mem_univ i)
    have hN : (0:ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    have h2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2/(N:ℝ) by positivity)
    have hre : 2 / (N:ℝ) * ((N:ℝ)*E) = 2*E := by field_simp
    rw [hre] at h2
    have hK := energyH_pair_lower I C hC hg z hz
    have hkin : 0 ≤ ∑ i : Fin N, ‖(z i).2‖^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    change 2*E ≤ 2/(N:ℝ)*(∑ i, ∑ j, if i < j then I.g ((z i).1-(z j).1)+C else 0) at h2
    linarith
  rcases lt_or_gt_of_ne hij with h | h
  · exact hpair i j h
  · change r < rd I.geom (z i).1 (z j).1
    rw [rd_comm]
    exact hpair j i h

private theorem energyH_contDiffOn (I : Interaction) (C : ℝ) (N : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (energyH I C : Config N → ℝ) (collisionFree I.geom N) := by
  unfold energyH Hk
  have hk : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Config N => ∑ i, ‖(z i).2‖^2) (collisionFree I.geom N) := by
    apply ContDiffOn.sum
    intro i _
    exact ((contDiff_norm_sq ℝ).comp (contDiff_snd.comp (contDiff_apply ℝ (fun _ : Fin N => Phase) i))).contDiffOn
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Config N => ∑ i, ∑ j, if i < j then I.g ((z i).1-(z j).1) else 0) (collisionFree I.geom N) := by
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    by_cases h : i < j
    · simp only [h,if_true]
      exact I.g_smooth.comp
        (((contDiff_fst.comp (contDiff_apply ℝ (fun _ : Fin N => Phase) i)).sub
          (contDiff_fst.comp (contDiff_apply ℝ (fun _ : Fin N => Phase) j))).contDiffOn) (fun z hz => hz i j h.ne)
    · simp only [h,if_false]
      exact contDiffOn_const
  exact ((hk.add (contDiffOn_const.mul hp)).add contDiffOn_const).add contDiffOn_const


private theorem energy_generator (I : Interaction) (C : ℝ) {N : ℕ} (z : Config N)
    (hz : z ∈ collisionFree I.geom N) :
    genK I.σ (energyH I C) z (force I N z) = 6*I.σ*N := by
  unfold genK
  have hterm (i : Fin N) :
      inner ℝ (z i).2 (gradient (fun x => energyH I C (Function.update z i (x,(z i).2))) (z i).1) +
      inner ℝ (force I N z i) (gradient (fun v => energyH I C (Function.update z i ((z i).1,v))) (z i).2) +
      I.σ * Laplacian.laplacian (fun v => energyH I C (Function.update z i ((z i).1,v))) (z i).2
        = 6 * I.σ := by
    have hx := (Hk_hasFDerivAt I N z i (fun j h => hz i j h.symm)).add_const (C*N+1)
    have hx' : gradient (fun x => energyH I C (Function.update z i (x,(z i).2))) (z i).1 =
        (-2:ℝ) • intForce I N z i := by
      unfold gradient
      rw [show fderiv ℝ (fun x => energyH I C (Function.update z i (x,(z i).2))) (z i).1 =
        innerSL ℝ ((-2:ℝ) • intForce I N z i) from by
          convert hx.fderiv using 1 <;> simp [energyH,add_assoc]]
      apply (InnerProductSpace.toDual ℝ Pos).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      ext u
      rw [InnerProductSpace.toDual_apply_apply,innerSL_apply_apply]
    have hv : (fun v => energyH I C (Function.update z i ((z i).1,v))) =
        fun v => (energyH I C z - ‖(z i).2‖^2) + ‖v‖^2 := by
      funext v
      have h := Hk_update_sub I N z i (z i).1 v
      simp only [Function.update_eq_self] at h
      unfold energyH
      linarith
    rw [hx',hv]
    have hvgrad := gradient_const_add_mul_norm_sq (energyH I C z-‖(z i).2‖^2) 1 (z i).2
    simp only [one_mul,mul_one] at hvgrad
    have hvlap : Laplacian.laplacian (fun v : Pos => energyH I C z - ‖(z i).2‖^2 + ‖v‖^2) (z i).2 = 6 := by
      rw [show (fun v : Pos => energyH I C z - ‖(z i).2‖^2 + ‖v‖^2) =
        (fun _ => energyH I C z - ‖(z i).2‖^2) + (fun v => ‖v‖^2) from rfl]
      rw [ContDiffAt.laplacian_add (contDiff_const.contDiffAt) ((contDiff_norm_sq ℝ).contDiffAt),
        InnerProductSpace.laplacian_const]
      change 0 + Laplacian.laplacian (fun x : Pos => ‖x‖^2) (z i).2 = 6
      rw [zero_add,rep_laplacian_norm_sq]
    rw [hvgrad,hvlap]
    change inner ℝ (z i).2 ((-2:ℝ) • force I N z i) +
      inner ℝ (force I N z i) ((2:ℝ) • (z i).2) + I.σ*6 = _
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm (z i).2]
    ring
  simp_rw [hterm]
  simp [mul_comm,mul_left_comm]

/-- A localized version of E-h, which is positive only in the collision-free
energy sublevel. The spatial cutoff is inactive on the prescribed bounded set. -/
private theorem energy_test (I : Interaction) (C E : ℝ) {N : ℕ} [NeZero N]
    (hC : 0 ≤ C) (hg : ∀ x, 0 < perDist I x → -C ≤ I.g x) (hE : 1 ≤ E)
    (r B : ℝ) (hr : 0 < r)
    (hsep : ∀ z : Config N, z ∈ collisionFree I.geom N → energyH I C z < E →
      ∀ i j, i ≠ j → r < perDist I ((z i).1-(z j).1)) :
    ∃ ψ : Config N → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      (∀ z, ψ z ≤ E) ∧
      (∀ z, 0 < ψ z → z ∈ collisionFree I.geom N ∧ energyH I C z < E) ∧
      (∀ z, z ∈ collisionFree I.geom N → energyH I C z < E → ‖z‖ ≤ B →
        ψ =ᶠ[𝓝 z] fun w => E-energyH I C w) := by
  classical
  let sep (a : ℝ) : Set (Config N) := {z | ∀ i j, i ≠ j → a ≤ perDist I ((z i).1-(z j).1)}
  let sepO (a : ℝ) : Set (Config N) := {z | ∀ i j, i ≠ j → a < perDist I ((z i).1-(z j).1)}
  have hp (i j : Fin N) : Continuous (fun z : Config N => perDist I ((z i).1-(z j).1)) :=
    (perDist_lipschitz I).continuous.comp (by fun_prop)
  have hs (a : ℝ) : IsClosed (sep a) := by
    have he : sep a = ⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i ≠ j),
      {z | a ≤ perDist I ((z i).1-(z j).1)} := by ext z; simp [sep]
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (hp i j)
  have ho (a : ℝ) : IsOpen (sepO a) := by
    have he : sepO a = ⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i ≠ j),
      {z | a < perDist I ((z i).1-(z j).1)} := by ext z; simp [sepO]
    rw [he]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (hp i j)
  let U : Set (Config N) := ball 0 (B+2) ∩ sepO (r/4)
  let K : Set (Config N) := closedBall 0 (B+1) ∩ sep (r/2)
  have hU : IsOpen U := isOpen_ball.inter (ho _)
  have hK : IsClosed K := isClosed_closedBall.inter (hs _)
  have hKU : K ⊆ U := by
    intro z hz
    exact ⟨closedBall_subset_ball (by linarith) hz.1,fun i j hij => (show r/4 < r/2 by linarith).trans_le (hz.2 i j hij)⟩
  obtain ⟨χ,hχ,hχrange,hχsupp,hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hU hK hKU
  have hUcf : sep (r/4) ⊆ collisionFree I.geom N := by
    intro z hz i j hij hm
    have h := hz i j hij
    rw [perDist_eq_zero hm] at h
    linarith
  have hsupport : Function.support χ ⊆ sep (r/4) ∩ closedBall 0 (B+2) := by
    rw [hχsupp]
    exact fun z hz => ⟨fun i j hij => (hz.2 i j hij).le, ball_subset_closedBall hz.1⟩
  let ψ : Config N → ℝ := fun z => χ z * (E-energyH I C z)
  have hψsupp : Function.support ψ ⊆ Function.support χ := by
    intro z hz
    by_contra h
    have hzero : χ z = 0 := Function.notMem_support.mp h
    exact hz (by simp [ψ,hzero])
  have hψc : HasCompactSupport ψ := by
    apply IsCompact.of_isClosed_subset (isCompact_closedBall 0 (B+2)) isClosed_closure
    change closure (Function.support ψ) ⊆ _
    exact closure_minimal (fun z hz => (hsupport (hψsupp hz)).2) isClosed_closedBall
  have hψd : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ collisionFree I.geom N
    · exact hχ.contDiffAt.mul (contDiffAt_const.sub
        ((energyH_contDiffOn I C N).contDiffAt ((isOpen_collisionFree I.geom N).mem_nhds hz)))
    · have hnot : z ∈ (sep (r/4))ᶜ := fun hm => hz (hUcf hm)
      have hev := (hs (r/4)).isOpen_compl.mem_nhds hnot
      apply ContDiffAt.congr_of_eventuallyEq (f := fun _ : Config N => (0:ℝ)) contDiffAt_const
      filter_upwards [hev] with w hw
      have hc : χ w = 0 := Function.notMem_support.mp fun h => hw (hsupport h).1
      simp [ψ,hc]
  refine ⟨ψ,hψd,hψc,fun z => ?_,fun z hz => ?_,fun z hz hh hn => ?_⟩
  · by_cases hχz : χ z = 0
    · simp [ψ,hχz]; linarith
    · have hz : z ∈ collisionFree I.geom N := hUcf (hsupport hχz).1
      have h := energyH_kinetic I C hC hg z hz
      have hn : 0 ≤ ∑ i : Fin N, ‖(z i).2‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hc := hχrange (mem_range_self z)
      have h1 : 0 ≤ energyH I C z := by linarith
      dsimp [ψ]
      calc
        _ ≤ χ z * E := mul_le_mul_of_nonneg_left (by linarith) hc.1
        _ ≤ E := by nlinarith [mul_le_mul_of_nonneg_right hc.2 (show 0 ≤ E by linarith)]
  · have hχz : χ z ≠ 0 := by intro h; simp [ψ,h] at hz
    have hc := hχrange (mem_range_self z)
    exact ⟨hUcf (hsupport hχz).1,by dsimp [ψ] at hz; nlinarith [pos_of_mul_pos_right hz hc.1]⟩
  · have hv : z ∈ ball (0 : Config N) (B+1) ∩ sepO (r/2) := ⟨
        mem_ball_zero_iff.mpr (by linarith), fun i j hij =>
          (show r/2 < r by linarith).trans (hsep z hz hh i j hij)⟩
    have hev := (isOpen_ball.inter (ho (r/2))).mem_nhds hv
    filter_upwards [hev] with w hw
    have hmem : w ∈ K := ⟨ball_subset_closedBall hw.1,fun i j hij => (hw.2 i j hij).le⟩
    simp [ψ,(hχone w).mp hmem]

private theorem genK_local_energy (I : Interaction) {N : ℕ} (C E : ℝ)
    (ψ : Config N → ℝ) (z : Config N) (hz : z ∈ collisionFree I.geom N)
    (hlocal : ψ =ᶠ[𝓝 z] fun w => E-energyH I C w) :
    genK I.σ ψ z (force I N z) = -(6*I.σ*N) := by
  have hx (i : Fin N) : (fun x => ψ (Function.update z i (x,(z i).2))) =ᶠ[𝓝 (z i).1]
      (fun x => E-energyH I C (Function.update z i (x,(z i).2))) := by
    have h := (show Continuous (fun x : Pos => Function.update z i (x,(z i).2)) by fun_prop).continuousAt (x := (z i).1)
    have ht := h.tendsto
    rw [Function.update_eq_self] at ht
    exact ht.eventually hlocal
  have hv (i : Fin N) : (fun x => ψ (Function.update z i ((z i).1,x))) =ᶠ[𝓝 (z i).2]
      (fun x => E-energyH I C (Function.update z i ((z i).1,x))) := by
    have h := (show Continuous (fun x : Pos => Function.update z i ((z i).1,x)) by fun_prop).continuousAt (x := (z i).2)
    have ht := h.tendsto
    rw [Function.update_eq_self] at ht
    exact ht.eventually hlocal
  have h := energy_generator I C z hz
  unfold genK at *
  rw [← h, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hx i).gradient_eq,(hv i).gradient_eq,(InnerProductSpace.laplacian_congr_nhds (hv i)).eq_of_nhds]
  have hdx := (Hk_hasFDerivAt I N z i (fun j h => hz i j h.symm)).add_const (C*N+1)
  have hdx' : DifferentiableAt ℝ (fun x => energyH I C (Function.update z i (x,(z i).2))) (z i).1 := by
    convert hdx.differentiableAt using 1 <;> simp [energyH,add_assoc]
  have hkv : (fun v => energyH I C (Function.update z i ((z i).1,v))) =
        fun v => (energyH I C z - ‖(z i).2‖^2) + ‖v‖^2 := by
    funext v
    have h := Hk_update_sub I N z i (z i).1 v
    simp only [Function.update_eq_self] at h
    unfold energyH
    linarith
  have hdv : ContDiffAt ℝ 2 (fun x => energyH I C (Function.update z i ((z i).1,x))) (z i).2 := by
    rw [hkv]
    exact (contDiffAt_const.add (contDiff_norm_sq ℝ).contDiffAt)
  have hxx : gradient (fun x => E-energyH I C (Function.update z i (x,(z i).2))) (z i).1 =
      -gradient (fun x => energyH I C (Function.update z i (x,(z i).2))) (z i).1 := by
    have hd := (hasGradientAt_const (z i).1 E).hasFDerivAt.sub hdx'.hasGradientAt.hasFDerivAt
    unfold gradient
    have hd' : HasFDerivAt (fun x => E-energyH I C (Function.update z i (x,(z i).2)))
        _ (z i).1 := hd
    rw [hd'.fderiv]
    simp [gradient]
  have hvv : gradient (fun x => E-energyH I C (Function.update z i ((z i).1,x))) (z i).2 =
      -gradient (fun x => energyH I C (Function.update z i ((z i).1,x))) (z i).2 := by
    have hd := (hasGradientAt_const (z i).2 E).hasFDerivAt.sub (hdv.differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt
    unfold gradient
    have hd' : HasFDerivAt (fun x => E-energyH I C (Function.update z i ((z i).1,x)))
        _ (z i).2 := hd
    rw [hd'.fderiv]
    simp [gradient]
  have hlv : Laplacian.laplacian (fun x => E-energyH I C (Function.update z i ((z i).1,x))) (z i).2 =
      -Laplacian.laplacian (fun x => energyH I C (Function.update z i ((z i).1,x))) (z i).2 := by
    have hc : ContDiffAt ℝ 2 (fun _ : Pos => E) (z i).2 := contDiffAt_const
    change Laplacian.laplacian ((fun _ : Pos => E) - fun x => energyH I C (Function.update z i ((z i).1,x))) (z i).2 = _
    rw [hc.laplacian_sub hdv,InnerProductSpace.laplacian_const]
    simp
  rw [hxx,hvv,hlv,inner_neg_right,inner_neg_right]
  ring

/-- The bound on the energy sublevel yields a bound on all velocities. -/
private theorem energy_speed (I : Interaction) (C E : ℝ) {N : ℕ} [NeZero N]
    (hC : 0 ≤ C) (hg : ∀ x, 0 < perDist I x → -C ≤ I.g x)
    (hE : 1 ≤ E) {z : Config N} (hz : z ∈ collisionFree I.geom N)
    (hh : energyH I C z < E) (i : Fin N) : ‖(z i).2‖ ≤ Real.sqrt E := by
  have hkin := energyH_kinetic I C hC hg z hz
  have hsq := Finset.single_le_sum (f := fun i : Fin N => ‖(z i).2‖^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact (Real.le_sqrt (norm_nonneg _) (by linarith)).mpr (by linarith)

private theorem first_hit_value {N : ℕ} (ψ : Config N → ℝ) (hψ : Continuous ψ)
    (Z : ℝ≥0 → Samp Unit N → Config N) (hZ : ∀ p, Continuous fun t => Z t p)
    (p : Samp Unit N) (T : ℝ≥0)
    (h : (⨅ t : ℝ≥0, ⨅ _ : ψ (Z t p) ≤ 0, (t : ℝ≥0∞)) ≤ T) :
    ψ (Z (stopT (⨅ t : ℝ≥0, ⨅ _ : ψ (Z t p) ≤ 0, (t : ℝ≥0∞)) T) p) ≤ 0 := by
  let S := {t : ℝ≥0 | ψ (Z t p) ≤ 0}
  have hn : S.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    have htop : (⨅ t : ℝ≥0, ⨅ _ : ψ (Z t p) ≤ 0, (t : ℝ≥0∞)) = ⊤ := by
      simp only [iInf_eq_top]
      intro t ht
      have hm : t ∈ S := ht
      rw [he] at hm
      exact (Set.notMem_empty _ hm).elim
    rw [htop] at h
    exact (not_le.mpr (ENNReal.coe_lt_top (r:=T)) h).elim
  have hclosed : IsClosed S := isClosed_le (hψ.comp (hZ p)) continuous_const
  have hmem := hclosed.csInf_mem hn ⟨0,fun t _ => by positivity⟩
  have heq : ((sInf S : ℝ≥0):ℝ≥0∞) = (⨅ t : ℝ≥0, ⨅ _ : ψ (Z t p) ≤ 0, (t : ℝ≥0∞)) :=
    ENNReal.coe_sInf hn
  rw [stopT_eq_of_le' h,← heq,ENNReal.toNNReal_coe]
  exact hmem

/-- Energy exit probability, for each fixed particle number and datum. -/
theorem energy_exit_prob (I : Interaction) (hε : I.ε = 1) : ∃ Cg0 : ℝ, 0 ≤ Cg0 ∧ ∀ (N : ℕ) [NeZero N] (z0 : Config N), z0 ∈ collisionFree I.geom N → ∀ (E : ℝ), 1 ≤ E →
    ∀ (T : ℝ≥0) (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∃ (ρ : ℝ) (Kt : Pos → Pos) (Zr : ℝ≥0 → Samp Unit N → Config N), 0 < ρ ∧ RegKernel I ρ Kt ∧
        IsRegProcess Kt (fun _ : Unit => z0) I.σ (Measure.dirac ()) W Zr ∧
        (Pr (N := N) (Measure.dirac ()) W) {p | ¬ ∀ t : ℝ≥0, t ≤ T → IsSep I ρ (Zr t p)} ≤
          ENNReal.ofReal ((Hk I N z0 + Cg0 * N + 1 + 6 * I.σ * N * T) / E) := by
  classical
  obtain ⟨C,hC,hg⟩ := g_lower_rep I hε
  refine ⟨C,hC,fun N _ z0 hz0 E hE T W hW => ?_⟩
  have hEp : 0 < E := by linarith
  let P : Measure (Samp Unit N) := Pr (Measure.dirac ()) W
  letI : IsProbabilityMeasure W := hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  obtain ⟨r,hr,hsep⟩ := energyH_separation I hε C hC hg N E hE
  let Kt := regKernel I r
  have hK : RegKernel I r Kt := regKernel_isRegKernel I hr
  obtain ⟨Zr,hZ⟩ := exists_regProcess I hK (ν := Measure.dirac ()) hW (fun _ : Unit => z0) measurable_const
  refine ⟨r,Kt,Zr,hr,hK,hZ,?_⟩
  change P _ ≤ ENNReal.ofReal ((energyH I C z0 + 6*I.σ*N*T)/E)
  by_cases hinit : E ≤ energyH I C z0
  · calc
      _ ≤ P univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ ≤ _ := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        exact (le_div_iff₀ hEp).mpr (by nlinarith [I.σ_pos,show 0 ≤ (N:ℝ)*(T:ℝ) by positivity])
  have hinit' : energyH I C z0 < E := lt_of_not_ge hinit
  let M := Real.sqrt E
  let B := ‖z0‖ + (T:ℝ)*M + M + 1
  obtain ⟨ψ,hψ,hψc,hψle,hψpos,hψloc⟩ := energy_test I C E hC hg hE r B hr hsep
  have hM0 : 0 ≤ M := Real.sqrt_nonneg E
  have hTM : 0 ≤ (T:ℝ)*M := mul_nonneg T.2 hM0
  have hB0 : ‖z0‖ ≤ B := by dsimp only [B]; linarith
  have hψ0 := (hψloc z0 hz0 hinit' hB0).eq_of_nhds
  let ζ (p : Samp Unit N) : ℝ≥0∞ := ⨅ t : ℝ≥0, ⨅ _ : ψ (Zr t p) ≤ 0, (t : ℝ≥0∞)
  have hstop : IsStopTime ζ := isStopTime_hitting Zr hZ.adapted hZ.cont
    (fun _ : Unit => {z | ψ z ≤ 0})
    (fun _ => isClosed_le hψ.continuous continuous_const) (fun _ => measurable_const)
  have hpre (p : Samp Unit N) (t : ℝ≥0) (ht : (t:ℝ≥0∞) < ζ p) :
      0 < ψ (Zr t p) := by
    by_contra! h
    exact (not_le.mpr ht) (iInf₂_le t h)
  have hpresep (p : Samp Unit N) (t : ℝ≥0) (ht : (t:ℝ≥0∞) < ζ p) : IsSep I r (Zr t p) :=
    (isSep_iff_perDist I r _).mpr (hsep _ (hψpos _ (hpre p t ht)).1 (hψpos _ (hpre p t ht)).2)
  have hprev (p : Samp Unit N) (t : ℝ≥0) (ht : (t:ℝ≥0∞) < ζ p) (i : Fin N) :
      ‖(Zr t p i).2‖ ≤ M :=
    energy_speed I C E hC hg hE (hψpos _ (hpre p t ht)).1 (hψpos _ (hpre p t ht)).2 i
  obtain ⟨D,hD⟩ := stoppedSys_of_regProcess I hK hW hZ (le_refl N) ζ hstop hpresep M
    (Real.sqrt_nonneg E) hprev
  let Z (t : ℝ≥0) (p : Samp Unit N) := Zr (stopT (ζ p) t) p
  let b (t : ℝ≥0) (p : Samp Unit N) (i : Fin N) :=
    if (t:ℝ≥0∞) < ζ p then forceKt Kt N (Zr t p) i else 0
  have hS : StoppedSys (le_refl N) I.σ (Measure.dirac ()) W ζ Z b D M := by
    convert hD using 1 <;> simp [Z,b]
  have hc : KillRate ζ (fun _ _ => 0) 0 (fun _ _ => 0) := by
    constructor
    · simp
    · simp
    · exact measurable_const
    · intro p t; simp
    · intro t; exact measurable_const
  obtain ⟨K,hKψ⟩ := isC3b_of_contDiff_compact hψ hψc
  have hdyn := dynkin_killed hW hS I.σ_pos.le hc hKψ (s:=0) (t:=T) (by positivity)
    (G:=fun _ => 1) measurable_const (B:=1) (by simp)
  simp only [neg_zero,Real.exp_zero,one_mul,zero_mul,sub_zero] at hdyn
  have hZ0 : ∀ p, Z 0 p = z0 := by intro p; simp [Z,stopT_zero',hZ.start]
  have hstart : (∫ p, ψ (Z 0 p) ∂P) = E-energyH I C z0 := by
    simp [hZ0,hψ0]
  let integ (p : Samp Unit N) := ∫ u in (0:ℝ)..(T:ℝ),
    if live (ζ p) u then genK I.σ ψ (Z u.toNNReal p) (b u.toNNReal p) else 0
  change (∫ p, ψ (Z T p) ∂P) - (∫ p, ψ (Z 0 p) ∂P) = ∫ p, integ p ∂P at hdyn
  rw [hstart] at hdyn
  have hBd : ∀ᵐ p ∂P, ∀ t : ℝ≥0, t ≤ T → (t:ℝ≥0∞) < ζ p → ‖Zr t p‖ ≤ B := by
    filter_upwards [hZ.position] with p hpos t ht hlt
    apply (pi_norm_le_iff_of_nonneg (show 0 ≤ B by dsimp [B,M]; positivity)).mpr
    intro i
    rw [Prod.norm_def]
    have hvi := hprev p t hlt i
    have hx : ‖(Zr t p i).1‖ ≤ ‖z0‖ + (T:ℝ)*M := by
      rw [hpos t i,hZ.start]
      have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(t:ℝ))
        (C:=M) (f:=fun u => (Zr u.toNNReal p i).2) (by
          rw [uIoc_of_le (show (0:ℝ) ≤ (t:ℝ) from t.2)]
          intro u hu
          exact hprev p u.toNNReal ((ENNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hu.2)).trans_lt hlt) i)
      rw [sub_zero,abs_of_nonneg (show (0:ℝ) ≤ (t:ℝ) from t.2)] at hI
      calc
        _ ≤ ‖(z0 i).1‖ + ‖∫ u in (0:ℝ)..(t:ℝ), (Zr u.toNNReal p i).2‖ := norm_add_le _ _
        _ ≤ ‖z0‖ + (T:ℝ)*M := add_le_add
          ((norm_fst_le _).trans (norm_le_pi_norm z0 i))
          (hI.trans (by nlinarith [mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hM0]))
    exact max_le (hx.trans (by dsimp only [B]; linarith))
      (hvi.trans (by dsimp only [B]; linarith [norm_nonneg z0]))
  have hBgen : ∀ᵐ p ∂P, ∀ u : ℝ, u ∈ uIoc (0:ℝ) (T:ℝ) →
      ‖(if live (ζ p) u then genK I.σ ψ (Z u.toNNReal p) (b u.toNNReal p) else 0)‖ ≤ 6*I.σ*N := by
    filter_upwards [hBd] with p hp u hu
    rw [uIoc_of_le (show (0:ℝ) ≤ (T:ℝ) from T.2)] at hu
    have hσN : 0 ≤ 6*I.σ*(N:ℝ) := by have := I.σ_pos; positivity
    by_cases hl : live (ζ p) u
    · have hl' : (u.toNNReal:ℝ≥0∞) < ζ p := hl
      have ht : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hu.2
      have hs := hψpos _ (hpre p u.toNNReal hl)
      have hg := genK_local_energy I C E ψ _ hs.1 (hψloc _ hs.1 hs.2 (hp _ ht hl))
      have hforce : forceKt Kt N (Zr u.toNNReal p) = force I N (Zr u.toNNReal p) :=
        funext (forceKt_eq_force hK ((isSep_iff_perDist I r _).mp (hpresep p u.toNNReal hl)))
      simp only [hl,hl',if_true,Z,b,stopT_of_lt' hl,hforce,hg,norm_neg,Real.norm_eq_abs,abs_of_nonneg hσN,le_refl]
    · simpa [hl] using hσN
  have hIbound : ∀ᵐ p ∂P, ‖integ p‖ ≤ 6*I.σ*N*T := by
    filter_upwards [hBgen] with p hp
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(T:ℝ))
      (C:=6*I.σ*N) hp
    simpa [integ,abs_of_nonneg T.2] using h
  have hI : -(6*I.σ*N*T) ≤ ∫ p, integ p ∂P := by
    have h := norm_integral_le_of_norm_le_const hIbound
    rw [Real.norm_eq_abs,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] at h
    linarith [neg_abs_le (∫ p, integ p ∂P)]
  have hexp : E - (∫ p, ψ (Z T p) ∂P) ≤ energyH I C z0 + 6*I.σ*N*T := by linarith
  let S : Set (Samp Unit N) := {p | ζ p ≤ (T:ℝ≥0∞)}
  have hSm : MeasurableSet S := measurableSet_le (measurable_stopTime' hstop) measurable_const
  have hsub : {p | ¬∀ t : ℝ≥0, t ≤ T → IsSep I r (Zr t p)} ⊆ S := by
    intro p hp
    by_contra h
    exact hp (fun t ht => hpresep p t ((ENNReal.coe_le_coe.mpr ht).trans_lt (lt_of_not_ge h)))
  have hpay : ∀ p, S.indicator (fun _ => E) p ≤ E-ψ (Z T p) := by
    intro p
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
      linarith [first_hit_value ψ hψ.continuous Zr hZ.cont p T hp]
    · rw [Set.indicator_of_notMem hp]
      linarith [hψle (Z T p)]
  have hZtm : Measurable (Z T) := (hS.adapted T).mono (filt_le T) le_rfl
  have hψint : Integrable (fun p => ψ (Z T p)) P :=
    Integrable.of_bound (hψ.continuous.measurable.comp hZtm).aestronglyMeasurable K
      (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hKψ.bound0 (Z T p))
  have hint := integral_mono ((integrable_const E).indicator hSm) ((integrable_const E).sub hψint) hpay
  rw [integral_indicator hSm,integral_const] at hint
  change (P.restrict S).real univ • E ≤ ∫ p, E-ψ (Z T p) ∂P at hint
  rw [integral_sub (integrable_const E) hψint,integral_const] at hint
  simp only [measureReal_def,Measure.restrict_apply_univ,measure_univ,ENNReal.toReal_one,one_smul,smul_eq_mul] at hint
  have hh : (P S).toReal ≤ (energyH I C z0+6*I.σ*N*T)/E := by
    apply (le_div_iff₀ hEp).mpr
    linarith
  apply (measure_mono hsub).trans
  rw [← ENNReal.ofReal_toReal (measure_ne_top P S)]
  exact ENNReal.ofReal_le_ofReal hh

/-- Repulsive singular solutions from any collision-free datum live forever almost surely. -/
theorem repulsion_no_explosion : VPFPChaos.RepulsionNoExplosionPart := by
  intro I hε N z0 hz0 W hW
  cases eq_or_ne N 0 with
  | inl h =>
    subst h
    filter_upwards with w
    apply top_unique
    rw [← ENNReal.iSup_natCast]
    apply iSup_le
    intro n
    have hs : IsParticleSol I w z0 (n:ℝ≥0) (fun _ => z0) := by
      constructor
      · exact continuousOn_const
      · rfl
      · intro t ht; exact hz0
      · intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
    exact le_iSup_of_le (n:ℝ≥0) (le_iSup_of_le ⟨_,hs⟩ (by simp))
  | inr hN =>
    haveI : NeZero N := ⟨hN⟩
    haveI : IsProbabilityMeasure W := hW.isProbabilityMeasure
    obtain ⟨C,hC,henergy⟩ := energy_exit_prob I hε
    let P : Measure (Samp Unit N) := Pr (Measure.dirac ()) W
    have hlim (n : ℕ) : ∀ᵐ p ∂P, ((n:ℝ≥0):ℝ≥0∞) < lifetime I p.2 z0 := by
      rw [ae_iff]
      let A : Set (Samp Unit N) := {p | ¬ ((n:ℝ≥0):ℝ≥0∞) < lifetime I p.2 z0}
      change P A = 0
      have hbd (m : ℕ) : P A ≤ ENNReal.ofReal ((Hk I N z0 + C*N+1+6*I.σ*N*(n:ℝ))/((m:ℝ)+1)) := by
        obtain ⟨ρ,Kt,Zr,hρ,hK,hZ,hprob⟩ :=
          henergy N z0 hz0 ((m:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) m]) (n:ℝ≥0) W hW
        have ha : ∀ᵐ p ∂P, p ∈ A → p ∈ {p | ¬ ∀ t : ℝ≥0, t ≤ (n:ℝ≥0) → IsSep I ρ (Zr t p)} := by
          filter_upwards [regProcess_eq_solOf I hK hρ hW hZ] with p hp hA
          exact fun h => hA (hp _ h).1
        exact (measure_mono_ae ha).trans (by simpa using hprob)
      have ht : Tendsto (fun m : ℕ => ENNReal.ofReal ((Hk I N z0+C*N+1+6*I.σ*N*(n:ℝ))/((m:ℝ)+1))) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul
          (Hk I N z0+C*N+1+6*I.σ*N*(n:ℝ))
        have h' : Tendsto (fun m : ℕ => (Hk I N z0+C*N+1+6*I.σ*N*(n:ℝ))/((m:ℝ)+1)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using h
        have hc : Tendsto ENNReal.ofReal (𝓝 (0:ℝ)) (𝓝 (0:ℝ≥0∞)) := by
          simpa using ENNReal.continuous_ofReal.continuousAt (x:= (0:ℝ)).tendsto
        exact hc.comp h'
      exact le_antisymm (ge_of_tendsto' ht hbd) bot_le
    have hall : ∀ᵐ p ∂P, lifetime I p.2 z0 = ⊤ := by
      filter_upwards [ae_all_iff.mpr hlim] with p hp
      apply top_unique
      rw [← ENNReal.iSup_natCast]
      exact iSup_le fun n => by simpa using (hp n).le
    have hP : P = (Measure.pi fun _ : Fin N => W).map (fun w => ((),w)) := by
      unfold P Pr
      exact Measure.dirac_prod ()
    rw [hP] at hall
    exact ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable hall

end VPFPChaos.Stops
