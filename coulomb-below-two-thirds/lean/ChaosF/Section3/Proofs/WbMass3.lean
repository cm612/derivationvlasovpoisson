module

public import ChaosF.Section3.Proofs.WbMass2
public import ChaosF.Section3.Proofs.WbSplit2
public import ChaosF.Section3.Proofs.WbWin

/-! # Part F, Section 3: trajectories of the weights, piecewise continuity, external work (FILE WbMass3, prefix `wb_`)

Derivative of a weight along a trajectory (free transport plus the velocity derivative), continuity of
the accelerations, and the integrability and the bound of the external part of the work. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work MeasureTheory Set Finset Filter Topology
open Classical

/-- The velocity derivative of `G(u, x, ·)` in direction `a` is the derivative of `G` in direction `(0, (0, a))`. -/
lemma wb_slice {G : ℝ × Phase → ℝ} (hG : Differentiable ℝ G) (u : ℝ) (x v a : Pos) :
    fderiv ℝ (fun w : Pos => G (u, (x, w))) v a = fderiv ℝ G (u, (x, v)) (0, (0, a)) := by
  have hc : HasDerivAt (fun s : ℝ => ((u, (x, v + s • a)) : ℝ × Phase)) ((0 : ℝ), ((0 : Pos), a)) 0 := by
    refine (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ?_)
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add v
  have h1 : HasDerivAt (fun s : ℝ => G (u, (x, v + s • a))) (fderiv ℝ G (u, (x, v)) (0, (0, a))) 0 :=
    (hG (u, (x, v))).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
  have hsl : Differentiable ℝ (fun w : Pos => G (u, (x, w))) :=
    hG.comp (f := fun w : Pos => ((u, (x, w)) : ℝ × Phase)) (by fun_prop)
  have hline : HasDerivAt (fun s : ℝ => v + s • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add v
  have h2 : HasDerivAt (fun s : ℝ => G (u, (x, v + s • a))) (fderiv ℝ (fun w : Pos => G (u, (x, w))) v a) 0 :=
    (hsl v).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  exact h2.unique h1

/-- Free transport: `(∂_u + v·∇_x) G = 0` in the direction `(1, (v, 0))`. -/
lemma wb_free_fderiv {G : ℝ × Phase → ℝ} (hG : Differentiable ℝ G)
    (hfree : ∀ (u : ℝ) (x v : Pos) (s : ℝ), G (u + s, (x + s • v, v)) = G (u, (x, v)))
    (u : ℝ) (x v : Pos) : fderiv ℝ G (u, (x, v)) (1, (v, 0)) = 0 := by
  have hc : HasDerivAt (fun s : ℝ => ((u + s, (x + s • v, v)) : ℝ × Phase)) ((1 : ℝ), (v, (0 : Pos))) 0 := by
    refine ((hasDerivAt_id (0 : ℝ)).const_add u).prodMk ?_
    refine (?_ : HasDerivAt (fun s : ℝ => x + s • v) v 0).prodMk (hasDerivAt_const _ _)
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 : HasDerivAt (fun s : ℝ => G (u + s, (x + s • v, v))) (fderiv ℝ G (u, (x, v)) (1, (v, 0))) 0 :=
    (hG (u, (x, v))).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
  have h2 : HasDerivAt (fun s : ℝ => G (u + s, (x + s • v, v))) 0 0 := by
    simp only [hfree]
    exact hasDerivAt_const _ _
  exact h1.unique h2

/-- The derivative of `t ↦ G(t, X t, V t)`: free transport plus the velocity derivative. -/
lemma wb_traj_deriv {G : ℝ × Phase → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hfree : ∀ (u : ℝ) (x v : Pos) (s : ℝ), G (u + s, (x + s • v, v)) = G (u, (x, v)))
    {X V : ℝ → Pos} {a : Pos} {u : ℝ} (hX : HasDerivAt X (V u) u) (hV : HasDerivAt V a u) :
    HasDerivAt (fun t => G (t, (X t, V t))) (fderiv ℝ (fun w : Pos => G (u, (X u, w))) (V u) a) u := by
  have hd : Differentiable ℝ G := hG.differentiable (by simp)
  have hcurve : HasDerivAt (fun t : ℝ => ((t, (X t, V t)) : ℝ × Phase)) ((1 : ℝ), (V u, a)) u :=
    (hasDerivAt_id' u).prodMk (hX.prodMk hV)
  have h1 := (hd (u, (X u, V u))).hasFDerivAt.comp_hasDerivAt u hcurve
  have hsplit : ((1 : ℝ), (V u, a)) = ((1 : ℝ), (V u, (0 : Pos))) + ((0 : ℝ), ((0 : Pos), a)) := by simp
  rw [hsplit, map_add, wb_free_fderiv hd hfree u (X u) (V u), zero_add, ← wb_slice hd u (X u) (V u) a] at h1
  exact h1

/-- The free transport identity for the weights. -/
lemma wb_free_G {n : ℕ} (ℓ V : ℝ) (cc : Fin n → Phase) (spatial : Prop) (α : Fin n) (u : ℝ) (x v : Pos) (s : ℝ) :
    wb_val wb_beta ℓ V cc spatial α (u + s) (x + s • v, v) = wb_val wb_beta ℓ V cc spatial α u (x, v) := by
  have e : ∀ s : ℝ, (x + s • v) - (u + s) • v = x - u • v := by
    intro s
    rw [add_smul]
    abel
  simp only [wb_val, e]

/-- The weight is smooth jointly in time and phase. -/
lemma wb_G_cd {n : ℕ} (ℓ V : ℝ) (cc : Fin n → Phase) (spatial : Prop) (α : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => wb_val wb_beta ℓ V cc spatial α p.1 p.2) := by
  have hβ := wb_beta_contDiff
  unfold wb_val
  split_ifs <;> fun_prop

/-- Continuity of the core force along two continuous trajectories with distinct positions. -/
lemma wb_F_contOn {N : ℕ} {ζ : ℝ → ℝ} {ε tf : ℝ} (hζ : ContinuousOn ζ (Ici 0)) (hε : 0 < ε)
    {γ : ℝ → Config N} (hx : ∀ i, ContinuousOn (fun u => (γ u i).1) (Icc 0 tf))
    (hdist : ∀ i j, i ≠ j → ∀ u ∈ Icc 0 tf, (γ u i).1 ≠ (γ u j).1) (i j : Fin N) (hij : i ≠ j) :
    ContinuousOn (fun u => coreForce ζ ε ((γ u i).1 - (γ u j).1)) (Icc 0 tf) := by
  intro u hu
  have hf : ContinuousWithinAt (fun w => (γ w i).1 - (γ w j).1) (Icc 0 tf) u := (hx i u hu).sub (hx j u hu)
  exact ContinuousAt.comp_continuousWithinAt (f := fun w => (γ w i).1 - (γ w j).1)
    (wb_coreForce_contAt hζ hε (sub_ne_zero.2 (hdist i j hij u hu))) hf

/-- The acceleration of particle `l` is continuous on `[0, tf]`. -/
lemma wb_acc_cont {N : ℕ} {ζ : ℝ → ℝ} {ε c tf : ℝ} (hζ : ContinuousOn ζ (Ici 0)) (hε : 0 < ε)
    {γ : ℝ → Config N} (hx : ∀ i, ContinuousOn (fun u => (γ u i).1) (Icc 0 tf))
    (hdist : ∀ i j, i ≠ j → ∀ u ∈ Icc 0 tf, (γ u i).1 ≠ (γ u j).1) (l : Fin N) :
    ContinuousOn (fun u => wb_acc ζ ε c γ u l) (Icc 0 tf) := by
  unfold wb_acc
  refine ContinuousOn.const_smul ?_ c
  refine continuousOn_finsetSum _ (fun j hj => ?_)
  exact wb_F_contOn hζ hε hx hdist l j (Finset.ne_of_mem_erase hj).symm

/-- Continuity of the velocity derivative of `G(u, x, ·)` along trajectories. -/
lemma wb_fderiv_cont {G : ℝ × Phase → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {X V F : ℝ → Pos} {S : Set ℝ}
    (hX : ContinuousOn X S) (hV : ContinuousOn V S) (hF : ContinuousOn F S) :
    ContinuousOn (fun u => fderiv ℝ (fun w : Pos => G (u, (X u, w))) (V u) (F u)) S := by
  have hd : Differentiable ℝ G := hG.differentiable (by simp)
  have hc1 : ContinuousOn (fun u => fderiv ℝ G (u, (X u, V u))) S :=
    (hG.continuous_fderiv (by simp)).comp_continuousOn (continuousOn_id.prodMk (hX.prodMk hV))
  have hc2 : ContinuousOn (fun u => ((0 : ℝ), ((0 : Pos), F u)) : ℝ → ℝ × Phase) S :=
    continuousOn_const.prodMk (continuousOn_const.prodMk hF)
  exact (hc1.clm_apply hc2).congr (fun u _ => wb_slice hd u (X u) (V u) (F u))

/-- Positions and velocities of a particle are continuous on `[0, tf]`. -/
lemma wb_hx {N : ℕ} {ζ : ℝ → ℝ} {ε tf : ℝ} {γ : ℝ → Config N}
    (hsys : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _ => 0)) (l : Fin N) :
    ContinuousOn (fun u => (γ u l).1) (Icc 0 tf) :=
  fun u hu => (hsys.position l (mem_univ l) u hu).continuousWithinAt

lemma wb_hv {N : ℕ} {ζ : ℝ → ℝ} {ε tf : ℝ} {γ : ℝ → Config N}
    (hsys : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _ => 0)) (l : Fin N) :
    ContinuousOn (fun u => (γ u l).2) (Icc 0 tf) :=
  fun u hu => (hsys.velocity l (mem_univ l) u hu).continuousWithinAt

/-- The derivative of the position and of the velocity at interior times. -/
lemma wb_hx_deriv {N : ℕ} {ζ : ℝ → ℝ} {ε tf : ℝ} {γ : ℝ → Config N}
    (hsys : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _ => 0)) (l : Fin N) {u : ℝ} (hu : u ∈ Ioo 0 tf) :
    HasDerivAt (fun t => (γ t l).1) (γ u l).2 u :=
  (hsys.position l (mem_univ l) u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)

lemma wb_hv_deriv {N : ℕ} {ζ : ℝ → ℝ} {ε tf : ℝ} {γ : ℝ → Config N}
    (hsys : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _ => 0)) (l : Fin N) {u : ℝ} (hu : u ∈ Ioo 0 tf) :
    HasDerivAt (fun t => (γ t l).2) (wb_acc ζ ε (charge N) γ u l) u :=
  ((hsys.velocity l (mem_univ l) u (Ioo_subset_Icc_self hu)).congr_deriv (by simp [wb_acc])).hasDerivAt
    (Icc_mem_nhds hu.1 hu.2)

/-- The weight along the trajectory of `l`: its derivative on the interior. -/
lemma wb_phi_deriv {N : ℕ} {ζ : ℝ → ℝ} {ε tf : ℝ} {γ : ℝ → Config N}
    (hsys : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _ => 0)) {n : ℕ} (ℓ V : ℝ) (cc : Fin n → Phase)
    (spatial : Prop) (α : Fin n) (l : Fin N) (hG : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => wb_val wb_beta ℓ V cc spatial α p.1 p.2))
    {u : ℝ} (hu : u ∈ Ioo 0 tf) :
    HasDerivAt (fun t => wb_val wb_beta ℓ V cc spatial α t (γ t l))
      (fderiv ℝ (fun w : Pos => wb_val wb_beta ℓ V cc spatial α u ((γ u l).1, w)) (γ u l).2 (wb_acc ζ ε (charge N) γ u l)) u :=
  wb_traj_deriv hG (fun u x v s => wb_free_G ℓ V cc spatial α u x v s)
    (wb_hx_deriv hsys l hu) (wb_hv_deriv hsys l hu)

/-- The derivative along the trajectory is integrable on `[0, tf]`. -/
lemma wb_phi_int {N : ℕ} {ζ : ℝ → ℝ} {ε tf : ℝ} (hζ : ContinuousOn ζ (Ici 0)) (hε : 0 < ε) (hT : 0 ≤ tf)
    {γ : ℝ → Config N} (hsys : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _ => 0))
    {n : ℕ} (ℓ V : ℝ) (cc : Fin n → Phase) (spatial : Prop) (α : Fin n) (l : Fin N)
    (hG : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => wb_val wb_beta ℓ V cc spatial α p.1 p.2)) :
    IntervalIntegrable (fun u => fderiv ℝ (fun w : Pos => wb_val wb_beta ℓ V cc spatial α u ((γ u l).1, w))
      (γ u l).2 (wb_acc ζ ε (charge N) γ u l)) volume 0 tf := by
  have hdist : ∀ i j, i ≠ j → ∀ u ∈ Icc 0 tf, (γ u i).1 ≠ (γ u j).1 := fun i j hij u hu =>
    hsys.distinct u hu i (mem_univ i) j (mem_univ j) hij
  exact wb_cont_int hT (wb_fderiv_cont hG (wb_hx hsys l) (wb_hv hsys l)
    (wb_acc_cont hζ hε (fun i => wb_hx hsys i) hdist l))


/-- The weights are nonnegative. -/
theorem wb_val_nonneg' {n : ℕ} (ℓ V : ℝ) (c : Fin n → Phase) (spatial : Prop) (α : Fin n) (u : ℝ) (z : Phase) :
    0 ≤ wb_val wb_beta ℓ V c spatial α u z := by
  unfold wb_val
  apply mul_nonneg
  · split_ifs
    · exact (Real.exp_pos _).le
    · exact zero_le_one
  · exact (Real.exp_pos _).le

/-- Smoothness of a single weight in the velocity. -/
theorem wb_val_contDiff {n : ℕ} (ℓ V : ℝ) (c : Fin n → Phase) (spatial : Prop) (α : Fin n) (u : ℝ)
    (x : Pos) : ContDiff ℝ (⊤ : ℕ∞) (fun w : Pos => wb_val wb_beta ℓ V c spatial α u (x, w)) := by
  have hβ := wb_beta_contDiff
  unfold wb_val
  split_ifs <;> fun_prop

/-- The velocity derivative of the sum of the active weights is the sum of the derivatives. -/
theorem wb_bumps_Ag {n : ℕ} (ℓ V : ℝ) (c : Fin n → Phase) (t : Fin n → ℝ) (spatial : Prop)
    (u : ℝ) (x v F : Pos) :
    Work.Ag (bumps wb_beta ℓ V c t spatial) u x v F =
      ∑ α ∈ Finset.univ.filter (fun α => u < t α),
        fderiv ℝ (fun w : Pos => wb_val wb_beta ℓ V c spatial α u (x, w)) v F := by
  unfold Work.Ag
  have e : (fun w : Pos => bumps wb_beta ℓ V c t spatial u (x, w)) =
      fun w => ∑ α ∈ Finset.univ.filter (fun α => u < t α), wb_val wb_beta ℓ V c spatial α u (x, w) := by
    funext w
    exact wb_bumps_eq wb_beta ℓ V c t spatial u (x, w)
  rw [e]
  have hs : HasFDerivAt (fun w : Pos => ∑ α ∈ Finset.univ.filter (fun α => u < t α), wb_val wb_beta ℓ V c spatial α u (x, w))
      (∑ α ∈ Finset.univ.filter (fun α => u < t α), fderiv ℝ (fun w : Pos => wb_val wb_beta ℓ V c spatial α u (x, w)) v) v :=
    HasFDerivAt.fun_sum (fun α _ => ((wb_val_contDiff ℓ V c spatial α u x).differentiable (by simp) v).hasFDerivAt)
  rw [hs.fderiv]
  exact map_sum (ContinuousLinearMap.apply ℝ ℝ F) _ _

/-- The membership of `i` in the current set. -/
lemma wb_mem_eq {N : ℕ} (A : Finset (Fin N)) (entry : Fin N → ℝ) (u : ℝ) :
    Sparse.members A entry u = Finset.univ.filter (fun i => i ∈ A ∧ entry i ≤ u) := by
  ext i
  simp [Sparse.members]

lemma wb_meas_le (P : Prop) (a : ℝ) : MeasurableSet {u : ℝ | P ∧ a ≤ u} := by
  by_cases hP : P
  · have e : {u : ℝ | P ∧ a ≤ u} = Ici a := by
      ext u
      simp [hP]
    rw [e]
    exact measurableSet_Ici
  · have e : {u : ℝ | P ∧ a ≤ u} = ∅ := by
      ext u
      simp [hP]
    rw [e]
    exact MeasurableSet.empty

/-- The acceleration of `i` by the labels outside the current set, as a sum over all labels. -/
lemma wb_acc_ite {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (u : ℝ) (i : Fin N) :
    Work.acc ζ ε (Sparse.members A entry u) (γ u) i =
      ∑ j : Fin N, if ¬ (j ∈ A ∧ entry j ≤ u) then charge N • (if j = i then 0 else coreForce ζ ε ((γ u i).1 - (γ u j).1))
        else 0 := by
  unfold Work.acc
  simp only [Finset.smul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j = i
  · subst hj
    simp
  · by_cases hm : (j ∈ A ∧ entry j ≤ u)
    · simp [Sparse.members, hj, hm]
    · simp [Sparse.members, hj, hm]

/-- The external acceleration as a function of time is an integrable sum of indicators. -/
lemma wb_E_int {N : ℕ} {ζ : ℝ → ℝ} {ε tf : ℝ} (hζ : ContinuousOn ζ (Ici 0)) (hε : 0 < ε) (hT : 0 ≤ tf)
    {γ : ℝ → Config N} (hsys : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _ => 0))
    (A : Finset (Fin N)) (entry : Fin N → ℝ) (i : Fin N) :
    IntervalIntegrable (fun u => Work.acc ζ ε (Sparse.members A entry u) (γ u) i) volume 0 tf := by
  have hdist : ∀ i j, i ≠ j → ∀ u ∈ Icc 0 tf, (γ u i).1 ≠ (γ u j).1 := fun i j hij u hu =>
    hsys.distinct u hu i (mem_univ i) j (mem_univ j) hij
  have e : (fun u => Work.acc ζ ε (Sparse.members A entry u) (γ u) i) = fun u => ∑ j : Fin N,
      ({u : ℝ | ¬ (j ∈ A ∧ entry j ≤ u)}).indicator
        (fun u => charge N • (if j = i then 0 else coreForce ζ ε ((γ u i).1 - (γ u j).1))) u := by
    funext u
    rw [wb_acc_ite]
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
  rw [e]
  refine wb_sum_int _ _ (fun j _ => wb_ind_int ?_ (wb_cont_int hT ?_))
  · exact (wb_meas_le (j ∈ A) (entry j)).compl
  · by_cases hji : j = i
    · subst hji
      simpa using (continuousOn_const (c := (0 : Pos)) (s := Icc 0 tf))
    · simp only [hji, if_false]
      exact (wb_F_contOn hζ hε (fun k => wb_hx hsys k) hdist i j (Ne.symm hji)).const_smul (charge N)

/-- The sum of the external accelerations (norms) is integrable. -/
lemma wb_S_int {N : ℕ} {ζ : ℝ → ℝ} {ε tf : ℝ} (hζ : ContinuousOn ζ (Ici 0)) (hε : 0 < ε) (hT : 0 ≤ tf)
    {γ : ℝ → Config N} (hsys : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _ => 0))
    (A : Finset (Fin N)) (entry : Fin N → ℝ) :
    IntervalIntegrable (fun u => ∑ i ∈ Sparse.members A entry u,
      ‖Work.acc ζ ε (Sparse.members A entry u) (γ u) i‖) volume 0 tf := by
  have e : (fun u => ∑ i ∈ Sparse.members A entry u, ‖Work.acc ζ ε (Sparse.members A entry u) (γ u) i‖) =
      fun u => ∑ i : Fin N, ({u : ℝ | i ∈ A ∧ entry i ≤ u}).indicator
        (fun u => ‖Work.acc ζ ε (Sparse.members A entry u) (γ u) i‖) u := by
    funext u
    simp only [Set.indicator_apply, Set.mem_setOf_eq, wb_mem_eq A entry u, Finset.sum_filter]
  rw [e]
  exact wb_sum_int _ _ (fun i _ => wb_ind_int (wb_meas_le (i ∈ A) (entry i)) (wb_E_int hζ hε hT hsys A entry i).norm)


/-- The set on which the `(i, α, j)` term of the external work is active. -/
def wb_Q {N n : ℕ} (A : Finset (Fin N)) (entry : Fin N → ℝ) (t : Fin n → ℝ) (i : Fin N) (α : Fin n) (j : Fin N) :
    Set ℝ :=
  {u | ((i ∈ A ∧ entry i ≤ u) ∧ u < t α) ∧ ¬ (j ∈ A ∧ entry j ≤ u)}

/-- The `(i, α, j)` term of the external work. -/
noncomputable def wb_h {N n : ℕ} (ζ : ℝ → ℝ) (ε ℓ V : ℝ) (cc : Fin n → Phase) (spatial : Prop) (γ : ℝ → Config N)
    (i : Fin N) (α : Fin n) (j : Fin N) : ℝ → ℝ := fun u =>
  fderiv ℝ (fun w : Pos => wb_val wb_beta ℓ V cc spatial α u ((γ u i).1, w)) (γ u i).2
    (charge N • (if j = i then 0 else coreForce ζ ε ((γ u i).1 - (γ u j).1)))

/-- The internal and external work at time `u` as a triple sum of indicators. -/
lemma wb_X_rep {N n : ℕ} (ζ : ℝ → ℝ) (ε ℓ V : ℝ) (cc : Fin n → Phase) (spatial : Prop) (t : Fin n → ℝ)
    (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (u : ℝ) :
    ∑ i ∈ Sparse.members A entry u, Work.Ag (bumps wb_beta ℓ V cc t spatial) u (γ u i).1 (γ u i).2
        (Work.acc ζ ε (Sparse.members A entry u) (γ u) i) =
      ∑ i : Fin N, ∑ α : Fin n, ∑ j : Fin N,
        (wb_Q A entry t i α j).indicator (wb_h ζ ε ℓ V cc spatial γ i α j) u := by
  have key : ∀ (L : Pos →L[ℝ] ℝ) (p : Prop) [Decidable p] (w : Pos),
      L (if p then w else 0) = if p then L w else 0 := by
    intro L p _ w
    split_ifs <;> simp
  simp only [wb_bumps_Ag, wb_acc_ite]
  simp only [wb_mem_eq A entry u, map_sum, key, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ A ∧ entry i ≤ u
  · simp only [hi, true_and, if_true]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    by_cases hα : u < t α
    · rw [if_pos hα]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ A ∧ entry j ≤ u <;> by_cases hji : j = i <;>
        simp [wb_Q, wb_h, Set.indicator_apply, hi, hα, hj, hji]
    · simp [wb_Q, wb_h, Set.indicator_apply, hi, hα]
  · simp [wb_Q, wb_h, hi]

lemma wb_Q_meas {N n : ℕ} (A : Finset (Fin N)) (entry : Fin N → ℝ) (t : Fin n → ℝ) (i : Fin N) (α : Fin n)
    (j : Fin N) : MeasurableSet (wb_Q A entry t i α j) :=
  (((wb_meas_le (i ∈ A) (entry i)).inter measurableSet_Iio).inter (wb_meas_le (j ∈ A) (entry j)).compl)

/-- The internal and external work is an integrable function of time on `[0, tf]`. -/
lemma wb_X_int {N n : ℕ} {ζ : ℝ → ℝ} {ε ℓ V tf : ℝ} (hζ : ContinuousOn ζ (Ici 0)) (hε : 0 < ε) (hT : 0 ≤ tf)
    {γ : ℝ → Config N} (hsys : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _ => 0))
    (cc : Fin n → Phase) (spatial : Prop) (t : Fin n → ℝ) (A : Finset (Fin N)) (entry : Fin N → ℝ) :
    IntervalIntegrable (fun u => ∑ i ∈ Sparse.members A entry u, Work.Ag (bumps wb_beta ℓ V cc t spatial) u
      (γ u i).1 (γ u i).2 (Work.acc ζ ε (Sparse.members A entry u) (γ u) i)) volume 0 tf := by
  have hdist : ∀ i j, i ≠ j → ∀ u ∈ Icc 0 tf, (γ u i).1 ≠ (γ u j).1 := fun i j hij u hu =>
    hsys.distinct u hu i (mem_univ i) j (mem_univ j) hij
  have hh : ∀ i α j, ContinuousOn (wb_h ζ ε ℓ V cc spatial γ i α j) (Icc 0 tf) := by
    intro i α j
    by_cases hji : j = i
    · have e0 : wb_h ζ ε ℓ V cc spatial γ i α j = fun _ => 0 := by
        funext u
        simp [wb_h, hji]
      rw [e0]
      exact continuousOn_const
    · have e1 : wb_h ζ ε ℓ V cc spatial γ i α j = fun u =>
          fderiv ℝ (fun w : Pos => wb_val wb_beta ℓ V cc spatial α u ((γ u i).1, w)) (γ u i).2
            (charge N • coreForce ζ ε ((γ u i).1 - (γ u j).1)) := by
        funext u
        simp [wb_h, hji]
      rw [e1]
      exact wb_fderiv_cont (wb_G_cd ℓ V cc spatial α) (wb_hx hsys i) (wb_hv hsys i)
        ((wb_F_contOn hζ hε (fun k => wb_hx hsys k) hdist i j (Ne.symm hji)).const_smul (charge N))
  have e : (fun u => ∑ i ∈ Sparse.members A entry u, Work.Ag (bumps wb_beta ℓ V cc t spatial) u
      (γ u i).1 (γ u i).2 (Work.acc ζ ε (Sparse.members A entry u) (γ u) i)) =
      fun u => ∑ i : Fin N, ∑ α : Fin n, ∑ j : Fin N,
        (wb_Q A entry t i α j).indicator (wb_h ζ ε ℓ V cc spatial γ i α j) u :=
    funext (fun u => wb_X_rep ζ ε ℓ V cc spatial t A entry γ u)
  rw [e]
  exact wb_sum_int _ _ (fun i _ => wb_sum_int _ _ (fun α _ => wb_sum_int _ _ (fun j _ =>
    wb_ind_int (wb_Q_meas A entry t i α j) (wb_cont_int hT (hh i α j)))))

/-- The velocity bound of the active weights: the external part of the work per unit of `F`. -/
lemma wb_Ag_bound {n : ℕ} (ℓ V B Cb tf : ℝ) (cc : Fin n → Phase) (t : Fin n → ℝ) (spatial : Prop)
    (hV : 0 < V) (hCb : 0 ≤ Cb) (hB : 0 ≤ B)
    (hsum : ∀ (u : ℝ) (z : Phase), ∑ α, wb_val wb_beta ℓ V cc spatial α u z ≤ B)
    (hgrad : ∀ α, ∀ u ∈ Icc 0 tf, ∀ x v, ‖fderiv ℝ (fun v => wb_val wb_beta ℓ V cc spatial α u (x, v)) v‖ ≤
        Cb / V * wb_val wb_beta ℓ V cc spatial α u (x, v))
    {u : ℝ} (hu : u ∈ Icc 0 tf) (x v F : Pos) :
    ‖Work.Ag (bumps wb_beta ℓ V cc t spatial) u x v F‖ ≤ Cb / V * B * ‖F‖ := by
  rw [wb_bumps_Ag]
  have hc : 0 ≤ Cb / V := div_nonneg hCb hV.le
  calc _ ≤ ∑ α ∈ Finset.univ.filter (fun α => u < t α),
        ‖fderiv ℝ (fun w : Pos => wb_val wb_beta ℓ V cc spatial α u (x, w)) v F‖ := norm_sum_le _ _
    _ ≤ ∑ α ∈ Finset.univ.filter (fun α => u < t α), (Cb / V * wb_val wb_beta ℓ V cc spatial α u (x, v)) * ‖F‖ := by
        refine Finset.sum_le_sum (fun α _ => ?_)
        exact (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun w : Pos => wb_val wb_beta ℓ V cc spatial α u (x, w)) v) F).trans
          (mul_le_mul_of_nonneg_right (hgrad α u hu x v) (norm_nonneg F))
    _ = Cb / V * (∑ α ∈ Finset.univ.filter (fun α => u < t α), wb_val wb_beta ℓ V cc spatial α u (x, v)) * ‖F‖ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ Cb / V * B * ‖F‖ := by
        have h1 : ∑ α ∈ Finset.univ.filter (fun α => u < t α), wb_val wb_beta ℓ V cc spatial α u (x, v) ≤ B :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun α _ _ => wb_val_nonneg' ℓ V cc spatial α u (x, v))).trans (hsum u (x, v))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc) (norm_nonneg F)

/-- The pointwise bound of the external part of the work by the sum of the norms of the external accelerations. -/
lemma wb_X_bound {N n : ℕ} (ℓ V B Cb tf : ℝ) (cc : Fin n → Phase) (t : Fin n → ℝ) (spatial : Prop)
    (hV : 0 < V) (hCb : 0 ≤ Cb) (hB : 0 ≤ B)
    (hsum : ∀ (u : ℝ) (z : Phase), ∑ α, wb_val wb_beta ℓ V cc spatial α u z ≤ B)
    (hgrad : ∀ α, ∀ u ∈ Icc 0 tf, ∀ x v, ‖fderiv ℝ (fun v => wb_val wb_beta ℓ V cc spatial α u (x, v)) v‖ ≤
        Cb / V * wb_val wb_beta ℓ V cc spatial α u (x, v))
    {ζ : ℝ → ℝ} {ε : ℝ} {γ : ℝ → Config N} (A : Finset (Fin N)) (entry : Fin N → ℝ) {u : ℝ} (hu : u ∈ Icc 0 tf) :
    ∑ i ∈ Sparse.members A entry u, Work.Ag (bumps wb_beta ℓ V cc t spatial) u (γ u i).1 (γ u i).2
        (Work.acc ζ ε (Sparse.members A entry u) (γ u) i) ≤
      Cb / V * B * ∑ i ∈ Sparse.members A entry u, ‖Work.acc ζ ε (Sparse.members A entry u) (γ u) i‖ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  exact (Real.le_norm_self _).trans (wb_Ag_bound ℓ V B Cb tf cc t spatial hV hCb hB hsum hgrad hu _ _ _)

end ChaosF.Proofs
