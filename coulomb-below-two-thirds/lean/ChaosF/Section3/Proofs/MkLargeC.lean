module

public import ChaosF.Section3.Proofs.MkLargeB
public import ChaosF.Section3.Proofs.HistoryCont
public import ChaosF.Section3.Proofs.VelC3
public import ChaosF.Section3.Proofs.VelC4

/-! # Part F, Section 3: the large-centre estimates, the balance of a family of spatial-velocity bumps (FILE MkLargeC, prefix `mkl_`)

* `mkl_hint`: the exterior acceleration `Σ_{i∈A} ‖Work.acc ζ ε A (γ u) i‖` is interval integrable on `[0,T]`
  (continuity of the Coulomb force at distinct positions).
* `mkl_G_cont`, `mkl_G_add`, `mkl_fderiv_b`: the integrand `mkl_G` is continuous and additive in the acceleration, and it is
  the derivative in the velocity of the bump `mkl_b`.
* `mkl_G_zero_of_not_act`, `mkl_active_unique`, `mkl_G_sum_le`: at a given time and phase point at most one centre `α` of a
  `100`-separated family is active (both arguments of its bump in `[-10, 10]`), so the sum over centres of the velocity
  derivatives is at most `2 L / U` times the acceleration.
* `mkl_zb_pairs`: the pair form of the internal work, with a label-dependent gradient. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The exterior acceleration of a label of `A` is continuous on `[0, T]` (positions distinct). -/
lemma mkl_acc_cont {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {ε T : ℝ} (hε : 0 < ε) {γ : ℝ → Config N}
    {f : ℝ → Fin N → Pos} (hsys : Sparse.IsSystem ζ ε Finset.univ 0 T γ f) (A : Finset (Fin N)) (i : Fin N) :
    ContinuousOn (fun u => Work.acc ζ ε A (γ u) i) (Icc 0 T) := by
  unfold Work.acc
  have hsum : ContinuousOn (fun u => ∑ l ∈ Finset.univ.filter (fun l => l ∉ A ∧ l ≠ i),
      coreForce ζ ε ((γ u i).1 - (γ u l).1)) (Icc 0 T) := by
    refine continuousOn_finsetSum _ (fun l hl => ?_)
    have hli : l ≠ i := (Finset.mem_filter.1 hl).2.2
    intro u hu
    have hx : (γ u i).1 - (γ u l).1 ≠ 0 :=
      sub_ne_zero.2 (hsys.distinct u hu i (Finset.mem_univ _) l (Finset.mem_univ _) hli.symm)
    have h1 : ContinuousWithinAt (fun s => (γ s i).1 - (γ s l).1) (Icc 0 T) u :=
      ((hsys.position i (Finset.mem_univ _) u hu).continuousWithinAt).sub
        ((hsys.position l (Finset.mem_univ _) u hu).continuousWithinAt)
    exact ContinuousAt.comp_continuousWithinAt (g := coreForce ζ ε) (f := fun s => (γ s i).1 - (γ s l).1)
      (x := u) (coreForce_contAt hζ hε hx) h1
  exact hsum.const_smul (charge N)

/-- The exterior bound of the integrand is interval integrable on `[0, T]`. -/
lemma mkl_hint {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} (hsys : Sparse.IsSystem ζ ε Finset.univ 0 T γ f)
    (A : Finset (Fin N)) :
    IntervalIntegrable (fun u => ∑ i ∈ A, ‖Work.acc ζ ε A (γ u) i‖) volume 0 T := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hT]
  exact continuousOn_finsetSum _ (fun i _ => (mkl_acc_cont hζ hε hsys A i).norm)

/-- The integrand `mkl_G` (defined in `MkLargeB`) is continuous on `[0, T]`. -/
lemma mkl_G_cont (Λ U : ℝ) (y w : Pos) {x v a : ℝ → Pos} {T : ℝ} (hxc : ContinuousOn x (Icc 0 T))
    (hvc : ContinuousOn v (Icc 0 T)) (hac : ContinuousOn a (Icc 0 T)) :
    ContinuousOn (mkl_G Λ U y w x v a) (Icc 0 T) := by
  have hsm : ContinuousOn (fun u => u • v u) (Icc 0 T) := continuousOn_id.smul hvc
  have hg1c : ContinuousOn (fun u => Λ⁻¹ • (x u - u • v u - y)) (Icc 0 T) :=
    ((hxc.sub hsm).sub continuousOn_const).const_smul Λ⁻¹
  have hg2c : ContinuousOn (fun u => U⁻¹ • (v u - w)) (Icc 0 T) :=
    (hvc.sub continuousOn_const).const_smul U⁻¹
  have hd1 : ContinuousOn (fun u => fderiv ℝ vlc_psi (Λ⁻¹ • (x u - u • v u - y))) (Icc 0 T) :=
    (vlc_psi_contDiff.continuous_fderiv (by simp)).comp_continuousOn hg1c
  have hd2 : ContinuousOn (fun u => fderiv ℝ vlc_psi (U⁻¹ • (v u - w))) (Icc 0 T) :=
    (vlc_psi_contDiff.continuous_fderiv (by simp)).comp_continuousOn hg2c
  have hsa : ContinuousOn (fun u => u • a u) (Icc 0 T) := continuousOn_id.smul hac
  have hla : ContinuousOn (fun u => Λ⁻¹ • (-(u • a u))) (Icc 0 T) := hsa.neg.const_smul Λ⁻¹
  have hua : ContinuousOn (fun u => U⁻¹ • a u) (Icc 0 T) := hac.const_smul U⁻¹
  have t1 : ContinuousOn (fun u => fderiv ℝ vlc_psi (Λ⁻¹ • (x u - u • v u - y)) (Λ⁻¹ • (-(u • a u))))
      (Icc 0 T) := hd1.clm_apply hla
  have t2 : ContinuousOn (fun u => fderiv ℝ vlc_psi (U⁻¹ • (v u - w)) (U⁻¹ • a u)) (Icc 0 T) :=
    hd2.clm_apply hua
  have p1 : ContinuousOn (fun u => vlc_psi (Λ⁻¹ • (x u - u • v u - y))) (Icc 0 T) :=
    vlc_psi_contDiff.continuous.comp_continuousOn hg1c
  have p2 : ContinuousOn (fun u => vlc_psi (U⁻¹ • (v u - w))) (Icc 0 T) :=
    vlc_psi_contDiff.continuous.comp_continuousOn hg2c
  exact (t1.mul p2).add (p1.mul t2)

/-- The integrand vanishes when one of the two arguments of the bump lies outside the ball of radius `10`. -/
lemma mkl_G_zero_of_not_act {Λ U : ℝ} (y w : Pos) (x v a : ℝ → Pos) (u : ℝ)
    (h : ¬ (‖Λ⁻¹ • (x u - u • v u - y)‖ ≤ 10 ∧ ‖U⁻¹ • (v u - w)‖ ≤ 10)) :
    mkl_G Λ U y w x v a u = 0 := by
  unfold mkl_G
  by_cases h1 : 10 < ‖Λ⁻¹ • (x u - u • v u - y)‖
  · rw [vlc_fderiv_zero h1, vlc_psi_zero h1.le]
    simp
  · have h2 : 10 < ‖U⁻¹ • (v u - w)‖ := by
      by_contra h2
      exact h ⟨not_lt.1 h1, not_lt.1 h2⟩
    rw [vlc_fderiv_zero h2, vlc_psi_zero h2.le]
    simp

/-- Two centres of a `100`-separated family cannot both be active at a phase point. -/
lemma mkl_active_unique {ι : Type*} {Λ U : ℝ} (hΛ : 0 < Λ) (hU : 0 < U) (y w : ι → Pos)
    (hsep : ∀ α β, α ≠ β → 100 ≤ max (‖y α - y β‖ / Λ) (‖w α - w β‖ / U))
    (x v : Pos) (u : ℝ) {α β : ι} (hab : α ≠ β)
    (hα : ‖Λ⁻¹ • (x - u • v - y α)‖ ≤ 10 ∧ ‖U⁻¹ • (v - w α)‖ ≤ 10)
    (hβ : ‖Λ⁻¹ • (x - u • v - y β)‖ ≤ 10 ∧ ‖U⁻¹ • (v - w β)‖ ≤ 10) : False := by
  have hy : y α - y β = Λ • ((Λ⁻¹ • (x - u • v - y β)) - (Λ⁻¹ • (x - u • v - y α))) := by
    rw [smul_sub, smul_inv_smul₀ hΛ.ne', smul_inv_smul₀ hΛ.ne']
    abel
  have hw : w α - w β = U • ((U⁻¹ • (v - w β)) - (U⁻¹ • (v - w α))) := by
    rw [smul_sub, smul_inv_smul₀ hU.ne', smul_inv_smul₀ hU.ne']
    abel
  have hy20 : ‖y α - y β‖ / Λ ≤ 20 := by
    rw [hy, norm_smul, Real.norm_of_nonneg hΛ.le, mul_div_cancel_left₀ _ hΛ.ne']
    linarith [norm_sub_le (Λ⁻¹ • (x - u • v - y β)) (Λ⁻¹ • (x - u • v - y α)), hα.1, hβ.1]
  have hw20 : ‖w α - w β‖ / U ≤ 20 := by
    rw [hw, norm_smul, Real.norm_of_nonneg hU.le, mul_div_cancel_left₀ _ hU.ne']
    linarith [norm_sub_le (U⁻¹ • (v - w β)) (U⁻¹ • (v - w α)), hα.2, hβ.2]
  have := hsep α β hab
  have hmax : max (‖y α - y β‖ / Λ) (‖w α - w β‖ / U) ≤ 20 := max_le hy20 hw20
  linarith

/-- The sum over a `100`-separated family of the velocity derivatives of the bumps is bounded by `2 L / U |a|`. -/
lemma mkl_G_sum_le {ι : Type*} {L Λ U : ℝ} (hL : ∀ x : Pos, ‖fderiv ℝ vlc_psi x‖ ≤ L) (hΛ : 0 < Λ) (hU : 0 < U)
    (y w : ι → Pos) (hsep : ∀ α β, α ≠ β → 100 ≤ max (‖y α - y β‖ / Λ) (‖w α - w β‖ / U))
    (S : Finset ι) (x v a : ℝ → Pos) {u : ℝ} (hu0 : 0 ≤ u) (huΛ : u ≤ Λ / U) :
    |∑ α ∈ S, mkl_G Λ U (y α) (w α) x v a u| ≤ 2 * L / U * ‖a u‖ := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  set M := 2 * L / U * ‖a u‖ with hM
  have hM0 : 0 ≤ M := by
    rw [hM]; exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hL0) hU.le) (norm_nonneg _)
  let act : ι → Prop := fun α => ‖Λ⁻¹ • (x u - u • v u - y α)‖ ≤ 10 ∧ ‖U⁻¹ • (v u - w α)‖ ≤ 10
  have hterm : ∀ α ∈ S, |mkl_G Λ U (y α) (w α) x v a u| ≤ M * (if act α then 1 else 0) := by
    intro α _
    by_cases hα : act α
    · rw [if_pos hα, mul_one]
      exact mkl_G_le hL hΛ hU (y α) (w α) x v a hu0 huΛ
    · rw [if_neg hα, mul_zero, mkl_G_zero_of_not_act (y α) (w α) x v a u hα]
      simp
  have hcard : (∑ α ∈ S, (if act α then (1 : ℝ) else 0)) ≤ 1 := by
    rw [Finset.sum_boole]
    have hc : (S.filter act).card ≤ 1 := by
      refine Finset.card_le_one.2 (fun α hα β hβ => ?_)
      by_contra hne
      exact mkl_active_unique hΛ hU y w hsep (x u) (v u) u hne
        (Finset.mem_filter.1 hα).2 (Finset.mem_filter.1 hβ).2
    exact_mod_cast hc
  calc |∑ α ∈ S, mkl_G Λ U (y α) (w α) x v a u| ≤ ∑ α ∈ S, |mkl_G Λ U (y α) (w α) x v a u| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ α ∈ S, M * (if act α then 1 else 0) := Finset.sum_le_sum hterm
    _ = M * ∑ α ∈ S, (if act α then (1 : ℝ) else 0) := by rw [Finset.mul_sum]
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hcard hM0
    _ = M := mul_one M

/-- The integrand is additive in the acceleration. -/
lemma mkl_G_add (Λ U : ℝ) (y w : Pos) (x v a₁ a₂ : ℝ → Pos) (u : ℝ) :
    mkl_G Λ U y w x v (fun s => a₁ s + a₂ s) u = mkl_G Λ U y w x v a₁ u + mkl_G Λ U y w x v a₂ u := by
  unfold mkl_G
  simp only [smul_add, smul_neg, neg_add, map_add]
  ring

/-- The velocity derivative of the bump `mkl_b` in the direction `a` is `mkl_G` at the point. -/
lemma mkl_fderiv_b (Λ U : ℝ) (y w : Pos) (x : Pos) (u : ℝ) (v a : Pos) :
    fderiv ℝ (fun v => mkl_b Λ U y w u (x, v)) v a =
      fderiv ℝ vlc_psi (Λ⁻¹ • (x - u • v - y)) (Λ⁻¹ • (-(u • a))) * vlc_psi (U⁻¹ • (v - w)) +
        vlc_psi (Λ⁻¹ • (x - u • v - y)) * fderiv ℝ vlc_psi (U⁻¹ • (v - w)) (U⁻¹ • a) := by
  have hA : HasFDerivAt (fun v : Pos => Λ⁻¹ • (x - u • v - y))
      ((Λ⁻¹ * (-u)) • (ContinuousLinearMap.id ℝ Pos : Pos →L[ℝ] Pos)) v := by
    have := ((((hasFDerivAt_id (𝕜 := ℝ) v).const_smul u).const_sub x).sub_const y).const_smul Λ⁻¹
    convert this using 1
    · funext b
      simp [Pi.smul_apply]
    · module
  have hB : HasFDerivAt (fun v : Pos => U⁻¹ • (v - w)) (U⁻¹ • (ContinuousLinearMap.id ℝ Pos : Pos →L[ℝ] Pos)) v := by
    have := (((hasFDerivAt_id (𝕜 := ℝ) v).sub_const w).const_smul U⁻¹)
    convert this using 1
    all_goals (try (funext b; simp [Pi.smul_apply]))
  have hψ1 := (((vlc_psi_contDiff.differentiable (by simp)) _).hasFDerivAt).comp v hA
  have hψ2 := (((vlc_psi_contDiff.differentiable (by simp)) _).hasFDerivAt).comp v hB
  have hm := hψ1.mul hψ2
  have e1 : (Λ⁻¹ * -u) • a = Λ⁻¹ • -(u • a) := by rw [mul_smul, neg_smul]
  show fderiv ℝ ((vlc_psi ∘ fun v => Λ⁻¹ • (x - u • v - y)) * (vlc_psi ∘ fun v => U⁻¹ • (v - w))) v a = _
  rw [hm.fderiv]
  simp
  ring

/-- The integral over `[0, τ]` is the integral over `[0, t]` of the indicator of `u < τ`. -/
lemma mkl_int_ite {g : ℝ → ℝ} {t τ : ℝ} (hτ : τ ∈ Icc 0 t) (hg : ContinuousOn g (Icc 0 t)) :
    ∫ u in (0 : ℝ)..τ, g u = ∫ u in (0 : ℝ)..t, (if u ∈ Iio τ then g u else 0) := by
  have ht : 0 ≤ t := hτ.1.trans hτ.2
  have hae : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ τ := ae_iff.2 (by simp)
  have hI := vlc_ite_int (P := Iio τ) ht measurableSet_Iio hg
  have hm : τ ∈ uIcc 0 t := by rw [uIcc_of_le ht]; exact hτ
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hI.mono_set (uIcc_subset_uIcc left_mem_uIcc hm)) (hI.mono_set (uIcc_subset_uIcc hm right_mem_uIcc))
  rw [← hsplit]
  have h1 : ∫ u in (0 : ℝ)..τ, (if u ∈ Iio τ then g u else 0) = ∫ u in (0 : ℝ)..τ, g u := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with u hu hu'
    rw [uIoc_of_le hτ.1] at hu'
    have hlt : u < τ := lt_of_le_of_ne hu'.2 hu
    simp [hlt]
  have h2 : ∫ u in τ..t, (if u ∈ Iio τ then g u else 0) = 0 := by
    have : EqOn (fun u => if u ∈ Iio τ then g u else 0) (fun _ => 0) (uIcc τ t) := by
      intro u hu
      rw [uIcc_of_le hτ.2] at hu
      simp [not_lt.2 hu.1]
    rw [intervalIntegral.integral_congr this]
    simp
  rw [h1, h2, add_zero]

/-- The coulomb force on a label from a set `S` of other labels is continuous on `[0, T]`. -/
lemma mkl_force_cont {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {ε T : ℝ} (hε : 0 < ε) {γ : ℝ → Config N}
    {f : ℝ → Fin N → Pos} (hsys : Sparse.IsSystem ζ ε Finset.univ 0 T γ f) (S : Finset (Fin N)) (i : Fin N)
    (hS : ∀ j ∈ S, j ≠ i) :
    ContinuousOn (fun u => charge N • ∑ j ∈ S, coreForce ζ ε ((γ u i).1 - (γ u j).1)) (Icc 0 T) := by
  have hsum : ContinuousOn (fun u => ∑ j ∈ S, coreForce ζ ε ((γ u i).1 - (γ u j).1)) (Icc 0 T) := by
    refine continuousOn_finsetSum _ (fun j hj => ?_)
    have hji : j ≠ i := hS j hj
    intro u hu
    have hx : (γ u i).1 - (γ u j).1 ≠ 0 :=
      sub_ne_zero.2 (hsys.distinct u hu i (Finset.mem_univ _) j (Finset.mem_univ _) hji.symm)
    have h1 : ContinuousWithinAt (fun s => (γ s i).1 - (γ s j).1) (Icc 0 T) u :=
      ((hsys.position i (Finset.mem_univ _) u hu).continuousWithinAt).sub
        ((hsys.position j (Finset.mem_univ _) u hu).continuousWithinAt)
    exact ContinuousAt.comp_continuousWithinAt (g := coreForce ζ ε) (f := fun s => (γ s i).1 - (γ s j).1)
      (x := u) (coreForce_contAt hζ hε hx) h1
  exact hsum.const_smul (charge N)

/-- The bump sum over the active centres of a fixed time is the bump of `Work.bumps`. -/
lemma mkl_bumps_eq {n : ℕ} {Λ U : ℝ} (c : Fin n → Phase) (τ : Fin n → ℝ) (u : ℝ) (x v : Pos) :
    Work.bumps vlc_psi (Λ / 2) U c τ True u (x, v) =
      ∑ α ∈ Finset.univ.filter (fun α => u < τ α), mkl_b Λ U (c α).1 (c α).2 u (x, v) := by
  have h2 : (2 : ℝ) * (Λ / 2) = Λ := by ring
  unfold Work.bumps mkl_b
  simp only [h2, if_true]

/-- The sum over the bumps of the velocity derivatives is the derivative of the sum. -/
lemma mkl_fderiv_sum {n : ℕ} {Λ U : ℝ} (y w : Fin n → Pos) (F : Finset (Fin n)) (x : Pos) (u : ℝ) (v a : Pos) :
    fderiv ℝ (fun v => ∑ α ∈ F, mkl_b Λ U (y α) (w α) u (x, v)) v a =
      ∑ α ∈ F, fderiv ℝ (fun v => mkl_b Λ U (y α) (w α) u (x, v)) v a := by
  have hdiff : ∀ α ∈ F, DifferentiableAt ℝ (fun v => mkl_b Λ U (y α) (w α) u (x, v)) v := by
    intro α _
    have hA : DifferentiableAt ℝ (fun v : Pos => Λ⁻¹ • (x - u • v - y α)) v := by fun_prop
    have hB : DifferentiableAt ℝ (fun v : Pos => U⁻¹ • (v - w α)) v := by fun_prop
    exact (((vlc_psi_contDiff.differentiable (by simp)) _).comp v hA).mul
      (((vlc_psi_contDiff.differentiable (by simp)) _).comp v hB)
  have hfun : (fun v => ∑ α ∈ F, mkl_b Λ U (y α) (w α) u (x, v)) =
      ∑ α ∈ F, (fun v => mkl_b Λ U (y α) (w α) u (x, v)) := by
    funext v'
    simp [Finset.sum_apply]
  rw [hfun, (HasFDerivAt.sum (fun α hα => (hdiff α hα).hasFDerivAt)).fderiv]
  simp [Finset.sum_apply]

/-- The pair form of the internal work, with a gradient depending on the label. -/
lemma mkl_zb_pairs {ι : Type*} [LinearOrder ι] (S : Finset ι) (g : ι → Pos) (F : ι → ι → Pos)
    (hF : ∀ i j, F j i = -F i j) (hF0 : ∀ i, F i i = 0) :
    ∑ i ∈ S, ∑ j ∈ S, inner ℝ (F i j) (g i) =
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), inner ℝ (F i j) (g i - g j) := by
  rw [vlc_sum_pairs S (fun i j => inner ℝ (F i j) (g i)) (fun i => by simp [hF0])]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  show inner ℝ (F i j) (g i) + inner ℝ (F j i) (g j) = inner ℝ (F i j) (g i - g j)
  rw [hF i j, inner_neg_left, inner_sub_right]
  ring

/-- The force of the labels of `S` on the label `i`, as in `Work.acc` and the velocity of `Sparse.IsSystem`. -/
noncomputable def mkl_int (ζ : ℝ → ℝ) (ε : ℝ) (S : Finset (Fin N)) (γ : ℝ → Config N) (i : Fin N) (u : ℝ) : Pos :=
  charge N • ∑ j ∈ S, coreForce ζ ε ((γ u i).1 - (γ u j).1)

/-- At most one centre of a separated family is active at a point: the sum of the bumps is at most one. -/
lemma mkl_b_sum_le {ι : Type*} {Λ U : ℝ} (hΛ : 0 < Λ) (hU : 0 < U) (y w : ι → Pos)
    (hsep : ∀ α β, α ≠ β → 100 ≤ max (‖y α - y β‖ / Λ) (‖w α - w β‖ / U))
    (S : Finset ι) (u : ℝ) (z : Phase) : ∑ α ∈ S, mkl_b Λ U (y α) (w α) u z ≤ 1 := by
  have hterm : ∀ α ∈ S, mkl_b Λ U (y α) (w α) u z ≤
      (if (‖Λ⁻¹ • (z.1 - u • z.2 - y α)‖ ≤ 10 ∧ ‖U⁻¹ • (z.2 - w α)‖ ≤ 10) then 1 else 0) := by
    intro α _
    by_cases hα : (‖Λ⁻¹ • (z.1 - u • z.2 - y α)‖ ≤ 10 ∧ ‖U⁻¹ • (z.2 - w α)‖ ≤ 10)
    · rw [if_pos hα]; exact (mkl_b_range Λ U (y α) (w α) u z).2
    · rw [if_neg hα]
      by_cases h1 : 10 < ‖Λ⁻¹ • (z.1 - u • z.2 - y α)‖
      · rw [mkl_b, vlc_psi_zero h1.le, zero_mul]
      · have h2 : 10 < ‖U⁻¹ • (z.2 - w α)‖ := by
          by_contra h2
          exact hα ⟨not_lt.1 h1, not_lt.1 h2⟩
        rw [mkl_b, vlc_psi_zero h2.le, mul_zero]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_boole]
  have hc : (S.filter (fun α => ‖Λ⁻¹ • (z.1 - u • z.2 - y α)‖ ≤ 10 ∧ ‖U⁻¹ • (z.2 - w α)‖ ≤ 10)).card ≤ 1 := by
    refine Finset.card_le_one.2 (fun α hα β hβ => ?_)
    by_contra hne
    exact mkl_active_unique hΛ hU y w hsep z.1 z.2 u hne (Finset.mem_filter.1 hα).2 (Finset.mem_filter.1 hβ).2
  exact_mod_cast hc

/-- The sum over the labels of the exterior bounds of the velocity derivatives of the active bumps. -/
lemma mkl_ext_bound {ζ : ℝ → ℝ} {ε L Λ U : ℝ} {n : ℕ} (hL : ∀ x : Pos, ‖fderiv ℝ vlc_psi x‖ ≤ L) (hΛ : 0 < Λ)
    (hU : 0 < U) (c : Fin n → Phase) (τ : Fin n → ℝ)
    (hsep : ∀ α β, α ≠ β → 100 ≤ max (‖(c α).1 - (c β).1‖ / Λ) (‖(c α).2 - (c β).2‖ / U))
    (A : Finset (Fin N)) (γ : ℝ → Config N) {u : ℝ} (hu0 : 0 ≤ u) (huΛ : u ≤ Λ / U) :
    |∑ i ∈ A, ∑ α, (if u ∈ Iio (τ α) then mkl_G Λ U (c α).1 (c α).2 (fun s => (γ s i).1) (fun s => (γ s i).2)
        (fun s => Work.acc ζ ε A (γ s) i) u else 0)| ≤ 2 * L / U * ∑ i ∈ A, ‖Work.acc ζ ε A (γ u) i‖ := by
  have hpt : ∀ i ∈ A, |∑ α, (if u ∈ Iio (τ α) then mkl_G Λ U (c α).1 (c α).2 (fun s => (γ s i).1)
      (fun s => (γ s i).2) (fun s => Work.acc ζ ε A (γ s) i) u else 0)| ≤ 2 * L / U * ‖Work.acc ζ ε A (γ u) i‖ := by
    intro i _
    have h := mkl_G_sum_le hL hΛ hU (fun α => (c α).1) (fun α => (c α).2) hsep (Finset.univ.filter (fun α => u < τ α))
      (fun s => (γ s i).1) (fun s => (γ s i).2) (fun s => Work.acc ζ ε A (γ s) i) hu0 huΛ
    have e : ∑ α, (if u ∈ Iio (τ α) then mkl_G Λ U (c α).1 (c α).2 (fun s => (γ s i).1) (fun s => (γ s i).2)
        (fun s => Work.acc ζ ε A (γ s) i) u else 0) =
        ∑ α ∈ Finset.univ.filter (fun α => u < τ α), mkl_G Λ U (c α).1 (c α).2 (fun s => (γ s i).1)
          (fun s => (γ s i).2) (fun s => Work.acc ζ ε A (γ s) i) u := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun α _ => by simp only [Set.mem_Iio])
    rw [e]
    exact h
  calc _ ≤ ∑ i ∈ A, |∑ α, (if u ∈ Iio (τ α) then mkl_G Λ U (c α).1 (c α).2 (fun s => (γ s i).1)
        (fun s => (γ s i).2) (fun s => Work.acc ζ ε A (γ s) i) u else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ A, 2 * L / U * ‖Work.acc ζ ε A (γ u) i‖ := Finset.sum_le_sum hpt
    _ = _ := by rw [Finset.mul_sum]

end ChaosF.Proofs
