module
public import RepulsiveChaos.Stress.Rest.Removable.TransitionGatedScalar

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal
open StressChord

theorem frozenScoreAt_subSum {n m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (β : Fin m → Phase → ℝ)
    (hβ : ∀ α, ContDiff ℝ 3 (β α)) (S : Finset (Fin m)) (a : StressPaths n)
    (i j : Fin n) (z : Pos) (t u : ℝ) :
    frozenScoreAt (subSum Tn c β S) a i j z t u =
      ∑ α ∈ S,frozenScoreAt (bumpIn Tn (c α) (β α)) a i j z t u := by
  unfold frozenScoreAt
  rw [velHess_subSum_eq Tn c β hβ]
  simp [clm_sum_apply_gen,inner_sum,Finset.mul_sum]

theorem frozenScoreDot_subSum {n m : ℕ} (p : StressParams) (Tn : ℝ) (c : Fin m → Phase)
    (β : Fin m → Phase → ℝ) (hβ : ∀ α, ContDiff ℝ 3 (β α)) (S : Finset (Fin m))
    (a : StressPaths n) (i j : Fin n) (z : Pos) (t u : ℝ) :
    frozenScoreDot p (subSum Tn c β S) a i j z t u =
      ∑ α ∈ S,frozenScoreDot p (bumpIn Tn (c α) (β α)) a i j z t u := by
  unfold frozenScoreDot
  rw [velHess_subSum_eq Tn c β hβ,fderiv_t_velHess_subSum Tn c β hβ]
  simp [clm_sum_apply_gen,inner_sum,Finset.mul_sum,Finset.sum_add_distrib]

theorem frozenScoreAt_gated_eq_alive {n m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (ρ : Fin m → ℝ)
    (β : Fin m → Phase → ℝ) (a : StressPaths n) (i j : Fin n) (z : Pos) (t u : ℝ) :
    frozenScoreAt (gatedSum Tn c ρ β) a i j z t u =
      frozenScoreAt (subSum Tn c β (aliveAt ρ t)) a i j z t u := by
  unfold frozenScoreAt
  rw [(gated_slice Tn c ρ β t).2]

theorem frozenScoreAt_gated_indicator {n m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (ρ : Fin m → ℝ)
    (β : Fin m → Phase → ℝ) (hβ : ∀ α, ContDiff ℝ 3 (β α)) (a : StressPaths n)
    (i j : Fin n) (z : Pos) (t u : ℝ) :
    frozenScoreAt (gatedSum Tn c ρ β) a i j z t u =
      ∑ α,(Iio (ρ α)).indicator (fun s => frozenScoreAt (bumpIn Tn (c α) (β α)) a i j z s u) t := by
  rw [frozenScoreAt_gated_eq_alive,frozenScoreAt_subSum Tn c β hβ]
  exact sum_alive_indicator ρ (fun α s => frozenScoreAt (bumpIn Tn (c α) (β α)) a i j z s u) t

theorem frozenScore_abs_le_hess {n : ℕ} (g : ℝ × Phase → ℝ) (a : StressPaths n)
    (i j : Fin n) (z : Pos) (hz : ‖z‖ ≤ 1) (t u : ℝ) :
    |frozenScoreAt g a i j z t u| ≤ stressPsi (relV a t i j)*‖velHess g t (chordPt a t i j u)‖ := by
  unfold frozenScoreAt
  rw [abs_mul,abs_of_nonneg (stressPsi_facts.2.1 _).1]
  apply mul_le_mul_of_nonneg_left _ (stressPsi_facts.2.1 _).1
  have hop := (velHess g t (chordPt a t i j u)).le_opNorm z
  have hh := abs_real_inner_le_norm z (velHess g t (chordPt a t i j u) z)
  exact hh.trans ((mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans (by
    rw [one_mul]
    exact hop.trans (mul_le_of_le_one_right (norm_nonneg _) hz)))

theorem bumpHessSize_nonneg {n : ℕ} (Tn : ℝ) (c : Phase) (β : Phase → ℝ) (a : StressPaths n)
    (t : ℝ) (i j : Fin n) : 0 ≤ bumpHessSize Tn c β a t i j :=
  mul_nonneg (stressPsi_facts.2.1 _).1 (integral_nonneg fun _ => norm_nonneg _)

theorem scalarK_bump_le_hessSize {n m : ℕ} {p : StressParams} (a : StressPaths n)
    {Tn : ℝ} {c : Fin m → Phase} {β : Fin m → Phase → ℝ} {A Jc : ℝ}
    (hP : Packed p Tn c β A Jc) (α : Fin m) (t : ℝ) (i j : Fin n) :
    |scalarK (bumpIn Tn (c α) (β α)) a t i j| ≤ bumpHessSize Tn (c α) (β α) a t i j := by
  rw [scalarK_eq_frozenScore]
  have hc : Continuous (fun u => stressPsi (relV a t i j) *
      ‖velHess (bumpIn Tn (c α) (β α)) t (chordPt a t i j u)‖) := by
    have h := (packed_score_single hP α).2.2.1.continuous
    exact continuous_const.mul (h.comp (continuous_const.prodMk (chordPt_continuous_u a t i j))).norm
  have hI := hc.continuousOn.integrableOn_Icc (μ:=volume) (a:=0) (b:=1)
  have hb : ∀ᵐ u ∂volume.restrict (Icc (0:ℝ) 1),
      ‖frozenScoreAt (bumpIn Tn (c α) (β α)) a i j (relN a t i j) t u‖ ≤
        stressPsi (relV a t i j)*‖velHess (bumpIn Tn (c α) (β α)) t (chordPt a t i j u)‖ :=
    Eventually.of_forall (fun u => by
      rw [Real.norm_eq_abs]
      exact frozenScore_abs_le_hess _ _ _ _ _ (relN_norm_le_one a t i j) _ _)
  have he := norm_integral_le_of_norm_le hI hb
  rw [Real.norm_eq_abs,integral_const_mul] at he
  exact he

set_option maxHeartbeats 2000000 in
/-- Fixed direction time variation with gates: the Hessian-norm charge
controls each removal for every frozen unit vector. -/
theorem gated_frozen_time_integral_le {n m : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    {Tn : ℝ} {c : Fin m → Phase} {β : Fin m → Phase → ℝ} {A Jc : ℝ}
    (hP : Packed p Tn c β A Jc) (ρ : Fin m → ℝ)
    {Cψ : ℝ} (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ) {i j : Fin n} (hij : i ≠ j)
    (z : Pos) (hz : ‖z‖ = 1) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ p.T)
    (hr : ∀ t ∈ Ioo x y, relR a t i j ≤ 1) :
    |(∫ u in Icc (0:ℝ) 1,frozenScoreAt (gatedSum Tn c ρ β) a i j z y u) -
      ∫ u in Icc (0:ℝ) 1,frozenScoreAt (gatedSum Tn c ρ β) a i j z x u| ≤
      (∫ t in Ioo x y,growingTransitionDensity p a A Cψ i j t) +
        ∑ α, if x < ρ α ∧ ρ α ≤ y then bumpHessSize Tn (c α) (β α) a (ρ α) i j else 0 := by
  have hT := ha.valid.2.2.1
  have hlam := ha.valid.2.2.2.2.2.2.2.1
  have hA : 0 ≤ A := le_trans (norm_nonneg _) (velHess_norm_le hT (hP.2.1 ∅) ⟨le_rfl,hT⟩ 0)
  have hCψ0 : 0 ≤ Cψ := le_trans (norm_nonneg _) (hCψ 0)
  have hsub : Ioo x y ⊆ Icc 0 p.T := Ioo_subset_Icc_self.trans (Icc_subset_Icc hx hy)
  let D := growingTransitionDensity p a A Cψ i j
  have hD := (growingTransitionDensity_integrable a ha A Cψ hij).mono_set hsub
  let J (α : Fin m) (u : ℝ) := stressPsi (relV a (ρ α) i j)*
      ‖velHess (bumpIn Tn (c α) (β α)) (ρ α) (chordPt a (ρ α) i j u)‖
  let Q := fun u => (∫ t in Ioo x y,D t)+∑ α, if x < ρ α ∧ ρ α ≤ y then J α u else 0
  have hpt (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      |frozenScoreAt (gatedSum Tn c ρ β) a i j z y u-frozenScoreAt (gatedSum Tn c ρ β) a i j z x u| ≤ Q u := by
    let f := fun α t => frozenScoreAt (bumpIn Tn (c α) (β α)) a i j z t u
    let d := fun α t => frozenScoreDot p (bumpIn Tn (c α) (β α)) a i j z t u
    have hac (α : Fin m) := frozenScore_ac_deriv a ha (packed_score_single hP α) i j z u
    have hFTC (α : Fin m) := ac_ftc_subinterval hT (hac α).1 (hac α).2
    have hd (α : Fin m) : IntegrableOn (d α) (Ioo x y) := (hFTC α).1.mono_set hsub
    have hftc (α : Fin m) (s : ℝ) (hs : s ∈ Icc x y) :
        f α s-f α x = ∫ t in Icc x s,d α t :=
      (hFTC α).2 _ _ hx hs.1 (hs.2.trans hy)
    have hbound : ∀ᵐ t ∂volume.restrict (Ioo x y), |∑ α,(Iio (ρ α)).indicator (d α) t| ≤ D t := by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
      have hh := frozenScoreDot_le a ha (hP.2.1 (aliveAt ρ t)) hCψ i j z hz (hsub ht) hu
      rw [frozenScoreDot_subSum p Tn c β hP.1] at hh
      rw [sum_alive_indicator ρ (fun α s => frozenScoreDot p (bumpIn Tn (c α) (β α)) a i j z s u) t] at hh
      refine hh.trans ?_
      unfold D growingTransitionDensity
      rw [stressMu_eq_one_of_le (hr t ht),one_mul]
      have hF := dimForce_nonneg hlam.le (norm_nonneg (relX a t i j))
      have hψ := (stressPsi_facts.2.1 (relV a t i j)).1
      have hCg0 : (0:ℝ) ≤ ProfileFamily.Cg := zero_le_one.trans ProfileFamily.one_le
      exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCg0) hA) hlam.le)
        (mul_nonneg (mul_nonneg hF hψ) (norm_nonneg _)))
    rw [frozenScoreAt_gated_indicator Tn c ρ β hP.1,frozenScoreAt_gated_indicator Tn c ρ β hP.1]
    refine (gated_sum_variation_le hxy ρ f d hd hftc D hD hbound).trans ?_
    unfold Q
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro α _
    split_ifs
    · exact frozenScore_abs_le_hess _ _ _ _ _ hz.le _ _
    · exact le_rfl
  have hJ (α : Fin m) : Continuous (J α) := by
    unfold J
    have h := (packed_score_single hP α).2.2.1.continuous
    exact continuous_const.mul (h.comp (continuous_const.prodMk (chordPt_continuous_u a (ρ α) i j))).norm
  have hJ' (α : Fin m) : IntegrableOn (fun u => if x < ρ α ∧ ρ α ≤ y then J α u else 0) (Icc (0:ℝ) 1) := by
    split_ifs
    · exact (hJ α).continuousOn.integrableOn_compact isCompact_Icc
    · exact integrableOn_const (by simp)
  have hsumI := integrable_finsetSum Finset.univ (fun α _ => hJ' α)
  have hconst : IntegrableOn (fun _ : ℝ => ∫ t in Ioo x y,D t) (Icc (0:ℝ) 1) :=
    integrableOn_const (by simp)
  have hQ : IntegrableOn Q (Icc 0 1) := hconst.add hsumI
  have hyI : IntegrableOn (fun u => frozenScoreAt (gatedSum Tn c ρ β) a i j z y u) (Icc (0:ℝ) 1) := by
    simp_rw [frozenScoreAt_gated_eq_alive]
    exact (frozenScoreAt_continuous (hP.2.1 _) a i j z y).continuousOn.integrableOn_compact isCompact_Icc
  have hxI : IntegrableOn (fun u => frozenScoreAt (gatedSum Tn c ρ β) a i j z x u) (Icc (0:ℝ) 1) := by
    simp_rw [frozenScoreAt_gated_eq_alive]
    exact (frozenScoreAt_continuous (hP.2.1 _) a i j z x).continuousOn.integrableOn_compact isCompact_Icc
  rw [← integral_sub hyI hxI,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ u in Icc (0:ℝ) 1,Q u := by
      refine norm_integral_le_of_norm_le hQ ?_
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu
      rw [Real.norm_eq_abs]
      exact hpt u hu
    _ = _ := by
      unfold Q
      rw [integral_add hconst hsumI,integral_finsetSum _ (fun α _ => hJ' α)]
      have hC : (∫ _u in Icc (0:ℝ) 1,∫ t in Ioo x y,D t) = ∫ t in Ioo x y,D t := by simp
      rw [hC]
      congr 1
      apply Finset.sum_congr rfl
      intro α _
      split_ifs
      · unfold J bumpHessSize
        rw [integral_const_mul]
      · simp

/-- Deep excursion with gated scores, using the corrected tensor-norm jump charge. -/
theorem gated_scalar_deep_variation {n m : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    {Tn : ℝ} {c : Fin m → Phase} {β : Fin m → Phase → ℝ} {A Jc : ℝ}
    (hP : Packed p Tn c β A Jc) (ρ : Fin m → ℝ)
    {Cψ : ℝ} (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ) {i j : Fin n} (hij : i ≠ j)
    {r : ℝ} (hr : r ≤ 1) {e : ℝ × ℝ} (he : CompleteExcursion (fun t => relR a t i j) p.T r e) :
    |scalarK (gatedSum Tn c ρ β) a e.2 i j-scalarK (gatedSum Tn c ρ β) a e.1 i j| ≤
      (∫ t in Ioo e.1 e.2,growingTransitionDensity p a A Cψ i j t) +
        4*A*excursionDirection a 1 i j e +
        ∑ α, if e.1 < ρ α ∧ ρ α ≤ e.2 then bumpHessSize Tn (c α) (β α) a (ρ α) i j else 0 := by
  have h1 : e.1 ∈ Icc 0 p.T := ⟨he.1,he.2.1.le.trans he.2.2.1⟩
  have h2 : e.2 ∈ Icc 0 p.T := ⟨he.1.trans he.2.1.le,he.2.2.1⟩
  have hn1 : ‖relN a e.1 i j‖ = 1 := norm_relN_eq_one a e.1 i j (ha.distinct _ h1 i j hij).ne'
  have hn2 : ‖relN a e.2 i j‖ = 1 := norm_relN_eq_one a e.2 i j (ha.distinct _ h2 i j hij).ne'
  let g := gatedSum Tn c ρ β
  let X := ∫ u in Icc (0:ℝ) 1,frozenScoreAt g a i j (relN a e.1 i j) e.2 u
  have hdir := frozenScore_direction_integral_le (hP.2.1 (aliveAt ρ e.2)) a ha i j
    (relN a e.2 i j) (relN a e.1 i j) hn2 hn1 h2
  have hdir' : |(∫ u in Icc (0:ℝ) 1,frozenScoreAt g a i j (relN a e.2 i j) e.2 u)-X| ≤
      4*A*crossNorm (relN a e.2 i j) (relN a e.1 i j) := by
    unfold X g
    simp_rw [frozenScoreAt_gated_eq_alive]
    exact hdir
  have ht := gated_frozen_time_integral_le a ha hP ρ hCψ hij (relN a e.1 i j) hn1
    he.1 he.2.1.le he.2.2.1 (fun t ht => (he.2.2.2.2.2 t ht).le.trans hr)
  change |scalarK g a e.2 i j-scalarK g a e.1 i j| ≤ _
  rw [scalarK_eq_frozenScore,scalarK_eq_frozenScore]
  have hh := abs_sub_le
    (∫ u in Icc (0:ℝ) 1,frozenScoreAt g a i j (relN a e.2 i j) e.2 u) X
    (∫ u in Icc (0:ℝ) 1,frozenScoreAt g a i j (relN a e.1 i j) e.1 u)
  have hsym : crossNorm (relN a e.2 i j) (relN a e.1 i j) = excursionDirection a 1 i j e := by
    unfold excursionDirection scaledN crossNorm
    simp [div_one,real_inner_comm,hn1,hn2]
  rw [hsym] at hdir'
  unfold X g at hh hdir'
  unfold g
  linarith

end RepulsiveChaos.StressRest
