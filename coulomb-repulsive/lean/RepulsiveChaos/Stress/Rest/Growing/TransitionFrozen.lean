module
public import RepulsiveChaos.Stress.Rest.Growing.TransitionDerivative
public import RepulsiveChaos.Stress.Rest.Growing.RadialAC
public import RepulsiveChaos.Stress.Rest.Growing.TransitionDirection
public import RepulsiveChaos.Stress.Rest.CorrectionFTC

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal
open StressChord StressRest

/-- Integrand including the velocity switch with a frozen unit direction. -/
noncomputable def frozenScoreAt {n : ℕ} (g : ℝ × Phase → ℝ) (a : StressPaths n)
    (i j : Fin n) (z : Pos) (t u : ℝ) : ℝ :=
  stressPsi (relV a t i j) * inner ℝ z (velHess g t (chordPt a t i j u) z)

noncomputable def frozenScoreDot {n : ℕ} (p : StressParams) (g : ℝ × Phase → ℝ) (a : StressPaths n)
    (i j : Fin n) (z : Pos) (t u : ℝ) : ℝ :=
  fderiv ℝ stressPsi (relV a t i j) (dimAccel p a t i-dimAccel p a t j) *
    inner ℝ z (velHess g t (chordPt a t i j u) z) +
  stressPsi (relV a t i j) * inner ℝ z
    (fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t,chordPt a t i j u)
      (1,(chord u (a.v t i) (a.v t j),chord u (dimAccel p a t i) (dimAccel p a t j))) z)

set_option maxHeartbeats 1500000 in
theorem frozenScore_ac_deriv {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    {Cs : ℝ} {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) (i j : Fin n) (z : Pos) (u : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => frozenScoreAt g a i j z t u) 0 p.T ∧
    ∀ᵐ t, t ∈ Ioo 0 p.T →
      HasDerivAt (fun t => frozenScoreAt g a i j z t u) (frozenScoreDot p g a i j z t u) t := by
  let F : PairState → ℝ := fun S => stressPsi (S.2.2.1-S.2.2.2) *
    inner ℝ z (velHess g S.1 (chord u S.2.1.1 S.2.1.2,chord u S.2.2.1 S.2.2.2) z)
  have hH := hg.2.2.1
  have hψ : ContDiff ℝ 1 stressPsi := stressPsi_facts.1.of_le (by simp)
  have hΓ : ContDiff ℝ 1 (fun S : PairState =>
      ((S.1,(chord u S.2.1.1 S.2.1.2,chord u S.2.2.1 S.2.2.2)) : ℝ × Phase)) := by
    unfold chord
    fun_prop
  have hWc : ContDiff ℝ 1 (fun S : PairState => S.2.2.1-S.2.2.2) := by fun_prop
  have hHc : ContDiff ℝ 1 (fun S : PairState => velHess g S.1
      (chord u S.2.1.1 S.2.1.2,chord u S.2.2.1 S.2.2.2) z) :=
    (hH.comp hΓ).clm_apply contDiff_const
  have hF : ContDiff ℝ 1 F :=
    (hψ.comp hWc).mul (contDiff_const.inner ℝ hHc)
  have hAC : AbsolutelyContinuousOnInterval (F ∘ fun t => stateOf a t i j) 0 p.T :=
    ac_comp_contDiffOn (U:=univ) isOpen_univ hF.contDiffOn ha.valid.2.2.1
      (state_ac a ha i j) (fun _ _ => mem_univ _)
  refine ⟨?_,?_⟩
  · change AbsolutelyContinuousOnInterval (F ∘ fun t => stateOf a t i j) 0 p.T
    exact hAC
  obtain ⟨_,hvi,_,hxi⟩ := path_one a ha i
  obtain ⟨_,hvj,_,hxj⟩ := path_one a ha j
  filter_upwards [hvi,hvj] with t hi hj ht
  have hchord (f g : ℝ → Pos) (f' g' : Pos) (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
      HasDerivAt (fun s => chord u (f s) (g s)) (chord u f' g') t := by
    unfold chord
    exact (hg.const_smul (1-u)).add (hf.const_smul u)
  have hZ : HasDerivAt (fun s => ((s,chordPt a s i j u) : ℝ × Phase))
      (1,(chord u (a.v t i) (a.v t j),chord u (dimAccel p a t i) (dimAccel p a t j))) t :=
    (hasDerivAt_id t).prodMk ((hchord _ _ _ _ (hxi t ht) (hxj t ht)).prodMk
      (hchord _ _ _ _ (hi ht) (hj ht)))
  have hW : HasDerivAt (fun s => relV a s i j) (dimAccel p a t i-dimAccel p a t j) t :=
    (hi ht).sub (hj ht)
  have hdψ : HasDerivAt (fun s => stressPsi (relV a s i j))
      (fderiv ℝ stressPsi (relV a t i j) (dimAccel p a t i-dimAccel p a t j)) t :=
    ((hψ.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t hW
  have hdH : HasDerivAt (fun s => velHess g s (chordPt a s i j u))
      (fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t,chordPt a t i j u)
        (1,(chord u (a.v t i) (a.v t j),chord u (dimAccel p a t i) (dimAccel p a t j)))) t :=
    ((hH.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t hZ
  have hdHz := hdH.clm_apply (hasDerivAt_const t z)
  have hinner := (hasDerivAt_const t z).inner ℝ hdHz
  have hdot := hdψ.mul hinner
  convert hdot using 1
  · funext s
    simp only [frozenScoreAt,Pi.mul_apply]
  · simp [frozenScoreDot,add_comm]

theorem frozenScoreDot_le {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    {Cs : ℝ} {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) {Cψ : ℝ}
    (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ) (i j : Fin n) (z : Pos) (hz : ‖z‖ = 1)
    {t u : ℝ} (ht : t ∈ Icc 0 p.T) (hu : u ∈ Icc (0:ℝ) 1) :
    |frozenScoreDot p g a i j z t u| ≤
      Cs/(1+p.T)+(Cψ+1)*Cs*(‖dimAccel p a t i‖+‖dimAccel p a t j‖) := by
  have hT := ha.valid.2.2.1
  have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le hT hg ht 0)
  have hCψ0 : 0 ≤ Cψ := le_trans (norm_nonneg _) (hCψ 0)
  have hψ := stressPsi_facts.2.1 (relV a t i j)
  let A := ‖dimAccel p a t i‖+‖dimAccel p a t j‖
  have hA : 0 ≤ A := by unfold A; positivity
  have hkey (L : Pos →L[ℝ] Pos) : |inner ℝ z (L z)| ≤ ‖L‖ := by
    calc _ ≤ ‖z‖*‖L z‖ := abs_real_inner_le_norm _ _
         _ ≤ ‖L‖ := by rw [hz,one_mul]; simpa [hz] using L.le_opNorm z
  have h1 : |inner ℝ z (velHess g t (chordPt a t i j u) z)| ≤ Cs :=
    (hkey _).trans (velHess_norm_le hT hg ht _)
  have h2 : ‖fderiv ℝ stressPsi (relV a t i j) (dimAccel p a t i-dimAccel p a t j)‖ ≤ Cψ*A := by
    exact ((fderiv ℝ stressPsi (relV a t i j)).le_opNorm _).trans
      (mul_le_mul (hCψ _) (norm_sub_le _ _) (norm_nonneg _) hCψ0)
  have hb1 : ‖fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t,chordPt a t i j u)
      (1,((chordPt a t i j u).2,0))‖ ≤ Cs/(1+p.T) := by
    rw [le_div_iff₀ (by linarith : 0 < 1+p.T)]
    linarith [(joint_bounds hT hg ht (chordPt a t i j u)).2]
  have hb2 : ‖fderiv ℝ (fun v => velHess g t ((chordPt a t i j u).1,v)) (chordPt a t i j u).2
      (chord u (dimAccel p a t i) (dimAccel p a t j))‖ ≤ Cs*A :=
    ((fderiv ℝ (fun v => velHess g t ((chordPt a t i j u).1,v)) (chordPt a t i j u).2).le_opNorm _).trans
      (mul_le_mul (joint_bounds hT hg ht _).1 (chord_norm_le_sum hu _ _) (norm_nonneg _) hCs)
  have hsplit : fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t,chordPt a t i j u)
      (1,(chord u (a.v t i) (a.v t j),chord u (dimAccel p a t i) (dimAccel p a t j))) =
      fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t,chordPt a t i j u)
        (1,((chordPt a t i j u).2,0)) +
      fderiv ℝ (fun v => velHess g t ((chordPt a t i j u).1,v)) (chordPt a t i j u).2
        (chord u (dimAccel p a t i) (dimAccel p a t j)) := by
    rw [← fderiv_joint_vel hg,← map_add]
    congr 1
    simp [chordPt]
  have h3 : |inner ℝ z (fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t,chordPt a t i j u)
      (1,(chord u (a.v t i) (a.v t j),chord u (dimAccel p a t i) (dimAccel p a t j))) z)| ≤ Cs/(1+p.T)+Cs*A :=
    (hkey _).trans (by rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hb1 hb2))
  rw [Real.norm_eq_abs] at h2
  unfold frozenScoreDot
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hψ.1]
  have hh1 := mul_le_mul h2 h1 (abs_nonneg _) (mul_nonneg hCψ0 hA)
  have hh2 := mul_le_mul hψ.2 h3 (abs_nonneg _) zero_le_one
  change |fderiv ℝ stressPsi (relV a t i j) (dimAccel p a t i-dimAccel p a t j)| *
      |inner ℝ z (velHess g t (chordPt a t i j u) z)| +
      stressPsi (relV a t i j)*_ ≤ Cs/(1+p.T)+(Cψ+1)*Cs*A
  linarith [hh1,hh2]

theorem frozenScoreAt_continuous {n : ℕ} {p : StressParams} {Cs : ℝ}
    {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) (a : StressPaths n)
    (i j : Fin n) (z : Pos) (t : ℝ) :
    Continuous (fun u => frozenScoreAt g a i j z t u) := by
  have hZ : Continuous (fun u => ((t,chordPt a t i j u) : ℝ × Phase)) := by
    unfold chordPt chord
    fun_prop
  unfold frozenScoreAt
  exact continuous_const.mul (continuous_const.inner
    ((hg.2.2.1.continuous.comp hZ).clm_apply continuous_const))

theorem scalarK_eq_frozenScore {n : ℕ} (g : ℝ × Phase → ℝ) (a : StressPaths n)
    (i j : Fin n) (t : ℝ) :
    scalarK g a t i j = ∫ u in Icc (0:ℝ) 1,frozenScoreAt g a i j (relN a t i j) t u := by
  simp [scalarK,frozenScoreAt,hessNN,integral_const_mul]

/-- Endpoint direction change with time held fixed, in the velocity-Hessian scalar. -/
theorem frozenScore_direction_integral_le {n : ℕ} {p : StressParams} {Cs : ℝ}
    {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) (a : StressPaths n) (ha : StressData p a)
    (i j : Fin n) (v w : Pos) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) {t : ℝ} (ht : t ∈ Icc 0 p.T) :
    |(∫ u in Icc (0:ℝ) 1,frozenScoreAt g a i j v t u) -
      ∫ u in Icc (0:ℝ) 1,frozenScoreAt g a i j w t u| ≤ 4*Cs*crossNorm v w := by
  have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le ha.valid.2.2.1 hg ht 0)
  have hvI : IntegrableOn (fun u => frozenScoreAt g a i j v t u) (Icc (0:ℝ) 1) := (frozenScoreAt_continuous hg a i j v t).continuousOn.integrableOn_compact isCompact_Icc (μ:=volume)
  have hwI : IntegrableOn (fun u => frozenScoreAt g a i j w t u) (Icc (0:ℝ) 1) := (frozenScoreAt_continuous hg a i j w t).continuousOn.integrableOn_compact isCompact_Icc (μ:=volume)
  rw [← integral_sub hvI hwI,← Real.norm_eq_abs]
  have hh := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=Icc (0:ℝ) 1) (by simp)
    (f:=fun u => frozenScoreAt g a i j v t u-frozenScoreAt g a i j w t u)
    (C:=4*Cs*crossNorm v w) (fun u _ => by
      rw [Real.norm_eq_abs]
      unfold frozenScoreAt
      rw [← mul_sub,abs_mul,abs_of_nonneg (stressPsi_facts.2.1 _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (stressPsi_facts.2.1 _).2).trans
        (hess_direction_abs_le _ hCs (velHess_norm_le ha.valid.2.2.1 hg ht _) v w hv hw))
  simpa using hh

/-- Fixed-direction FTC along the chord path; the radius may get arbitrarily
small, because no derivative of the direction is used. -/
theorem frozenScore_time_integral_le {n : ℕ} {p : StressParams} {Cs : ℝ}
    {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) (a : StressPaths n) (ha : StressData p a)
    {Cψ : ℝ} (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ) {i j : Fin n} (hij : i ≠ j)
    (z : Pos) (hz : ‖z‖ = 1) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ p.T)
    (hr : ∀ t ∈ Ioo x y, relR a t i j ≤ 1) :
    |(∫ u in Icc (0:ℝ) 1,frozenScoreAt g a i j z y u) -
      ∫ u in Icc (0:ℝ) 1,frozenScoreAt g a i j z x u| ≤
      ∫ t in Ioo x y,growingTransitionDensity p a Cs Cψ i j t := by
  have hT := ha.valid.2.2.1
  have hlam := ha.valid.2.2.2.2.2.2.2.1
  have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le hT hg ⟨le_rfl,hT⟩ 0)
  have hCψ0 : 0 ≤ Cψ := le_trans (norm_nonneg _) (hCψ 0)
  have hsub : Ioo x y ⊆ Icc 0 p.T := Ioo_subset_Icc_self.trans (Icc_subset_Icc hx hy)
  have hD := (growingTransitionDensity_integrable a ha Cs Cψ hij).mono_set hsub
  have hDy (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      |frozenScoreAt g a i j z y u-frozenScoreAt g a i j z x u| ≤
        ∫ t in Ioo x y,growingTransitionDensity p a Cs Cψ i j t := by
    obtain ⟨hac,hd⟩ := frozenScore_ac_deriv a ha hg i j z u
    obtain ⟨hi,hftc⟩ := ac_ftc_subinterval hT hac hd
    rw [hftc x y hx hxy hy,integral_Icc_eq_integral_Ioo,← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hD ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    refine (frozenScoreDot_le a ha hg hCψ i j z hz (hsub ht) hu).trans ?_
    unfold growingTransitionDensity
    rw [stressMu_eq_one_of_le (hr t ht),one_mul]
    have hF := dimForce_nonneg hlam.le (norm_nonneg (relX a t i j))
    have hψ := (stressPsi_facts.2.1 (relV a t i j)).1
    have hCg0 : (0:ℝ) ≤ ProfileFamily.Cg := zero_le_one.trans ProfileFamily.one_le
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCg0) hCs) hlam.le) (mul_nonneg (mul_nonneg hF hψ) (norm_nonneg _)))
  have hyI : IntegrableOn (fun u => frozenScoreAt g a i j z y u) (Icc (0:ℝ) 1) := (frozenScoreAt_continuous hg a i j z y).continuousOn.integrableOn_compact isCompact_Icc (μ:=volume)
  have hxI : IntegrableOn (fun u => frozenScoreAt g a i j z x u) (Icc (0:ℝ) 1) := (frozenScoreAt_continuous hg a i j z x).continuousOn.integrableOn_compact isCompact_Icc (μ:=volume)
  rw [← integral_sub hyI hxI,← Real.norm_eq_abs]
  have hh := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=Icc (0:ℝ) 1) (by simp)
    (f:=fun u => frozenScoreAt g a i j z y u-frozenScoreAt g a i j z x u)
    (fun u hu => by rw [Real.norm_eq_abs]; exact hDy u hu)
  simpa using hh

/-- The deep retained estimate. The sole directional charge is the sine of
the angle between endpoint directions, not the total turn within the core. -/
theorem scalarK_deep_variation {n : ℕ} {p : StressParams} {Cs : ℝ}
    {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) (a : StressPaths n) (ha : StressData p a)
    {Cψ : ℝ} (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ) {i j : Fin n} (hij : i ≠ j)
    {ρ : ℝ} (hρ : ρ ≤ 1) {e : ℝ × ℝ} (he : CompleteExcursion (fun t => relR a t i j) p.T ρ e) :
    |scalarK g a e.2 i j-scalarK g a e.1 i j| ≤
      (∫ t in Ioo e.1 e.2,growingTransitionDensity p a Cs Cψ i j t) +
        4*Cs*excursionDirection a 1 i j e := by
  have h1 : e.1 ∈ Icc 0 p.T := ⟨he.1,he.2.1.le.trans he.2.2.1⟩
  have h2 : e.2 ∈ Icc 0 p.T := ⟨he.1.trans he.2.1.le,he.2.2.1⟩
  have hn1 : ‖relN a e.1 i j‖ = 1 := norm_relN_eq_one a e.1 i j (ha.distinct _ h1 i j hij).ne'
  have hn2 : ‖relN a e.2 i j‖ = 1 := norm_relN_eq_one a e.2 i j (ha.distinct _ h2 i j hij).ne'
  let X := ∫ u in Icc (0:ℝ) 1,frozenScoreAt g a i j (relN a e.1 i j) e.2 u
  have hdir := frozenScore_direction_integral_le hg a ha i j (relN a e.2 i j) (relN a e.1 i j) hn2 hn1 h2
  have ht := frozenScore_time_integral_le hg a ha hCψ hij (relN a e.1 i j) hn1
    he.1 he.2.1.le he.2.2.1 (fun t ht => (he.2.2.2.2.2 t ht).le.trans hρ)
  rw [scalarK_eq_frozenScore,scalarK_eq_frozenScore]
  have hh := abs_sub_le
    (∫ u in Icc (0:ℝ) 1,frozenScoreAt g a i j (relN a e.2 i j) e.2 u) X
    (∫ u in Icc (0:ℝ) 1,frozenScoreAt g a i j (relN a e.1 i j) e.1 u)
  have hsym : crossNorm (relN a e.2 i j) (relN a e.1 i j) = excursionDirection a 1 i j e := by
    unfold excursionDirection scaledN crossNorm
    simp [div_one,real_inner_comm,hn1,hn2]
  rw [hsym] at hdir
  unfold X at hh
  linarith

end RepulsiveChaos
