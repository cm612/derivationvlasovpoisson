module

public import RieszChaos.ProofsB.Cut.SwcMixRetainedRows
public import RieszChaos.ProofsB.Cut.SwcMixCrudeMoment
public import RieszChaos.ProofsB.Cut.MixMarkedTail
public import RieszChaos.ProofsB.Cut.RowCases
public import RieszChaos.ProofsB.Cut.SwcRetainedTail

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set S11
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- The force-weighted retained switch derivative above the velocity cutoff
is bounded by an arbitrary inverse power on the ordinary product law. -/
theorem cut_swc_mix_retained_tail (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hg : cut_mix_good_at D) {δ : ℝ} (hδ : 0 < δ) (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ l k : Fin N, l ≠ k →
      let ρ := productLaw (D.F N) s N
      let G (Z : Config N) :=
        ENNReal.ofReal ‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N ((Z l).1,v) (Z k)) (Z l).2‖
      let K (Z : Config N) := ENNReal.ofReal ‖rieszKernel D.α (position (Z l)-position (Z k))‖
      let U := {Z : Config N | ‖velocity (Z l)-velocity (Z k)‖ ≤ 2*(N : ℝ)^δ}
      (∫⁻ Z in Uᶜ, G Z * K Z ∂ρ) ≤ ENNReal.ofReal (C*(signm D.row N / signB D.row N)*(N : ℝ)^(-p)) := by
  obtain ⟨A,hA,HA⟩ := cut_swc_velocity_support D.hχ D.row D.hrow
  obtain ⟨B,hB,HB⟩ := cut_swc_mix_force_power_pair D hm
  refine ⟨A*B^(3/4:ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),cut_mix_marked_tail_probability D hm hg hδ (4*p)]
    with N hN HP
  intro s hs l k hlk ρ G K U
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs'
  let : IsProbabilityMeasure ρ := by unfold ρ; rw [productLaw_eq_pi]; infer_instance
  let V (Z : Config N) := ‖rieszKernel D.α (position (Z l)-position (Z k))‖
  have hV : Measurable V := ((measurable_rieszKernel D.α).comp
    ((measurable_pi_apply l).fst.sub (measurable_pi_apply k).fst)).norm
  have hU : MeasurableSet U := measurableSet_le
    (((measurable_pi_apply l).snd.sub (measurable_pi_apply k).snd).norm) measurable_const
  have hsub : Uᶜ ⊆ (cut_tri_good_marks D s N δ)ᶜ := by
    apply compl_subset_compl.mpr
    intro Z hZ
    have hmark : ∀ a : Fin N, japaneseBracket (Z a) < (N : ℝ)^δ := hZ.2
    change ‖velocity (Z l)-velocity (Z k)‖ ≤ _
    exact (norm_sub_le _ _).trans (by
      linarith only [hmark l,hmark k,(cut_repeat_sym_bracket_components (Z l)).2,
        (cut_repeat_sym_bracket_components (Z k)).2])
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hprob : ρ.real Uᶜ ≤ (N : ℝ)^(-(4*p)) :=
    ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hN'.le _)
      ((measure_mono hsub).trans (HP s hs))
  have hmoment : (∫⁻ Z, ENNReal.ofReal ((V Z)^(4/3:ℝ)) ∂ρ) ≤ ENNReal.ofReal B := by
    exact HB N hN s hs l k hlk
  have hTail := S10.R1.holder_bad_lintegral_le hU.compl hV (fun Z => norm_nonneg _)
    hB hmoment hprob (Real.rpow_nonneg hN'.le _)
  let Q := A*(signm D.row N / signB D.row N)
  have hQ : 0 ≤ Q := by
    have hm := signm_pos D.row hN
    have hb := signB_pos D.row hN
    dsimp [Q]
    positivity
  calc
    _ ≤ ∫⁻ Z in Uᶜ, ENNReal.ofReal Q * ENNReal.ofReal (V Z) ∂ρ := by
      apply lintegral_mono
      intro Z
      apply mul_le_mul' ?_ le_rfl
      apply ENNReal.ofReal_le_ofReal
      have hS : switchS D.row N (Z l) (Z k) ≤ 1 := by unfold switchS; split <;> norm_num
      exact (HA N hN (Z l) (Z k)).trans (mul_le_of_le_one_right hQ hS)
    _ = ENNReal.ofReal Q * (∫⁻ Z in Uᶜ, ENNReal.ofReal (V Z) ∂ρ) :=
      lintegral_const_mul _ hV.ennreal_ofReal
    _ ≤ ENNReal.ofReal Q * ENNReal.ofReal (B^(3/4:ℝ)*((N : ℝ)^(-(4*p)))^(1/4:ℝ)) :=
      mul_le_mul' le_rfl hTail
    _ = _ := by
      rw [← ENNReal.ofReal_mul hQ, ← Real.rpow_mul hN'.le, show -(4*p)*(1/4:ℝ) = -p by ring]
      congr 1
      unfold Q
      ring

end RieszChaos.ProofsB
