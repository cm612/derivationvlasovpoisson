module
public import ChaosF.Section6.Proofs.CoarseForestScales
public import RepulsiveChaos.Step.Rest.SpeedTailProduct

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Exponential speed-tail moment under a dominated probability law.
The baseline one is preserved by applying domination only to w-1. -/
theorem coarse_speed_moment {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad Cf cf f) (s : ℝ) (hs : s ∈ Icc 0 T)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f s) (R : ℝ) :
    let M := Cf*((∫ x : Pos, Real.exp (-cf*‖x‖))*∫ v : Pos, Real.exp (-(cf/2)*‖v‖))
    let w := fun z : Phase => Real.exp (cf/4*(if R < ‖z.2‖ then ‖z.2‖ else 0))
    Integrable w μ ∧ (∫ z, w z ∂μ) ≤ 1+K*M*Real.exp (-(cf/4)*R) := by
  intro M w
  let ν := RepulsiveChaos.oneLaw f s
  change μ ≤ ENNReal.ofReal K • ν at hμ
  have hsP := RepulsiveChaos.stop_padded hf.toRepulsive hs
  haveI hν : IsProbabilityMeasure ν := (RepulsiveChaos.markLaw_facts hf.toRepulsive s hsP).1
  have hm := RepulsiveChaos.StepRest.speed_tail_moment hf.toRepulsive s hs R
  change Integrable w ν ∧ (∫ z, w z ∂ν) ≤ 1+M*Real.exp (-(cf/4)*R) at hm
  have h1 (z : Phase) : 1 ≤ w z := by
    apply Real.one_le_exp_iff.mpr
    have hcf := hf.c_pos
    split_ifs <;> positivity
  have hw := hm.1
  have hwμ : Integrable w μ := (hw.smul_measure ENNReal.ofReal_ne_top).mono_measure hμ
  let g := fun z : Phase => w z - 1
  have hg : Integrable g ν := hw.sub (integrable_const 1)
  have hg' : Integrable g (ENNReal.ofReal K • ν) := hg.smul_measure ENNReal.ofReal_ne_top
  have hgle := integral_mono_measure hμ (Filter.Eventually.of_forall fun z => sub_nonneg.mpr (h1 z)) hg'
  change (∫ z, g z ∂μ) ≤ ∫ z, g z ∂(ENNReal.ofReal K • ν) at hgle
  rw [integral_smul_measure,ENNReal.toReal_ofReal hK] at hgle
  change (∫ z, w z-1 ∂μ) ≤ K • ∫ z, w z-1 ∂ν at hgle
  rw [integral_sub hwμ (integrable_const _),integral_sub hw (integrable_const _)] at hgle
  have hμone : (∫ _z : Phase, (1:ℝ) ∂μ) = 1 := by simp
  have hνone : (∫ _z : Phase, (1:ℝ) ∂ν) = 1 := by simp
  rw [hμone,hνone,smul_eq_mul] at hgle
  have hh := mul_le_mul_of_nonneg_left hm.2 hK
  exact ⟨hwμ,by linarith⟩

/-- Product exponential test for a speed tail, uniformly in the dominated marginal. -/
theorem coarse_speed_product (T pad Cf cf K a : ℝ) (hCf : 0 < Cf) (hcf : 0 < cf)
    (hK : 0 ≤ K) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ), ChaosData T pad Cf cf f →
      ∀ (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ s ∈ Icc 0 T,
      ∀ (μ : Measure Phase) [IsProbabilityMeasure μ], μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f s →
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
        ∀ Z ∈ G, RepulsiveChaos.StepRest.speedTail (logScale N^2) Z ≤ C*likelihoodScale N := by
  let M := K*Cf*((∫ x : Pos, Real.exp (-cf*‖x‖))*∫ v : Pos, Real.exp (-(cf/2)*‖v‖))
  have hM : 0 ≤ M := by
    unfold M
    exact mul_nonneg (mul_nonneg hK hCf.le) (mul_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)
      (integral_nonneg fun _ => (Real.exp_pos _).le))
  let C := 4/cf*(a+M+1)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge (Real.exp (max 1 (4/cf)))
  refine ⟨C,hC,max 2 N₀,?_⟩
  intro f hf N hN hN2 t ht μ hprob hμ
  letI := hprob
  let p := likelihoodScale N
  let L := logScale N
  let R := L^2
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 1 ≤ p := Real.one_le_rpow hn1 (by unfold eta; norm_num)
  have hL : max 1 (4/cf) ≤ L := by
    have hn : (N₀:ℝ) ≤ N := by exact_mod_cast (show N₀ ≤ N by omega)
    have hh := hN₀.trans (hn.trans (show (N:ℝ) ≤ 2*N by linarith))
    unfold L logScale RepulsiveChaos.logScale
    exact (Real.le_log_iff_exp_le (by positivity)).mpr hh
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have htail : Real.exp (-(cf/4)*R) ≤ (2*(N:ℝ))⁻¹ := by
    have hh := (div_le_iff₀ hcf).mp ((le_max_right _ _).trans hL)
    have hle : -(cf/4)*R ≤ -L := by
      unfold R
      nlinarith [mul_nonneg (show 0 ≤ cf*L-4 by linarith) (show 0 ≤ L by linarith)]
    exact (Real.exp_le_exp.mpr hle).trans_eq (by unfold L logScale RepulsiveChaos.logScale; rw [Real.exp_neg,Real.exp_log (by positivity)])
  let w := fun z : Phase => Real.exp (cf/4*(if R < ‖z.2‖ then ‖z.2‖ else 0))
  let W := fun Z : Config N => ∏ i : Fin N,w (Z i)
  have hmoment := coarse_speed_moment hf t ht μ K hK hμ R
  have hw : Integrable w μ := hmoment.1
  have hI : (∫ z,w z ∂μ) ≤ 1+M*Real.exp (-(cf/4)*R) := hmoment.2.trans_eq (by unfold M; ring)
  let ν := Measure.pi fun _ : Fin N => μ
  have hInt : Integrable W ν := Integrable.fintype_prod (fun _ => hw)
  have hW (Z : Config N) : W Z = Real.exp (cf/4*RepulsiveChaos.StepRest.speedTail R Z) := by
    unfold W w RepulsiveChaos.StepRest.speedTail
    rw [Finset.mul_sum,Real.exp_sum]
  have hWI : (∫ Z,W Z ∂ν) ≤ Real.exp M := by
    unfold W ν
    rw [integral_fintype_prod_eq_prod (fun _ z => w z),Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    refine (pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) hI N).trans ?_
    have hpow : (1+M*Real.exp (-(cf/4)*R))^N ≤ (Real.exp (M*Real.exp (-(cf/4)*R)))^N :=
      pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (M*Real.exp (-(cf/4)*R))) N
    refine hpow.trans ?_
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hle : (N:ℝ)*Real.exp (-(cf/4)*R) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left htail hn0.le).trans ?_
      field_simp
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hle hM]
  let θ := cf/4*(C*p)
  let G : Set (Config N) := {Z | RepulsiveChaos.StepRest.speedTail R Z ≤ C*p}
  have hsub : Gᶜ ⊆ {Z | Real.exp θ ≤ W Z} := by
    intro Z hZ
    change ¬RepulsiveChaos.StepRest.speedTail R Z ≤ C*p at hZ
    rw [mem_setOf_eq,hW]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hZ)) (by positivity))
  have hθ : θ=(a+M+1)*p := by unfold θ C; field_simp
  have hGprob : ν Gᶜ ≤ ENNReal.ofReal (Real.exp (-a*p)) := by
    calc
      _ ≤ ν {Z | Real.exp θ ≤ W Z} := measure_mono hsub
      _ ≤ ENNReal.ofReal (Real.exp (-θ)*∫ Z,W Z ∂ν) :=
        RepulsiveChaos.markov_exp_event _ _ (fun Z => by rw [hW]; positivity) hInt θ
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_left hWI (Real.exp_pos _).le).trans ?_
        rw [←Real.exp_add,hθ]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hM (sub_nonneg.mpr hp)]
  exact ⟨G,⟨measurableSet_le (RepulsiveChaos.StepRest.speedTail_measurable R) measurable_const,by simpa [p,ν] using hGprob⟩,fun Z hZ => hZ⟩
open Filter in
theorem coarse_speed_scale (C : ℝ) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      logScale N^2 ≤ coarseSpeedCap N ∧ C*likelihoodScale N ≤ coarseSpeedCap N := by
  have hlog := (isLittleO_log_rpow_rpow_atTop (s := 102000*eta) 2 (by norm_num [eta])).tendsto_div_nhds_zero
  have htn : Tendsto (fun N : ℕ => 2*(N:ℝ)) atTop atTop :=
    tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<2) |>.mpr tendsto_natCast_atTop_atTop
  have hlim := hlog.comp htn
  have hsmall := hlim.eventually (eventually_le_nhds (show 0 < 1/(2:ℝ)^(102000*eta) by positivity))
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp hsmall
  obtain ⟨N₂,hN₂⟩ := cap_small_power (1685*eta) (1/C) (by norm_num [eta]) (by positivity)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN hn
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hU : 0 < coarseSpeedCap N := Real.rpow_pos_of_pos hn0 _
  have hl := hN₁ N (by omega)
  change Real.log (2*(N:ℝ)) ^ (2:ℝ)/(2*(N:ℝ))^(102000*eta) ≤ 1/2^(102000*eta) at hl
  rw [Real.rpow_two,Real.mul_rpow (by norm_num) hn0.le] at hl
  have hl' := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(102000*eta)*(N:ℝ)^(102000*eta))).mp hl
  have hh : 1/(2:ℝ)^(102000*eta)*((2:ℝ)^(102000*eta)*(N:ℝ)^(102000*eta)) = (N:ℝ)^(102000*eta) := by field_simp
  rw [hh] at hl'
  refine ⟨hl',?_⟩
  have hpow : likelihoodScale N/coarseSpeedCap N = (N:ℝ)^(-(1685*eta)) := by
    unfold likelihoodScale coarseSpeedCap powScale
    rw [←Real.rpow_sub hn0]
    congr 1
    norm_num [eta]
  have hh' := hN₂ N (by omega)
  rw [←hpow] at hh'
  have h := (div_le_iff₀ hU).mp hh'
  exact (mul_le_mul_of_nonneg_left h hC.le).trans_eq (by field_simp)

theorem coarse_speed_det {N : ℕ} (Z : Config N) (C : ℝ)
    (hL : 1 ≤ logScale N) (hcap : logScale N^2 ≤ coarseSpeedCap N)
    (hC : C*likelihoodScale N ≤ coarseSpeedCap N)
    (ht : RepulsiveChaos.StepRest.speedTail (logScale N^2) Z ≤ C*likelihoodScale N) :
    (∀ i, ‖(Z i).2‖ ≤ coarseSpeedCap N) ∧
      ((Finset.univ.filter fun i : Fin N => logScale N^2 < ‖(Z i).2‖).card : ℝ) ≤ C*likelihoodScale N := by
  classical
  let D := Finset.univ.filter fun i : Fin N => logScale N^2 < ‖(Z i).2‖
  have he : RepulsiveChaos.StepRest.speedTail (logScale N^2) Z = ∑ i ∈ D, ‖(Z i).2‖ := by
    unfold RepulsiveChaos.StepRest.speedTail D
    rw [Finset.sum_filter]
  rw [he] at ht
  refine ⟨?_,?_⟩
  · intro i
    by_cases hi : logScale N^2 < ‖(Z i).2‖
    · exact ((Finset.single_le_sum (f := fun j : Fin N => ‖(Z j).2‖) (fun j hj => norm_nonneg _) (show i ∈ D from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)).trans ht).trans hC
    · exact (le_of_not_gt hi).trans hcap
  · change (D.card:ℝ) ≤ _
    calc
      _ = ∑ _i ∈ D, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ D, ‖(Z i).2‖ := Finset.sum_le_sum fun i hi => by
        have hh := (Finset.mem_filter.mp hi).2
        nlinarith
      _ ≤ _ := ht
end ChaosF.Proofs
