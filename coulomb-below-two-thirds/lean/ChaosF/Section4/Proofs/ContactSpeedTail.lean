module
public import ChaosF.Section4.StepDefs
public import RepulsiveChaos.Step.Rest.SpeedTailProduct

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem contact_speed_tail_proof (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t N) G ∧ ∀ Z ∈ G,
        ∑ i  ∈  Finset.univ.filter (fun i => logScale N ^ 2 / 4  <  ‖(Z i).2‖), (1 + ‖(Z i).2‖)  ≤  C * likelihoodScale N := by
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1,one_pos,1,fun f hf => (hCf hf.C_pos).elim⟩
  by_cases hcf : 0 < cf
  swap
  · exact ⟨1,one_pos,1,fun f hf => (hcf hf.c_pos).elim⟩
  let K := Cf*((∫ x : Pos, Real.exp (-cf*‖x‖))*∫ v : Pos, Real.exp (-(cf/2)*‖v‖))
  have hK : 0 ≤ K := by unfold K; exact mul_nonneg hCf.le (mul_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)
      (integral_nonneg fun _ => (Real.exp_pos _).le))
  let C := 4/cf*(a+K+1)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge (Real.exp (max 2 (16/cf)))
  refine ⟨2*C,by positivity,max 2 N₀,?_⟩
  intro f hf N hN hN2 t ht
  let p := likelihoodScale N
  let L := logScale N
  let R := L^2/4
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 1 ≤ p := Real.one_le_rpow hn1 (by unfold eta; norm_num)
  have hL : max 2 (16/cf) ≤ L := by
    have hn : (N₀:ℝ) ≤ N := by exact_mod_cast (show N₀ ≤ N by omega)
    have hh := hN₀.trans (hn.trans (show (N:ℝ) ≤ 2*N by linarith))
    unfold L logScale RepulsiveChaos.logScale
    exact (Real.le_log_iff_exp_le (by positivity)).mpr hh
  have hL1 : 2 ≤ L := (le_max_left _ _).trans hL
  have hR1 : 1 ≤ R := by unfold R; nlinarith
  have htail : Real.exp (-(cf/4)*R) ≤ (2*(N:ℝ))⁻¹ := by
    have hh := (div_le_iff₀ hcf).mp ((le_max_right _ _).trans hL)
    have hle : -(cf/4)*R ≤  -L := by
      unfold R
      nlinarith [mul_nonneg (show 0 ≤ cf*L-16 by linarith) (show 0 ≤ L by linarith)]
    exact (Real.exp_le_exp.mpr hle).trans_eq (by unfold L logScale RepulsiveChaos.logScale; rw [Real.exp_neg,Real.exp_log (by positivity)])
  let w := fun z : Phase => Real.exp (cf/4*(if R < ‖z.2‖ then ‖z.2‖ else 0))
  let W := fun Z : Config N => ∏ i : Fin N,w (Z i)
  have hmoment := RepulsiveChaos.StepRest.speed_tail_moment hf.toRepulsive t ht R
  have hw : Integrable w (RepulsiveChaos.oneLaw f t) := hmoment.1
  have hI : (∫ z,w z ∂RepulsiveChaos.oneLaw f t) ≤ 1+K*Real.exp (-(cf/4)*R) := hmoment.2
  haveI := RepulsiveChaos.oneLaw_finite hf.toRepulsive (RepulsiveChaos.stop_padded hf.toRepulsive ht)
  haveI : IsFiniteMeasure (productLaw f t N) := by
    change IsFiniteMeasure (Measure.pi fun _ : Fin N => RepulsiveChaos.oneLaw f t)
    infer_instance
  have hInt : Integrable W (productLaw f t N) := by
    change Integrable W (Measure.pi fun _ : Fin N => RepulsiveChaos.oneLaw f t)
    exact Integrable.fintype_prod (fun _ => hw)
  have hW (Z : Config N) : W Z = Real.exp (cf/4*RepulsiveChaos.StepRest.speedTail R Z) := by
    unfold W w RepulsiveChaos.StepRest.speedTail
    rw [Finset.mul_sum,Real.exp_sum]
  have hWI : (∫ Z,W Z ∂productLaw f t N) ≤ Real.exp K := by
    change (∫ Z,W Z ∂Measure.pi (fun _ : Fin N => RepulsiveChaos.oneLaw f t)) ≤ _
    unfold W
    rw [integral_fintype_prod_eq_prod (fun _ z => w z),Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    refine (pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) hI N).trans ?_
    have h0 : 0 ≤ K*Real.exp (-(cf/4)*R) := by positivity
    have hpow : (1+K*Real.exp (-(cf/4)*R))^N ≤ (Real.exp (K*Real.exp (-(cf/4)*R)))^N :=
      pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (K*Real.exp (-(cf/4)*R))) N
    refine hpow.trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hle : (N:ℝ)*Real.exp (-(cf/4)*R) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left htail hn0.le).trans ?_
      field_simp
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hle hK]
  let θ := cf/4*(C*p)
  let G : Set (Config N) := {Z | RepulsiveChaos.StepRest.speedTail R Z ≤ C*p}
  have hsub : Gᶜ⊆{Z | Real.exp θ ≤ W Z} := by
    intro Z hZ
    change ¬RepulsiveChaos.StepRest.speedTail R Z ≤ C*p at hZ
    rw [mem_setOf_eq,hW]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hZ)) (by positivity)
  have hθ : θ=(a+K+1)*p := by unfold θ C; field_simp
  have hprob : productLaw f t N Gᶜ  ≤  ENNReal.ofReal (Real.exp (-a*p)) := by
    calc
      _  ≤  productLaw f t N {Z | Real.exp θ ≤ W Z} := measure_mono hsub
      _  ≤  ENNReal.ofReal (Real.exp (-θ)*∫ Z,W Z ∂productLaw f t N) :=
        RepulsiveChaos.markov_exp_event _ _ (fun Z => by rw [hW]; positivity) hInt θ
      _  ≤  _ := by
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_left hWI (Real.exp_pos _).le).trans ?_
        rw [←Real.exp_add,hθ]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hK (sub_nonneg.mpr hp)]
  refine ⟨G,⟨measurableSet_le (RepulsiveChaos.StepRest.speedTail_measurable R) measurable_const,by simpa [p] using hprob⟩,?_⟩
  intro Z hZ
  change RepulsiveChaos.StepRest.speedTail R Z ≤ C*p at hZ
  change (∑ i  ∈  Finset.univ.filter (fun i => R < ‖(Z i).2‖), (1+‖(Z i).2‖)) ≤ _
  calc
    _  ≤  ∑ i  ∈  Finset.univ.filter (fun i => R < ‖(Z i).2‖), (2*‖(Z i).2‖) := by
      apply Finset.sum_le_sum
      intro i hi
      linarith [(Finset.mem_filter.mp hi).2]
    _ = 2*RepulsiveChaos.StepRest.speedTail R Z := by
      rw [←Finset.mul_sum,Finset.sum_filter]
      rfl
    _  ≤  _ := by linarith
end ChaosF.Proofs
