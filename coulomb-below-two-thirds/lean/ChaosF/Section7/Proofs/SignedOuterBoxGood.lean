module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.SignedPhaseBox
public import ChaosF.Section7.OuterDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Filter
open scoped ENNReal Topology

/-- The exponential mark tail dominates both the array confidence and the
polynomial clipping-price multiplier. -/
theorem signed_outer_box_scales (a C b : ℝ) (ha : 0 < a) (hC : 0 ≤ C) (hb : 0 < b) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
      (N:ℝ)*C*Real.exp (-b*(N:ℝ)) ≤ Real.exp (-a*likelihoodScale N) ∧
      (N:ℝ)*scGam N*(C*Real.exp (-b*(N:ℝ))) ≤ 1 := by
  have hExp := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (b/2) (by positivity)
  have hExp' : Tendsto (fun x : ℝ => C*(x^((2:ℝ))*Real.exp (-(b/2)*x))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hExp
  have he : ∀ᶠ N : ℕ in atTop, C*((N:ℝ)^((2:ℝ))*Real.exp (-(b/2)*(N:ℝ))) < 1 :=
    (hExp'.comp tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds (by norm_num))
  have ht := tendsto_rpow_neg_atTop (y:=0.899685) (by norm_num)
  have ht' : Tendsto (fun x : ℝ => a*x^(-0.899685:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul ht
  have hf : ∀ᶠ N : ℕ in atTop, a*(N:ℝ)^(-0.899685:ℝ)<b/2 :=
    (ht'.comp tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds (by positivity))
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (he.and hf)
  refine ⟨N₀,?_⟩
  intro N hN hN₁
  let x : ℝ := N
  have hx : 1 ≤ x := by change (1:ℝ)≤(N:ℝ); exact_mod_cast hN₁
  have hx₀ : 0 < x := by linarith
  obtain ⟨heN,hfN⟩ := hN₀ N hN
  have hs : C*(x^2*Real.exp (-(b/2)*x)) ≤ 1 := by
    rw [←Real.rpow_natCast]
    exact heN.le
  have hp : a*likelihoodScale N ≤ (b/2)*x := by
    have hp' : likelihoodScale N = x^(0.100315:ℝ) := by norm_num [likelihoodScale,eta,x]
    rw [hp']
    apply (div_le_iff₀ hx₀).mp
    rw [mul_div_assoc]
    have hdiv : x^(0.100315:ℝ)/x=x^(-0.899685:ℝ) := by
      calc
        _ = x^(0.100315:ℝ)/x^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [←Real.rpow_sub hx₀]; norm_num
    rw [hdiv]
    exact hfN.le
  have hΓ : scGam N ≤ x := by
    change x^(108819*eta) ≤ x
    exact (Real.rpow_le_rpow_of_exponent_le hx (show 108819*eta≤1 by norm_num [eta])).trans_eq
      (Real.rpow_one x)
  have hx₂ : x ≤ x^2 := by nlinarith
  constructor
  · change x*C*Real.exp (-b*x) ≤ _
    calc
      _ = (C*(x*Real.exp (-(b/2)*x)))*Real.exp (-(b/2)*x) := by
        rw [show -b*x=-(b/2)*x+(-(b/2)*x) by ring,Real.exp_add]; ring
      _ ≤ 1*Real.exp (-(b/2)*x) := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx₂ (Real.exp_nonneg _)) hC).trans hs)
        (Real.exp_nonneg _)
      _ ≤ _ := by rw [one_mul]; apply Real.exp_le_exp.mpr; linarith
  · change x*scGam N*(C*Real.exp (-b*x)) ≤ 1
    have hxb : x*scGam N ≤ x^2 := (mul_le_mul_of_nonneg_left hΓ hx₀.le).trans_eq (by ring)
    calc
      _ ≤ x^2*(C*Real.exp (-b*x)) :=
        mul_le_mul_of_nonneg_right hxb (mul_nonneg hC (Real.exp_nonneg _))
      _ ≤ C*(x^2*Real.exp (-(b/2)*x)) := by
        rw [←mul_assoc,mul_comm (x^2) C,mul_assoc]
        gcongr
        linarith [mul_pos hb hx₀]
      _ ≤ 1 := hs

/-- The actual polynomial phase box on one array and its one-mark tail
both hold at the required outer-step scales. -/
theorem signed_outer_box_good (T pad Cf cf K a : ℝ)
    (hCf : 0 < Cf) (hcf : 0 < cf) (hK : 0 ≤ K) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ {f : ℝ → Phase → ℝ}, BaseData T pad Cf cf f →
      ∀ s∈Icc 0 T, ∀ (μ : Measure Phase) [IsProbabilityMeasure μ],
      μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f s →
      ∀ (N : ℕ), N₀ ≤ N → 1 ≤ N →
      let Q := Metric.closedBall (0:Phase) (N:ℝ)
      let G := {Z : Config N | ∀ i, ‖Z i‖ ≤ (N:ℝ)}
      SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧ (N:ℝ)*scGam N*μ.real Qᶜ ≤ 1 := by
  obtain ⟨B,hB,hTail⟩ := dns_stop_mark_tail T pad Cf cf hCf hcf
  obtain ⟨B',hB',hBox'⟩ := signed_phase_box T pad Cf cf hCf hcf
  let C := K*(B+B')
  obtain ⟨N₀,hN₀⟩ := signed_outer_box_scales a C (cf/2) ha (by unfold C; positivity) (by positivity)
  refine ⟨N₀,?_⟩
  intro f hf s hs μ hprob hμ N hN hN₁
  dsimp only
  let Q := Metric.closedBall (0:Phase) (N:ℝ)
  obtain ⟨hG,hGp⟩ := hBox' hf s hs μ K hK hμ N N
  obtain ⟨hp,hμp⟩ := hN₀ N hN hN₁
  have h₁ : K*B' ≤ C := by unfold C; nlinarith
  have h₂ : K*B ≤ C := by unfold C; nlinarith
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨⟨hG,hGp.trans (ENNReal.ofReal_le_ofReal ?_)⟩,?_⟩
  · rw [one_mul]
    refine le_trans ?_ hp
    calc
      _ = (N:ℝ)*(K*B')*Real.exp (-(cf/2)*(N:ℝ)) := by ring
      _ ≤ _ := by gcongr
  · have htail : μ Qᶜ ≤ ENNReal.ofReal (C*Real.exp (-(cf/2)*(N:ℝ))) := by
      calc
        _ ≤ (ENNReal.ofReal K • RepulsiveChaos.markLaw f s) Qᶜ := hμ _
        _ ≤ ENNReal.ofReal (K*(B*Real.exp (-(cf/2)*(N:ℝ)))) := by
          rw [Measure.smul_apply,ENNReal.ofReal_mul hK]
          apply mul_le_mul_of_nonneg_left _ bot_le
          have ht := hTail f hf.toDensData s hs (N:ℝ)
          have hQ : Qᶜ={z : Phase | (N:ℝ)<‖z‖} := by
            ext z
            simp [Q,Metric.mem_closedBall,dist_zero_right,not_le]
          rwa [hQ]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [←mul_assoc]; gcongr)
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
    rw [ENNReal.toReal_ofReal (by positivity)] at ht
    exact (mul_le_mul_of_nonneg_left ht (by unfold scGam powScale; positivity)).trans hμp

end ChaosF.S7
