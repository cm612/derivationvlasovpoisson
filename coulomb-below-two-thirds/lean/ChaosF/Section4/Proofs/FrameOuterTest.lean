module
public import ChaosF.Section4.Proofs.FrameOuterKernel
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelOuter
public import ChaosF.Gen.KernelTime

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical
open scoped ENNReal

set_option maxHeartbeats 750000 in
/-- Exact fixed-time outer test with a confidence-independent leading
constant. The four GLZ terms use the Part F likelihood parameter. -/
theorem frame_outer_test_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cdata cdata : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a → ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cdata cdata → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      productLaw E.f t N {Z | C * a * likelihoodScale N < |scoreSumS E.s E.f (fun x => E.K N x - nearK E χ N x) t Z|} ≤ ENNReal.ofReal (Real.exp (-a * likelihoodScale N)) := by
  by_cases hC : 0<Cdata
  swap
  · exact ⟨1,one_pos,fun a ha=>⟨0,fun E hE=>(hC hE.data.C_pos).elim⟩⟩
  let M := |Cdata| * (∫ v : Pos, Real.exp (-(cdata*‖v‖)))
  let J := ∫ w : Pos, (1+‖w‖)^(-(4:ℝ))
  let A := 4*Real.pi*M+1
  let D := 8*Cdata^2*(16*M*J+9*A^2)
  have hM : 0 ≤ M := mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hJ : 0 ≤ J := integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨Cg,hCg,hglz⟩ := CoulombCutoff.glz_tail
  let W := 2*Real.sqrt D + 10*Cdata*A + 8*Cdata
  have hW : 0 < W := by dsimp [W]; positivity
  let C := 2*Cg*W*Real.exp 1
  have hC0 : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC0,?_⟩
  intro a ha
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge ((2*a)^2)
  refine ⟨N₀,?_⟩
  intro E hE hET N hN hN' t ht
  let f := E.f
  have hf : DensData T pad Cdata cdata f := (hET ▸ hE.data).toDensData
  have hs : VelData T pad Cdata E.s := hET ▸ hE.vel
  have hN1 : 1 ≤ N := by omega
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN1
  let p := likelihoodScale N
  let τ := scTau N
  let q := 2*a*p
  let K := RepulsiveChaos.outerForce χ frameOuterDelta (1/2) N
  let H := centredS E.s f K t
  have hτ : 0 < τ := Real.rpow_pos_of_pos hn _
  have hτ1 : τ ≤ 1 := (future_step_scales N hN').2.2.2.2.2.2.2.2.1
  have hp1 : 1 ≤ p := Real.one_le_rpow hn1 (by norm_num [eta])
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have hq2 : 2 ≤ q := by dsimp [q]; nlinarith
  have hq : 0 < q := by linarith
  have hpτ : 1 ≤ p*τ := by
    dsimp [p,τ,likelihoodScale,scTau,powScale]
    rw [← Real.rpow_add hn]
    exact Real.one_le_rpow hn1 (by norm_num [eta])
  have hqτ : 1 ≤ q*τ := by
    dsimp [q]
    rw [mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_left hpτ (show 0 ≤ 2*a by linarith)]
  have haN : 2*a ≤ Real.sqrt N := by
    have hh : (2*a)^2 ≤ (N:ℝ) := hN₀.trans (by exact_mod_cast hN)
    nlinarith [Real.sq_sqrt hn.le,Real.sqrt_nonneg (N:ℝ)]
  have hqNt : q ≤ (N:ℝ)*τ^2 := by
    calc q ≤ Real.sqrt N * p := mul_le_mul_of_nonneg_right haN hp.le
      _ ≤ _ := by
        have he : (N:ℝ)*τ^2=(N:ℝ)^(1+(-100194*eta)*2:ℝ) := by
          unfold τ scTau powScale
          rw [←Real.rpow_natCast,←Real.rpow_mul hn.le]
          calc _ = (N:ℝ)^(1:ℝ)*(N:ℝ)^((-100194*eta)*2) := by norm_num
               _ = _ := by rw [←Real.rpow_add hn]
        rw [he,Real.sqrt_eq_rpow]
        dsimp [p,likelihoodScale]
        rw [←Real.rpow_add hn]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hqNt1 : q ≤ (N:ℝ)*τ := hqNt.trans
    (mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hτ1 hτ.le]) hn.le)
  have hK := RepulsiveChaos.outer_kernel_bounds (δ:=frameOuterDelta) (σ:=1/2) hχ hN1 (by norm_num) (by norm_num)
  rw [frame_outer_tau] at hK
  have hrows := gen_outer_centred_rows hf hs (gen_stop_padded hf ht) (δ:=frameOuterDelta) (σ:=1/2) hχ hN1 (by norm_num) (by norm_num) (by rwa [frame_outer_tau])
  rw [frame_outer_tau] at hrows
  have hH := gen_centredS_facts hf hs K hK.1.measurable hK.2.1
    ⟨τ⁻¹^2,by positivity,hK.2.2.2.1⟩ t (gen_stop_padded hf ht)
  haveI : IsProbabilityMeasure (markLaw f t) := gen_markLaw_prob hf (gen_stop_padded hf ht)
  have hR : 0 ≤ D/τ := by positivity
  have hS : 0 ≤ 8*Cdata*τ⁻¹^2 := by positivity
  have hA' : ∀ z, ∫ z', |H z z'| ∂markLaw f t ≤ 10*Cdata*A := hrows.1
  have hA'' : ∀ z', ∫ z, |H z z'| ∂markLaw f t ≤ 10*Cdata*A := by
    intro z
    have he : (∫ w, |H w z| ∂markLaw f t) = (∫ w, |H z w| ∂markLaw f t) := by
      congr 1
      funext w
      rw [show H w z = H z w from hH.2.2.2.1 w z]
    rw [he]
    exact hA' z
  have hnorms := CoulombCutoff.glz_norms_of_bounds (markLaw f t) H hH.1
    (show 0 ≤ 10*Cdata*A by positivity) hA' hA'' hrows.2.1 hrows.2.2
  have hsqrt1 : Real.sqrt q * Real.sqrt (D/τ) ≤ q*Real.sqrt D := by
    rw [← Real.sqrt_mul hq.le]
    calc _ ≤ Real.sqrt (q^2*D) := by
          apply Real.sqrt_le_sqrt
          rw [← mul_div_assoc]
          apply (div_le_iff₀ hτ).mpr
          nlinarith only [mul_le_mul_of_nonneg_left hqτ (show 0 ≤ q*D by positivity)]
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg q),Real.sqrt_sq hq.le]
  have hsqrt2 : Real.sqrt q * Real.sqrt (D/τ) ≤ Real.sqrt N*Real.sqrt D := by
    rw [← Real.sqrt_mul hq.le,← Real.sqrt_mul hn.le,← mul_div_assoc]
    apply Real.sqrt_le_sqrt
    apply (div_le_iff₀ hτ).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hqNt1 hD]
  have hqpow : q^(3/2:ℝ) = q*Real.sqrt q := by
    rw [Real.sqrt_eq_rpow,mul_comm,← Real.rpow_add_one hq.ne']
    congr 1
    ring
  have hthird : q^(3/2:ℝ)/Real.sqrt N * Real.sqrt (D/τ) ≤ q*Real.sqrt D := by
    rw [hqpow]
    calc _ = q*(Real.sqrt q*Real.sqrt (D/τ))/Real.sqrt N := by ring
      _ ≤ q*Real.sqrt D := (div_le_iff₀ (Real.sqrt_pos.2 hn)).mpr
        (by nlinarith only [mul_le_mul_of_nonneg_left hsqrt2 hq.le])
  have hfourth : q^2/(N:ℝ)*(8*Cdata*τ⁻¹^2) ≤ q*(8*Cdata) := by
    rw [inv_pow]
    have he : q^2/(N:ℝ)*(8*Cdata*(τ^2)⁻¹) = (q^2*(8*Cdata))/((N:ℝ)*τ^2) := by
      field_simp
    rw [he]
    exact (div_le_iff₀ (by positivity)).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left hqNt (show 0 ≤ q*(8*Cdata) by positivity)])
  have hWb : Real.sqrt q*Real.sqrt (D/τ) + q*(10*Cdata*A) +
      q^(3/2:ℝ)/Real.sqrt N*Real.sqrt (D/τ) + q^2/N*(8*Cdata*τ⁻¹^2) ≤ q*W := by
    dsimp [W]
    linarith only [hsqrt1,hthird,hfourth]
  have hu : 0 < C*a*p := by positivity
  have htail := hglz (markLaw f t) H hH.1 hH.2.2.2.1
    (fun z => (hH.2.2.2.2.1 z).2)
    (Real.sqrt_nonneg _) (show 0 ≤ 10*Cdata*A by positivity) (Real.sqrt_nonneg _) hS
    hnorms.1 hnorms.2.1 hnorms.2.2.1 hnorms.2.2.2 N hN1 q hq2 (C*a*p) hu
  have hscore (Z : Config N) :
      scoreSumS E.s f K t Z = (N:ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, H (Z i) (Z j) := by
    unfold scoreSumS pairSum charge H
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Finset.univ.filter (fun j : Fin N => i < j) = Finset.Ioi i by ext j; simp]
  have hrat : Cg*(Real.sqrt q*Real.sqrt (D/τ) + q*(10*Cdata*A) +
      q^(3/2:ℝ)/Real.sqrt N*Real.sqrt (D/τ) + q^2/N*(8*Cdata*τ⁻¹^2))/(C*a*p)
        ≤ Real.exp (-1) := by
    apply (div_le_iff₀ hu).mpr
    have hh := mul_le_mul_of_nonneg_left hWb hCg.le
    have he : Real.exp (-1)*(C*a*p) = Cg*(q*W) := by
      dsimp [C,q]
      rw [Real.exp_neg]
      field_simp
    rw [he]
    exact hh
  have hrat0 : 0 ≤ Cg*(Real.sqrt q*Real.sqrt (D/τ) + q*(10*Cdata*A) +
      q^(3/2:ℝ)/Real.sqrt N*Real.sqrt (D/τ) + q^2/N*(8*Cdata*τ⁻¹^2))/(C*a*p) := by positivity
  rw [frame_outer_kernel hχ hE N hN']
  change productLaw f t N {Z | C*a*p < |scoreSumS E.s f K t Z|}≤_
  calc _ ≤ (productLaw f t N) {Z | C*a*p ≤ |scoreSumS E.s f K t Z|} :=
      measure_mono (fun Z hz => (show C*a*p ≤ |scoreSumS E.s f K t Z| from le_of_lt (show C*a*p < |scoreSumS E.s f K t Z| from hz)))
    _ ≤ _ := by
      have he : productLaw f t N = Measure.pi (fun _ : Fin N => markLaw f t) := rfl
      rw [he]
      simp_rw [hscore]
      refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
      calc _ ≤ (Real.exp (-1))^q := Real.rpow_le_rpow hrat0 hrat hq.le
        _ = Real.exp (-q) := by rw [← Real.exp_mul]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [q]; nlinarith)

end ChaosF.Proofs
