module
public import RieszChaos.ProofsB.Mid.MidE2SmallEval
public import RieszChaos.ProofsB.Mid.MidIndependentFiveIdentity
public import RieszChaos.ProofsB.Mid.MidPrimitiveRegBound
public import RieszChaos.ProofsB.Mid.MidShiftedTripleFacts
public import RieszChaos.ProofsB.Mid.MidMutualSmallActualSums
public import RieszChaos.ProofsB.Mid.MidPhysicalSmallMeas
public import RieszChaos.ProofsB.Mid.MidUniformAllExponent
public import RieszChaos.ProofsB.Mid.MidResidualScalePositive
public import RieszChaos.ProofsB.Mid.MidDerivativeShellCover
public import RieszChaos.ProofsB.N2.N2Scales
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
/-- Uniform E2 inner and slow mutual pieces (indices 9 and 10).
Both are checked on the true physical law, with the sharp c and ν³
factors and only the ordinary M3 row as an explicit input. -/
theorem mid_uniform_E2_small {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hα2 : α  ≤  2) (hdα : ∀ z∈K,(sc z).d  ≤  2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (hrow : ∀ η : ℝ,0<η → ∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let g := midPrimitiveG (shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s)
      ∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂(vlasovMeasure f s)  ≤  ENNReal.ofReal (C*(N:ℝ)^η*midD (sc z) N)) :
    ∀ slow : Bool,∀ η : ℝ,0<η → ∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let V := midPhysicalE2Part (N:=N) α T f Φ χ (sc z) s (if slow then 10 else 9)
      Measurable V ∧
      (∫⁻ X,ENNReal.ofReal |V X| ∂(productLaw f s N))  ≤  ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) := by
  intro slow η hη
  let ε := η/4
  have hε : 0<ε := by positivity
  obtain ⟨d₀,A₀,hd₀,hd₀half,hd₀α,hA,HA,Hpow⟩ := mid_uniform_all_exponent hsc hα2 hdα hε
  obtain ⟨C₁,C₂,hC₁,hC₂,H⟩ := mid_mutual_small_actual_sums hα hα2 hd₀ hd₀α hb hframe hχ
  obtain ⟨Cg,hCg,HG⟩ := hrow ε hε
  obtain ⟨Cj,hCj,HJ⟩ := shellMidScaleData_eventually_shellJ_le hsc hε
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  have Hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh zero_lt_one
  let C := 2*(C₁+C₂)*(Cg+1)*(Cj+1)
  have hC : 0  ≤  C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [HA,HG,HJ,Hh,Hsmall,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc,eventually_ge_atTop (1:ℕ)] with N ha hg hj hh hsmall hp hbsc hN z hz s hs V
  let a := sc z
  obtain ⟨hr,hhpos,_,_,_,he,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hbsc z hz
  have hB1 : a.B N  ≤  1 := by change (sc z).B N  ≤  1; linarith
  have hh1 : a.h N  ≤  1 := (by simpa only [mul_one] using hh z hz : a.h N  ≤  Ch*(N:ℝ)^(-hsc.delta)).trans (by simpa using hsmall)
  have hN0 : 0<N := Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hn : (1:ℝ)  ≤  N := by exact_mod_cast hN
  have hn0 : 0<(N:ℝ) := by linarith
  have hqN : 1  ≤  (N:ℝ)^ε := Real.one_le_rpow hn hε.le
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let p := shlP T (a.h N) α χ (a.r N) f Φ s
  let g := midPrimitiveG p
  let A := n2A α f χ (a.B N) (a.c N) (a.nu N) (a.L N) s Φ
  let U₁ (i k : Phase) := χ (‖i.1-k.1‖/a.c N)•rieszKernel α (i.1-k.1)
  let U₂ (i k : Phase) := χ (‖i.2-k.2‖/a.nu N)•midAnnulusSpace α χ (a.c N) (a.B N) (i.1-k.1)
  let U := if slow then U₂ else U₁
  let D := Cg*(N:ℝ)^ε*midD a N
  have hD : 0  ≤  D := by unfold D midD; positivity
  obtain ⟨Cp,hCp,HP⟩ := mid_primitive_reg_bound hα hb hframe hχ hr
  obtain ⟨_,_,hgm,hgb⟩ := HP s hs _ hhpos hh1
  have hAm := mid_N2_A_measurable hframe hs hL.le hL1 hχ hc hB hν
  obtain ⟨hU1,hU2,_,_⟩ := mid_physical_small_measurable hα hα2 hb hframe hχ hc hcB hB1 hν hs'
  have hUm : Measurable (Function.uncurry U) := by cases slow <;> simpa [U] using ‹Measurable (Function.uncurry _)›
  have hVm : Measurable (fun X : Config N=>V X) := by
    have hE (X : Config N) : V X=((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>midShiftedEval N A g (fun i _ k=>U i k) true (X i) (X j) (X k)) := by
      cases slow
      · exact (mid_E2_small_eval α T f Φ χ a s X).1
      · exact (mid_E2_small_eval α T f Φ χ a s X).2
    simp_rw [hE]
    exact mid_shifted_sum_measurable _ (mid_shifted_eval_measurable A g (fun i _ k=>U i k) true hAm hgm (hUm.comp (measurable_fst.prodMk measurable_snd.snd)))
  refine ⟨hVm,?_⟩
  obtain ⟨_,_,HV1,HV2⟩ := H s hs _ hL hL1 _ _ _ hc hcB hB1 hν N hN0 g hgm (ENNReal.ofReal D) (hg z hz s hs)
  let J := (shellJ (a.B N) (a.c N/2):ℝ)
  have hJ : J  ≤  (Cj+1)*(N:ℝ)^ε := by
    have Hj' : J  ≤  (shellJ (a.B N) (a.c N):ℝ)+1 := by unfold J; exact_mod_cast mid_shell_count_half hB hc
    exact Hj'.trans (by have hj' := hj z hz; nlinarith)
  have hpow (x : ℝ) (hx : 0<x) (hlo : (N:ℝ)^(-A₀)  ≤  x) (hhi : x  ≤  1) : x^(1+d₀)  ≤  (N:ℝ)^ε*x^(1+a.d) := by
    rw [show 1+d₀=d₀-a.d+(1+a.d) by ring,Real.rpow_add hx]
    exact mul_le_mul_of_nonneg_right (Hpow N hN z hz x hlo hhi) (by positivity)
  have hcPow := hpow _ hc (ha z hz).2.2.1 (hcB.trans hB1)
  have hBPow := hpow _ hB (ha z hz).2.2.2.1 hB1
  have hEpow : (N:ℝ)^(3*ε)  ≤  (N:ℝ)^η := Real.rpow_le_rpow_of_exponent_le hn (by unfold ε; linarith)
  have hR := (mid_residual_scale_positive a N hr hhpos hc hB hL he hν).1
  rw [abs_of_nonneg hR]
  -- This last comparison is just the corresponding summand of mid1First.
  have hR1 : mid1First a N  ≤  midRawResidualScale a N := by
    unfold midRawResidualScale
    have hU := (mid_residual_scale_positive a N hr hhpos hc hB hL he hν).2
    have hRest : 0  ≤  a.h N^(-(1:ℝ)/2)*a.r N^a.d+a.r N^a.d+Real.sqrt (a.h N)*a.r N^a.d+mid1Second a N+
        mid2First a N+mid2Second a N+mid3 a N+midD a N*a.B N^a.d+a.r N^a.d*a.L N^2*a.B N^a.d+midC1 a N*midM1 a N := by
      simp only [mid1Second,mid2First,mid2Second,mid3,midU,midD,midG,midM1,midM2,midC1,midC2,midKappa,midX]
      positivity
    linarith
  cases slow
  · have hV : V=fun X=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>(g ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-g (X i) (X j)) (U₁ (X i) (X k))) := funext fun X=>(mid_E2_small_eval α T f Φ χ a s X).1
    rw [hV]
    refine HV1.trans ?_
    rw [show 2*((N:ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (C₁*a.c N^(1+d₀)))=ENNReal.ofReal (2*(N:ℝ)*D*(C₁*a.c N^(1+d₀))) by
      rw [ENNReal.ofReal_mul (show 0  ≤  2*(N:ℝ)*D by positivity),ENNReal.ofReal_mul (show 0  ≤  2*(N:ℝ) by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ)  ≤  2),ENNReal.ofReal_natCast]; norm_num; ac_rfl]
    apply ENNReal.ofReal_le_ofReal
    unfold D
    calc _   ≤   2*(N:ℝ)*(Cg*(N:ℝ)^ε*midD a N)*(C₁*((N:ℝ)^ε*a.c N^(1+a.d))) := by gcongr
      _ = 2*C₁*Cg*(N:ℝ)^(2*ε)*((N:ℝ)*midD a N*a.c N^(1+a.d)) := by rw [show 2*ε=ε+ε by ring,Real.rpow_add hn0]; ring
      _   ≤   C*(N:ℝ)^η*mid1First a N := by
        have hcoef : 2*C₁*Cg  ≤  C := by
          unfold C
          calc _ = (2*C₁*Cg)*1 := by ring
            _  ≤  _ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hC₂) (by norm_num)) (le_add_of_nonneg_right zero_le_one) hCg (by positivity)) (by linarith) zero_le_one (by positivity)
        have hp : (N:ℝ)^(2*ε)  ≤  (N:ℝ)^η := Real.rpow_le_rpow_of_exponent_le hn (by unfold ε; linarith)
        have hterm : (N:ℝ)*midD a N*a.c N^(1+a.d) ≤ mid1First a N := by
          unfold mid1First
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by unfold midD; positivity)
        exact mul_le_mul (mul_le_mul hcoef hp (by positivity) hC) hterm (by unfold midD; positivity) (by positivity)
      _   ≤   _ := mul_le_mul_of_nonneg_left hR1 (by positivity)
  · have hV : V=fun X=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>(g ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-g (X i) (X j)) (U₂ (X i) (X k))) := funext fun X=>(mid_E2_small_eval α T f Φ χ a s X).2
    rw [hV]
    refine HV2.trans ?_
    rw [show 2*((N:ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (C₂*J*a.nu N^3*a.B N^(1+d₀)))=ENNReal.ofReal (2*(N:ℝ)*D*(C₂*J*a.nu N^3*a.B N^(1+d₀))) by
      rw [ENNReal.ofReal_mul (show 0  ≤  2*(N:ℝ)*D by positivity),ENNReal.ofReal_mul (show 0  ≤  2*(N:ℝ) by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ)  ≤  2),ENNReal.ofReal_natCast]; norm_num; ac_rfl]
    apply ENNReal.ofReal_le_ofReal
    unfold D
    calc _   ≤   2*(N:ℝ)*(Cg*(N:ℝ)^ε*midD a N)*(C₂*((Cj+1)*(N:ℝ)^ε)*a.nu N^3*((N:ℝ)^ε*a.B N^(1+a.d))) := by gcongr
      _ = 2*C₂*Cg*(Cj+1)*(N:ℝ)^(3*ε)*((N:ℝ)*midD a N*(a.B N^(1+a.d)*a.nu N^3)) := by
        rw [show 3*ε=ε+ε+ε by ring,Real.rpow_add hn0,Real.rpow_add hn0]; ring
      _   ≤   C*(N:ℝ)^η*mid1First a N := by
        have hcoef : 2*C₂*Cg*(Cj+1)  ≤  C := by
          unfold C
          exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hC₁) (by norm_num)) (le_add_of_nonneg_right zero_le_one) hCg (by positivity)) (by positivity)
        have hterm : (N:ℝ)*midD a N*(a.B N^(1+a.d)*a.nu N^3) ≤ mid1First a N := by
          unfold mid1First
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by unfold midD; positivity)
        exact mul_le_mul (mul_le_mul hcoef hEpow (by positivity) hC) hterm (by unfold midD; positivity) (by positivity)
      _   ≤   _ := mul_le_mul_of_nonneg_left hR1 (by positivity)
end RieszChaos.ProofsB
