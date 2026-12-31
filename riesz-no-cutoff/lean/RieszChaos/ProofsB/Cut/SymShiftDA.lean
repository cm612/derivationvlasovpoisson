module
public import RieszChaos.ProofsB.Cut.SymShiftFixed
public import RieszChaos.ProofsB.Mid.MidUniformE2DA

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology Interval InnerProductSpace

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 760000 in
theorem cut_sym_E2_DA_measurable (Lw : CutTrial) (ρ : ℕ → ℝ) (hsy : cut_sym_data Lw ρ)
    (hfix : cut_sym_fixed Lw ρ) {N : ℕ}
    {sc : MidScales} (hsc : MidPhysicalScales sc N)
    {s : ℝ} (hs : s∈Icc (0:ℝ) Lw.T) :
    Measurable (cut_sym_part Lw ρ (N:=N) sc s 3) := by
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  have hα2 : (2:ℝ) ≤ 2 := le_rfl
  have hb := hsy.base
  have hframe := hsy.frame
  have hχ := Lw.hχ
  obtain ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  have hs' : s∈profileTimeInterval Lw.T := ⟨hs.1,by linarith [hs.2]⟩
  let p := cut_sym_p Lw ρ N (sc.r N) (sc.h N) s
  let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
  let A := n2A 2 Lw.g Lw.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Lw.flow.Φ
  let D1 (i k : Phase) := fderiv ℝ (fun v : Pos=>A (i.1,v) k) i.2
  let D2 (i k : Phase) := fderiv ℝ (fun v : Pos=>A i (k.1,v)) k.2
  let Δ (i : Fin N) (X : Config N) := rieszAcceleration 2 X i-rieszField 2 Lw.g s (position (X i))
  have htri (u : ℝ) (hu : u∈Icc 0 (sc.L N)) : |1-u/sc.L N| ≤ 1 := by
    rw [abs_le]; exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,by have := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/sc.L N) := measurable_const.sub (measurable_id.div_const _)
  obtain ⟨hAm,hD1m⟩ := mid_impulse_joint_measurable hα.1 hb hframe hχ hs hL hL1 hc hcB hν _ hmtri htri
  have hD2m := mid_second_impulse_joint_measurable hα.1 hb hframe hχ hs hL hL1 hc hcB hν _ hmtri htri
  obtain ⟨_,_,hgm,_⟩ := hfix N _ _ _ hr hh hh1 hs
  have he := funext (cut_sym_E2_DA_eval (N:=N) Lw ρ sc s)
  rw [he]
  have hAm' : Measurable (Function.uncurry A) := hAm
  have hgm' : Measurable (Function.uncurry g) := hgm
  have hD1m' : Measurable (Function.uncurry D1) := hD1m
  have hD2m' : Measurable (Function.uncurry D2) := hD2m
  exact mid_DA_sum_measurable A g D1 D2 Δ hAm' hgm' hD1m' hD2m' (ind_force_measurable hα hb hs')

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 760000 in
theorem cut_sym_E2_DA_actual_bound (Lw : CutTrial) (ρ : ℕ → ℝ) (hsy : cut_sym_data Lw ρ)
    (hfix : cut_sym_fixed Lw ρ) {d τ : ℝ}
    (hd : 0 ≤ d) (hdhalf : d < 1/2) (hdα : d ≤ 2-(2:ℝ))
    (hτ : 0 < τ) (hτ1 : τ < 1) :
    ∃ L₀ C Cw CF CE : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ 0≤Cw ∧ 0≤CF ∧ 0≤CE ∧
      ∀ (N : ℕ),0<N→∀ (a : MidScales),MidPhysicalScales a N→a.L N ≤ L₀→a.B N ≤ a.L N→2*a.B N ≤ 1→a.nu N ≤ 1→
      ∀ s∈Icc (0:ℝ) Lw.T,
      let g := midPrimitiveG (cut_sym_p Lw ρ N (a.r N) (a.h N) s)
      ∀ D W : ℝ≥0∞,
      (∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂(vlasovMeasure Lw.g s) ≤ D)→
      (∀ i (x : Pos),∫⁻ j,ENNReal.ofReal (‖g i j‖*‖rieszKernel 2 (x-position j)‖) ∂(vlasovMeasure Lw.g s) ≤ W)→
      let R := ENNReal.ofReal (C*(shellJ (a.B N) (a.c N)+1 : ℕ)*a.L N^2*a.B N^d)
      let Rw := ENNReal.ofReal (Cw*(shellJ (a.B N) (a.c N)+1 : ℕ)*(a.c N^(-τ)*a.B N^(2-(2:ℝ))+(a.nu N)⁻¹*a.B N^(4-2*(2:ℝ))+a.L N^2*a.B N^d))
      let V := cut_sym_part Lw ρ (N:=N) a s 3
      Measurable V ∧ (∫⁻ X,ENNReal.ofReal |V X| ∂(productLaw Lw.g s N)) ≤
      2*((N:ℝ≥0∞)*ENNReal.ofReal (CF*(N:ℝ)^(-(1+d)/3))*(D*R)+W*R+D*Rw+ENNReal.ofReal (3*CE)*(D*R)) := by
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  have hα2 : (2:ℝ) ≤ 2 := le_rfl
  have hb := hsy.base
  have hframe := hsy.frame
  have hχ := Lw.hχ
  obtain ⟨L₀,C,Cw,CF,CE,hL₀,hL₀1,hC,hCw,hCF,hCE,H⟩ := mid_N8_DA_actual hα hα2 hd hdhalf hdα hτ hτ1 hb hframe hχ
  refine ⟨L₀,C,Cw,CF,CE,hL₀,hL₀1,hC,hCw,hCF,hCE,?_⟩
  intro N hN a hsc hLL hBL hB2 hν1 s hs g D W hDr hWr R Rw V
  obtain ⟨hr,hhp,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  refine ⟨cut_sym_E2_DA_measurable Lw ρ hsy hfix (sc:=a) ⟨hr,hhp,hh1,hc,hcB,hν,hL,hL1⟩ hs,?_⟩
  obtain ⟨_,_,hgm,_⟩ := hfix N _ _ _ hr hhp hh1 hs
  have HD := H s hs _ hL hLL _ _ _ hc hcB hBL hB2 hν hν1 N hN g hgm D W hDr hWr
  have heV := funext (cut_sym_E2_DA_eval (N:=N) Lw ρ a s)
  unfold V
  rw [heV]
  exact HD

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 760000 in
theorem cut_sym_uniform_E2_DA (Lw : CutTrial) (ρ : ℕ → ℝ) (hsy : cut_sym_data Lw ρ)
    (hfix : cut_sym_fixed Lw ρ)
    {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z∈K,(sc z).d ≤ 2-2)
    (hrows : ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) Lw.T,
      let g := midPrimitiveG (cut_sym_p Lw ρ N ((sc z).r N) ((sc z).h N) s)
      let μ := vlasovMeasure Lw.g s
      (∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midD (sc z) N)) ∧
      (∀ i,∀ x : Pos,∫⁻ j,ENNReal.ofReal (‖g i j‖*‖rieszKernel 2 (x-position j)‖) ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*((sc z).r N)^(sc z).d))) :
    ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) Lw.T,
      let V := cut_sym_part Lw ρ (N:=N) (sc z) s 3
      Measurable V ∧
      (∫⁻ X,ENNReal.ofReal |V X| ∂(productLaw Lw.g s N)) ≤ ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) := by
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  have hα2 : (2:ℝ) ≤ 2 := le_rfl
  have hb := hsy.base
  have hframe := hsy.frame
  have hχ := Lw.hχ
  intro η hη
  let ε := η/8
  have hε : 0<ε := by positivity
  obtain ⟨d₀,A₀,hd₀,hd₀half,hd₀α,hA,hDdiff,HA,Hpow⟩ := mid_uniform_all_exponent_strong hsc hα2 hdα hε
  have hApos : 0<A₀ := by linarith
  let τ := min (ε/A₀) (1/2)
  have hτ : 0<τ := lt_min (div_pos hε hApos) (by norm_num)
  have hτ1 : τ<1 := (min_le_right _ _).trans_lt (by norm_num)
  have hAτ : A₀*τ ≤ ε := (mul_le_mul_of_nonneg_left (min_le_left _ _) hApos.le).trans_eq (by field_simp)
  obtain ⟨L₀,C,Cw,CF,CE,hL₀,hL₀1,hC,hCw,hCF,hCE,H⟩ := cut_sym_E2_DA_actual_bound Lw ρ hsy hfix hd₀ hd₀half hd₀α hτ hτ1
  obtain ⟨Cg,hCg,HG⟩ := hrows ε hε
  obtain ⟨Cj,hCj,HJ⟩ := shellMidScaleData_eventually_shellJ_le hsc hε
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  obtain ⟨CL,hCL,HL⟩ := hsc.L_little_h
  have Hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh zero_lt_one
  have HLsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCL hL₀
  let M := 1+C+Cw+CF+CE+Cg+Cj
  have hM : 1 ≤ M := by unfold M; linarith
  refine ⟨10*M^8,by positivity,?_⟩
  filter_upwards [HA,HG,HJ,Hh,HL,Hsmall,HLsmall,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc,eventually_ge_atTop (1:ℕ)] with N ha hg hj hh hl hsmall hlsmall hp hbasic hN z hz s hs V
  let a := sc z
  obtain ⟨hr,hhp,_,_,_,he,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hbasic z hz
  have hc1 : a.c N ≤ 1 := hcB.trans (hBL.trans hL1)
  have hB1 : a.B N ≤ 1 := hBL.trans hL1
  have hh1 : a.h N ≤ 1 := (hh z hz).trans (by simpa using hsmall)
  have hL' : a.L N ≤ L₀ := (hl z hz).trans ((mul_le_of_le_one_right (by positivity) hh1).trans (by simpa using hlsmall))
  have hN0 : 0<N := Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0<(N:ℝ) := by linarith
  have hqN : 1 ≤ (N:ℝ)^ε := Real.one_le_rpow hn hε.le
  let D := Cg*(N:ℝ)^ε*midD a N
  let W := Cg*(N:ℝ)^ε*a.r N^a.d
  let J := ((shellJ (a.B N) (a.c N)+1:ℕ):ℝ)
  let R := C*J*a.L N^2*a.B N^d₀
  let Rw := Cw*J*(a.c N^(-τ)*a.B N^(2-(2:ℝ))+(a.nu N)⁻¹*a.B N^(4-2*(2:ℝ))+a.L N^2*a.B N^d₀)
  let F := CF*(N:ℝ)^(-(1+d₀)/3)
  have hJ : J ≤ (Cj+1)*(N:ℝ)^ε := by
    have hj' := hj z hz
    unfold J
    push_cast
    nlinarith only [hj',hqN]
  have hMB : a.B N^d₀ ≤ (N:ℝ)^ε*a.B N^a.d := by
    rw [show d₀=d₀-a.d+a.d by ring,Real.rpow_add hB]
    exact mul_le_mul_of_nonneg_right (Hpow N hN z hz _ (ha z hz).2.2.2.1 hB1) (by positivity)
  have hcPow : a.c N^(-τ) ≤ (N:ℝ)^ε := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn0 _) (ha z hz).2.2.1 (by linarith)).trans ?_
    rw [←Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by nlinarith only [hAτ])
  have hBpow : a.B N^(2-(2:ℝ)) ≤ a.B N^a.d := Real.rpow_le_rpow_of_exponent_ge hB hB1 (hdα z hz)
  have hBpow2 : a.B N^(4-2*(2:ℝ)) ≤ a.B N^(2*a.d) := Real.rpow_le_rpow_of_exponent_ge hB hB1 (by linarith [hdα z hz])
  have hFpow : (N:ℝ)^(-(1+d₀)/3) ≤ (N:ℝ)^ε*(N:ℝ)^(-(1+a.d)/3) := by
    rw [←Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [hDdiff z hz])
  have hεη : 4*ε ≤ η := by unfold ε; linarith
  have hbudget := mid_DA_rate_uniform a N hN0 hn hε hεη hC hCw hCF hCE hCg hCj hr hhp hc hB hL hL1 he hν (show 0 ≤ J by unfold J; positivity) hJ hMB hcPow hBpow hBpow2 hFpow
  obtain ⟨hDr,hWr⟩ := hg z hz s hs
  obtain ⟨hVm,HD⟩ := H N hN0 a (show MidPhysicalScales a N from ⟨hr,hhp,hh1,hc,hcB,hν,hL,hL1⟩) hL' hBL hB2 hν1 s hs (ENNReal.ofReal D) (ENNReal.ofReal W) hDr hWr
  refine ⟨hVm,HD.trans ?_⟩
  exact hbudget

end RieszChaos.ProofsB
