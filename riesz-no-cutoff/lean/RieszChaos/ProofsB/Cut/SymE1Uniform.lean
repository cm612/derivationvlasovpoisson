module
public import RieszChaos.ProofsB.Cut.SymE1Identity
public import RieszChaos.ProofsB.Cut.SymE1Force
public import RieszChaos.ProofsB.Cut.SymE1Hint
public import RieszChaos.ProofsB.Cut.SubMixtureE1Power
public import RieszChaos.ProofsB.Cut.SubMixtureE1Primitive
public import RieszChaos.ProofsB.Cut.SymRegSeparate
public import RieszChaos.ProofsB.Cut.SymMidMomentsRow
public import RieszChaos.ProofsB.Cut.SymMidJetsRows
public import RieszChaos.ProofsB.Cut.NineTrial
public import RieszChaos.ProofsB.N2.N2Scales
@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos RieszChaos.N2
open scoped ENNReal

def cut_sym_e1_rows (D : CutTrial) (R₀ : ℕ → ℝ) (J : Set ℝ) (sc : ℝ → MidScales) : Prop :=
  (∀ᶠ N : ℕ in atTop, ∀ z ∈ J, ∀ s ∈ Icc 0 D.T,
    Integrable (cut_sym_e1_raw D R₀ (sc z) (N := N) s) (productLaw D.g s N)) ∧
  UniformShellTimeStarBound J D.T
    (fun z N s => configL1Norm D.g s (cut_sym_e1_raw D R₀ (sc z) (N := N) s))
    (fun z N => midRawResidualScale (sc z) N)

set_option maxHeartbeats 770000 in
theorem cut_sym_e1_uniform (D : CutTrial) (R₀ : ℕ → ℝ) (H : cut_sym_data D R₀)
    {J : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData J sc)
    (hdEq : ∀ z ∈ J, (sc z).d = 0)
    (hpf : ∀ N : ℕ, ∀ {r l s : ℝ}, 0 < r → 0 < l → l ≤ 1 → s ∈ Icc 0 D.T →
      let μ := vlasovMeasure D.g s
      let p := cut_sym_p D R₀ N r l s
      (∃ B ≥ 0, cut_nine_primitive μ p B B) ∧ IsSeparatelyCentred μ p)
    (Hbase : cut_sym_M3_base_rows (K := J) sc D R₀)
    {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ z ∈ J, ∀ s ∈ Icc 0 D.T,
      Integrable (cut_sym_e1_raw D R₀ (sc z) (N := N) s) (productLaw D.g s N) ∧
      configL1Norm D.g s (cut_sym_e1_raw D R₀ (sc z) (N := N) s) ≤
        C*(N:ℝ)^η*midRawResidualScale (sc z) N := by
  let ε := η/6
  have hε : 0 < ε := by dsimp [ε]; positivity
  let d : ℝ := 0
  have hd : 0 ≤ d := le_rfl
  have hd' : d < 1/2 := by norm_num [d]
  have hda : d ≤ 2-D.α := by simp [d,H.alpha]
  have hds (z : ℝ) (hz : z ∈ J) : (sc z).d ≤ 2-(2:ℝ) := by rw [hdEq z hz]; norm_num
  obtain ⟨H₁,hH₁,hH₁',CV,hCV,HV⟩ := cut_sym_hint_actual D R₀ H (fun N {_ _} hr ht => cut_sym_Q_center D R₀ H N hr ht) hε
  obtain ⟨CP,hCP,HP⟩ := cut_sym_primitive_row D R₀ H hsc hds hε
  obtain ⟨CG,hCG,HG⟩ := Hbase ε hε
  obtain ⟨CK,hCK,HK⟩ := cut_nine_trial D hε
  obtain ⟨CJ,hCJ,HJ⟩ := shellMidScaleData_eventually_shellJ_le hsc hε
  obtain ⟨F,hF,HF⟩ := cut_sym_e1_force D R₀ H hd hd' hda
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  have hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh hH₁
  let E := 1+CV+CP+CG+CK+CJ
  have hE : 1 ≤ E := by dsimp [E]; linarith
  let C := 2*(F+1)*E^5
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [HG,HP,HV,HK,HJ,Hh,hsmall,hsc.positive_lengths,hsc.r_le_h,shellMidScaleData_eventually_basic hsc,
    eventually_ge_atTop (2:ℕ)] with N hg hpq hvq hk hj hh hsmall hp hRh hbsc hN
  intro z hz s hs
  let a := sc z
  have hde : a.d = d := hdEq z hz
  obtain ⟨hr,hhpos,_,_,_,he,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,_,_,_,hB₂⟩ := hbsc z hz
  have hB₁ : a.B N ≤ 1 := by change (sc z).B N ≤ 1; linarith
  have hrh : a.r N ≤ a.h N := hRh z hz
  have hhH : a.h N ≤ H₁ :=
    (by simpa only [mul_one] using hh z hz : a.h N ≤ Ch*(N:ℝ)^(-hsc.delta)).trans hsmall
  have hh₁ : a.h N ≤ 1 := hhH.trans hH₁'
  have hN' : 1 ≤ N := by omega
  have hN₀ : 0 < N := by omega
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN'
  have hNp : (0:ℝ) < N := zero_lt_one.trans_le hNr
  let n := (N:ℝ)^ε
  have hn : 1 ≤ n := Real.one_le_rpow hNr hε.le
  let Q := E*n
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hE hn
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  let A := CG*n*midD a N
  let G := CG*n*midG a N
  let W := CG*n*(a.r N)^a.d
  let P := CP*n*(Real.sqrt (a.h N)*(a.r N)^d)
  let K := CK*n
  have hA : 0 ≤ A := by dsimp [A,midD,n]; positivity
  have hG : 0 ≤ G := by dsimp [G,midG,n]; positivity
  have hW : 0 ≤ W := by dsimp [W,n]; positivity
  have hP : 0 ≤ P := by dsimp [P,n]; positivity
  have hGQ : CG*n ≤ Q := mul_le_mul_of_nonneg_right (by dsimp [E]; linarith) (by linarith)
  have hPQ : CP*n ≤ Q := mul_le_mul_of_nonneg_right (by dsimp [E]; linarith) (by linarith)
  have hVQ : CV*n ≤ Q := mul_le_mul_of_nonneg_right (by dsimp [E]; linarith) (by linarith)
  have hKQ : K+1 ≤ Q := by
    dsimp [K,Q,E]
    nlinarith only [hn,mul_nonneg hCV (by linarith : 0 ≤ n),
      mul_nonneg hCP (by linarith : 0 ≤ n),mul_nonneg hCG (by linarith : 0 ≤ n),
      mul_nonneg hCJ (by linarith : 0 ≤ n)]
  have hJQ : (shellJ (a.B N) (a.c N/2):ℝ) ≤ Q := by
    have Hj : (shellJ (a.B N) (a.c N/2):ℝ) ≤ (shellJ (a.B N) (a.c N):ℝ)+1 := by
      exact_mod_cast mid_shell_count_half hB hc
    refine Hj.trans ?_
    have hj' := hj z hz
    change (shellJ (a.B N) (a.c N):ℝ) ≤ CJ*n at hj'
    dsimp [Q,E]
    nlinarith only [hj',hn,mul_nonneg hCV (by linarith : 0 ≤ n),mul_nonneg hCP (by linarith : 0 ≤ n),
      mul_nonneg hCG (by linarith : 0 ≤ n),mul_nonneg hCK (by linarith : 0 ≤ n)]
  let p := cut_sym_p D R₀ N (a.r N) (a.h N) s
  let g := midPrimitiveG p
  let μ := vlasovMeasure D.g s
  let R := centredKernel 2 D.g D.χ (a.B N) (a.c N) (a.nu N) D.flow.Φ s s
  let V := pairKernelAverage (N := N) (fun i j => (a.h N)⁻¹ *
    cut_sym_hint D R₀ N (a.r N) (a.h N) s i j)
  have hrows := hg z hz s hs
  have hGr : ∀ i, ∫ j,‖g i j‖^2 ∂μ ≤ G^2 := hrows.2.2.2.1
  have hAr : ∀ i, ∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂μ ≤ ENNReal.ofReal A := hrows.2.2.2.2.2.2.1
  have hWr : ∀ i x, ∫⁻ j,ENNReal.ofReal (‖g i j‖*‖rieszKernel 2 (position j-x)‖) ∂μ ≤
      ENNReal.ofReal W := hrows.2.2.2.2.2.2.2
  have hpRow := hpq z hz s hs
  rw [hde] at hpRow
  let _ : IsProbabilityMeasure μ := H.base.isProbabilityMeasure_vlasovMeasure H.frame
    (profileTimeInterval_subset hs)
  obtain ⟨⟨P₀,hP₀,hfixed⟩,_⟩ := hpf N hr hhpos hh₁ hs
  obtain ⟨B₀,hB₀,hpb,hgb⟩ := hfixed.bounded
  have hpN : cut_nine_primitive μ p P G :=
    { diff := hfixed.diff, meas := hfixed.meas, grad := hfixed.grad, bounded := ⟨B₀,hB₀,hpb,hgb⟩,
      center := hfixed.center, second := cut_sub_mix_pair_square_real μ p hfixed.meas hP hpb hpRow,
      gradSecond := hGr }
  have hSlice : cut_nine_slice D.g s K := by
    have hk' := hk s (profileTimeInterval_subset hs)
    rwa [H.law N] at hk'
  have HF' := HF (K:=K) N hN' s hs (a.c N) (a.B N) (a.nu N) hc hcB hB₁ hν
  generalize hΦ : D.flow.Φ = Φ at HF'
  rw [H.law N,H.alpha,← hΦ] at HF'
  have hforce := HF' hSlice p P G A W hP hG hA hW hpN hAr hWr
  have hV := hvq (a.r N) (a.h N) s hr hrh hhH hs
  let Y (X : Config N) : ℝ := cut_outer_force_sum 2 g (rieszField 2 D.g s) X - midForceTriple g R X
  have hEq : cut_sym_e1_raw D R₀ a (N := N) s =ᵐ[productLaw D.g s N] fun X => V X+Y X := by
    have H := cut_sym_e1_raw_ae D R₀ H a hs hr hhpos
    change (cut_sym_e1_raw D R₀ a (N := N) s) =ᵐ[productLaw D.g s N] (fun X => V X+Y X) at H
    exact H
  have hSum := cut_outer_add_bound (P := V) (Q := Y) hV hforce
  refine ⟨hSum.1.congr hEq.symm,?_⟩
  have heq : configL1Norm D.g s (cut_sym_e1_raw D R₀ a (N := N) s) =
      configL1Norm D.g s (fun X => V X+Y X) :=
    integral_congr_ae (hEq.mono fun X hX => congrArg abs hX)
  rw [heq]
  refine hSum.2.trans ?_
  have hP' : P ≤ Q*(Real.sqrt (a.h N)*(a.r N)^a.d) := by
    unfold P
    rw [hde]
    exact mul_le_mul_of_nonneg_right hPQ (by positivity)
  have hNorm := cut_sub_mix_e1_power a hN₀ hQ (by positivity) hJQ hA hW hP hG
    (mul_le_mul_of_nonneg_right hGQ (by unfold midD; positivity))
    (mul_le_mul_of_nonneg_right hGQ (by positivity)) hP'
    (mul_le_mul_of_nonneg_right hGQ (by unfold midG; positivity)) hKQ hr hhpos hh₁ hc hB hL he hν
  let T := W+A+(K+1)*P+G*(a.B N)^(-(1:ℝ)/2+a.d)/Real.sqrt (N:ℝ)+
    (N:ℝ)*A*((a.c N)^(1+a.d)+(shellJ (a.B N) (a.c N/2):ℝ)*(a.nu N)^3*(a.B N)^(1+a.d))
  let U := (a.h N)^(-(1:ℝ)/2)*(a.r N)^a.d
  have hT : 0 ≤ T := by have := hSlice.nonneg; dsimp [T]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  change CV*n*(a.h N)^(-(1/2:ℝ)) + F*
      (W+A+(K+1)*P+G*(a.B N)^(-(1:ℝ)/2+d)/Real.sqrt (N:ℝ)+
        (N:ℝ)*A*((a.c N)^(1+d)+(shellJ (a.B N) (a.c N/2):ℝ)*(a.nu N)^3*(a.B N)^(1+d))) ≤ _
  have hLoss : Q^5 ≤ E^5*(N:ℝ)^η := by
    dsimp [Q,n]
    rw [mul_pow,← Real.rpow_natCast ((N:ℝ)^ε) 5,← Real.rpow_mul hNp.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hNr (by dsimp [ε]; push_cast; linarith)) (by positivity)
  have hRaw : 0 ≤ midRawResidualScale a N := by
    simp only [midRawResidualScale,mid1First,mid1Second,mid2First,mid2Second,mid3,midU,midD,midG,midM1,midM2,midC1,midC2,midKappa,midX]
    positivity
  calc
    _ = (CV*n)*U+F*T := by
      dsimp [U,T]
      rw [hde,show -(1/2:ℝ) = -(1:ℝ)/2 by ring]
      simp only [d,Real.rpow_zero,mul_one]
    _ ≤ Q*U+F*T := add_le_add (mul_le_mul_of_nonneg_right hVQ hU) le_rfl
    _ ≤ (F+1)*(Q*U+T) := by nlinarith only [mul_nonneg hF (mul_nonneg hQ₀ hU),hT]
    _ ≤ (F+1)*(2*Q^5*midRawResidualScale a N) := mul_le_mul_of_nonneg_left hNorm (by positivity)
    _ ≤ (F+1)*(2*(E^5*(N:ℝ)^η)*midRawResidualScale a N) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLoss (by norm_num)) hRaw) (by positivity)
    _ = _ := by dsimp [C,a]; ring

theorem cut_sym_e1 (D : CutTrial) (R₀ : ℕ → ℝ) (H₀ : cut_sym_data D R₀)
    {J : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData J sc)
    (hdEq : ∀ z ∈ J, (sc z).d = 0)
    (hpf : ∀ N : ℕ, ∀ {r l s : ℝ}, 0 < r → 0 < l → l ≤ 1 → s ∈ Icc 0 D.T →
      let μ := vlasovMeasure D.g s
      let p := cut_sym_p D R₀ N r l s
      (∃ B ≥ 0, cut_nine_primitive μ p B B) ∧ IsSeparatelyCentred μ p)
    (Hbase : cut_sym_M3_base_rows (K := J) sc D R₀) : cut_sym_e1_rows D R₀ J sc := by
  have H (η : ℝ) (hη : 0 < η) := cut_sym_e1_uniform D R₀ H₀ hsc hdEq hpf Hbase hη
  obtain ⟨_,_,H₁⟩ := H 1 one_pos
  refine ⟨H₁.mono (fun N H z hz s hs => (H z hz s hs).1),?_⟩
  intro η hη
  obtain ⟨C,hC,HC⟩ := H η hη
  refine ⟨C,hC,HC.mono fun N H z hz s hs => ?_⟩
  have hL : 0 ≤ configL1Norm D.g s (cut_sym_e1_raw D R₀ (sc z) (N := N) s) :=
    integral_nonneg fun _ => abs_nonneg _
  change ‖configL1Norm D.g s (cut_sym_e1_raw D R₀ (sc z) (N := N) s)‖ ≤
    C*(N:ℝ)^η*‖midRawResidualScale (sc z) N‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hL]
  exact (H z hz s hs).2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

end RieszChaos.ProofsB
