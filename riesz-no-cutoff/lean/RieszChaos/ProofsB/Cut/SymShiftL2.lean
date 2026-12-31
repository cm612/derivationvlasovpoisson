module
public import RieszChaos.ProofsB.Cut.SymShiftFixed
public import RieszChaos.ProofsB.Mid.MidUniformE2N5
public import RieszChaos.ProofsB.Mid.MidUniformE2Mutual

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology Interval InnerProductSpace

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 760000 in
theorem cut_sym_part_l1_of_l2 (Lw : CutTrial) (ρ : ℕ → ℝ) (hsy : cut_sym_data Lw ρ)
    (hfix : cut_sym_fixed Lw ρ) {K : Set ℝ} {sc : ℝ → MidScales} (m : Fin 11)
    (hV : ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) Lw.T,
      let V := cut_sym_part Lw ρ (N:=N) (sc z) s m
      Measurable V ∧ Integrable (fun X=>V X^2) (productLaw Lw.g s N))
    (hL2 : UniformShellTimeStarBound K Lw.T (fun z N s=>midRawL2 Lw.g s (cut_sym_part Lw ρ (N:=N) (sc z) s m))
      (fun z N=>midRawResidualScale (sc z) N)) :
    ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) Lw.T,
      let V := cut_sym_part Lw ρ (N:=N) (sc z) s m
      Measurable V ∧
      (∫⁻ X,ENNReal.ofReal |V X| ∂(productLaw Lw.g s N)) ≤ ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) := by
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  have hα2 : (2:ℝ) ≤ 2 := le_rfl
  have hb := hsy.base
  have hframe := hsy.frame
  have hχ := Lw.hχ
  intro η hη
  obtain ⟨C,hC,HC⟩ := hL2 η hη
  refine ⟨C,hC,?_⟩
  filter_upwards [HC,hV] with N hc hv z hz s hs V
  haveI : IsProbabilityMeasure (productLaw Lw.g s N) := isProbabilityMeasure_productLaw
    (hb.isProbabilityMeasure_vlasovMeasure hframe ⟨hs.1,by linarith [hs.2]⟩)
  obtain ⟨hVm,hVI⟩ := hv z hz s hs
  obtain ⟨hI,hL1⟩ := mid_real_L1_le_L2 V hVm.aestronglyMeasurable hVI
  have hL2' : midRawL2 Lw.g s V ≤ C*(N:ℝ)^η*|midRawResidualScale (sc z) N| := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),midRawL2] using hc z hz s hs
  refine ⟨hVm,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hI.abs (ae_of_all _ fun _=>abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hL1.trans hL2')

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 760000 in
theorem cut_sym_E2_drift_fixed (Lw : CutTrial) (ρ : ℕ → ℝ) (hsy : cut_sym_data Lw ρ)
    (hfix : cut_sym_fixed Lw ρ) {N : ℕ}
    {sc : MidScales} (hsc : MidPhysicalScales sc N) {s : ℝ} (hs : s∈Icc (0:ℝ) Lw.T)
    (hpm : Measurable (Function.uncurry (micTriDrift Lw.T (sc.h N) (cut_sym_Q Lw ρ N (sc.r N)) Lw.flow.Φ s)))
    {P : ℝ} (hP : 0 ≤ P) (hp : ∀ i j,|micTriDrift Lw.T (sc.h N) (cut_sym_Q Lw ρ N (sc.r N)) Lw.flow.Φ s i j| ≤ P) :
    let V := cut_sym_part Lw ρ (N:=N) sc s 0
    Measurable V ∧ Integrable (fun X=>V X^2) (productLaw Lw.g s N) := by
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  have hα2 : (2:ℝ) ≤ 2 := le_rfl
  have hb := hsy.base
  have hframe := hsy.frame
  have hχ := Lw.hχ
  intro V
  obtain ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  haveI : IsProbabilityMeasure (productLaw Lw.g s N) := isProbabilityMeasure_productLaw
    (hb.isProbabilityMeasure_vlasovMeasure hframe ⟨hs.1,by linarith [hs.2]⟩)
  have hAm := mid_N2_A_measurable hframe hs hL.le hL1 hχ hc (hc.trans_le hcB) hν
  have he := funext (cut_sym_E2_drift_eval (N:=N) Lw ρ sc s)
  change Measurable (cut_sym_part Lw ρ (N:=N) sc s 0) ∧ Integrable (fun X=>cut_sym_part Lw ρ sc s 0 X^2) _
  rw [he]
  exact mid_shifted_scalar_difference_facts _ _ hpm hAm hP hp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 760000 in
theorem cut_sym_E2_spatial_fixed (Lw : CutTrial) (ρ : ℕ → ℝ) (hsy : cut_sym_data Lw ρ)
    (hfix : cut_sym_fixed Lw ρ) {N : ℕ}
    {sc : MidScales} (hsc : MidPhysicalScales sc N) {s : ℝ} (hs : s∈Icc (0:ℝ) Lw.T)
    (hgm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun x : Pos=>cut_sym_p Lw ρ N (sc.r N) (sc.h N) s (x,q.1.2) q.2) q.1.1))
    {G : ℝ} (hG : 0 ≤ G) (hg : ∀ i j : Phase,‖fderiv ℝ (fun x : Pos=>cut_sym_p Lw ρ N (sc.r N) (sc.h N) s (x,i.2) j) i.1‖ ≤ G) :
    let V := cut_sym_part Lw ρ (N:=N) sc s 1
    Measurable V ∧ Integrable (fun X=>V X^2) (productLaw Lw.g s N) := by
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  have hα2 : (2:ℝ) ≤ 2 := le_rfl
  have hb := hsy.base
  have hframe := hsy.frame
  have hχ := Lw.hχ
  intro V
  obtain ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  let μ := productLaw Lw.g s N
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_productLaw
    (hb.isProbabilityMeasure_vlasovMeasure hframe ⟨hs.1,by linarith [hs.2]⟩)
  let p := cut_sym_p Lw ρ N (sc.r N) (sc.h N) s
  let g (i j : Phase) := fderiv ℝ (fun x : Pos=>p (x,i.2) j) i.1
  let A := n2A 2 Lw.g Lw.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Lw.flow.Φ
  have hAm := mid_N2_A_measurable hframe hs hL.le hL1 hχ hc (hc.trans_le hcB) hν
  have hgm' : Measurable (Function.uncurry g) := hgm
  obtain ⟨C,hC,HC⟩ := mid_impulse_uniform hα.1 hb hframe hχ
  have htri (u : ℝ) (hu : u∈Icc 0 (sc.L N)) : |1-u/sc.L N| ≤ 1 := by
    rw [abs_le]; exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,by have := div_nonneg hu.1 hL.le; linarith⟩
  have hAb (i k : Phase) : ‖A i k‖ ≤ 2*(sc.L N)*(sc.c N)^(-(2:ℝ)) :=
    (HC s hs _ hL hL1 _ _ _ hc hcB hν (fun u=>1-u/sc.L N) (measurable_const.sub (measurable_id.div_const _)) htri i k).1
  let Y : Config N → ℝ := fun X=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>midShiftedEval N A g (fun i _ k=>A i k) false (X i) (X j) (X k))
  obtain ⟨hYm,_,hY2⟩ := mid_shifted_U_fixed (μ:=μ) g A A hgm' hAm hAm hG (by positivity) hg hAb
  have heV : V=fun X=>-Y X := by
    funext X
    exact (cut_sym_E2_spatial_eval Lw ρ sc s X).trans (by simp only [Y,midShiftedEval,Bool.false_eq_true,if_false,sub_zero]; rfl)
  rw [heV]
  exact ⟨hYm.neg,by simpa only [neg_pow_two] using hY2⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 760000 in
theorem cut_sym_E2_mutual_fixed (Lw : CutTrial) (ρ : ℕ → ℝ) (hsy : cut_sym_data Lw ρ)
    (hfix : cut_sym_fixed Lw ρ) {N : ℕ}
    {a : MidScales} (hsc : MidPhysicalScales a N) {s : ℝ} (hs : s∈Icc (0:ℝ) Lw.T) (hB1 : a.B N ≤ 1)
    (hgm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>cut_sym_p Lw ρ N (a.r N) (a.h N) s (q.1.1,v) q.2) q.1.2))
    {P : ℝ} (hP : 0 ≤ P) (hgb : ∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>cut_sym_p Lw ρ N (a.r N) (a.h N) s (i.1,v) j) i.2‖ ≤ P) :
    let V := cut_sym_part Lw ρ (N:=N) a s 8
    Measurable V ∧ Integrable (fun X=>V X^2) (productLaw Lw.g s N) := by
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  have hα2 : (2:ℝ) ≤ 2 := le_rfl
  have hb := hsy.base
  have hframe := hsy.frame
  have hχ := Lw.hχ
  intro V
  obtain ⟨hr,hhp,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  have hB : 0<a.B N := hc.trans_le hcB
  let μ := productLaw Lw.g s N
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_productLaw (hb.isProbabilityMeasure_vlasovMeasure hframe ⟨hs.1,by linarith [hs.2]⟩)
  let p := cut_sym_p Lw ρ N (a.r N) (a.h N) s
  let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
  let A := n2A 2 Lw.g Lw.χ (a.B N) (a.c N) (a.nu N) (a.L N) s Lw.flow.Φ
  let U (i k : Phase) := regularisedKernel 2 Lw.χ (a.B N) (position i-position k)
  have hAm := mid_N2_A_measurable hframe hs hL.le hL1 hχ hc hB hν
  obtain ⟨hUm,hUb,_,_,_⟩ := mid_mutual_soft_outer_facts (d:=0) hχ hα.1 hB hB1 (by linarith)
  have hVe : V=fun X=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>midShiftedEval N A g (fun i _ k=>U i k) true (X i) (X j) (X k)) := funext (cut_sym_E2_mutual_eval Lw ρ a s)
  rw [hVe]
  exact mid_shifted_diff_fixed (μ:=μ) g A U hgm hAm hUm hP (by positivity : 0 ≤ a.B N^(-2+(0:ℝ))) hgb hUb

end RieszChaos.ProofsB
