module

public import RieszChaos.ProofsB.Cut.AsmRefRemainder
public import RieszChaos.ProofsB.Cut.PathTrial
public import RieszChaos.ProofsB.Cut.SwcMixSoft

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped BigOperators

theorem cut_asm_ref_eta_smooth (D : CutTrial) (N : ℕ) :
    ContDiff ℝ 1 (cut_asm_eta_smooth D N) :=
  contDiff_const.sub (((contDiff_smoothExtend D.hχ).of_le (by simp)).comp
    (contDiff_id.div_const _))

theorem cut_asm_ref_eta_eq (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : 0 ≤ u) :
    cut_asm_eta_smooth D N u = cutEta D.χ D.row N u := by
  unfold cut_asm_eta_smooth cutEta
  rw [smoothExtend_eq_chi_of_nonneg D.hχ
    (div_nonneg hu (mul_nonneg (by norm_num) (signm_pos D.row hN).le))]

theorem cut_asm_ref_raw_cont (D : CutTrial) (hf : cut_flow_smooth D) (n : ℕ) {N : ℕ}
    (hN : 1 ≤ N) (ha : cut_moving_symbol D N) (s : ℝ) (i j : Fin N) :
    Continuous (Function.uncurry (cut_raw D n N s i j)) := by
  have hc := (cut_moving_raw_regular D hf n hN ha i j).cont.comp
    ((continuous_const.add continuous_fst).prodMk (continuous_const.prodMk continuous_snd) :
      Continuous (fun p : ℝ × Config N => (s+p.1,(s,p.2))))
  exact hc.congr (fun p => cut_moving_raw_eq D n N i j s p.1 p.2)

noncomputable def cut_asm_ref_beta (D : CutTrial) (N : ℕ) (u : ℝ) :=
  (1-u/signH D.row N)*cut_asm_eta_smooth D N u

theorem cut_asm_ref_beta_cont (D : CutTrial) (N : ℕ) : Continuous (cut_asm_ref_beta D N) :=
  (continuous_const.sub (continuous_id.div_const _)).mul (cut_asm_ref_eta_smooth D N).continuous

theorem cut_asm_ref_beta_zero_cont (D : CutTrial) (N : ℕ) :
    Continuous (cut_asm_ref_coefficient₀ D N) :=
  (continuous_const.sub (continuous_id.div_const _)).mul
    (continuous_const.mul (cut_asm_ref_eta_smooth D N).continuous_deriv_one)

private theorem cut_asm_ref_edge_sum_meas {N : ℕ} (i j : Fin N)
    (B : Phase × Phase → ℝ) (hB : Measurable B) :
    Measurable (fun Z : Config N => ∑ e ∈ cut_twoVisitFactors i j,
      B (Z (cut_twoVisitMark i j e.2),Z e.1)) := by
  exact Finset.measurable_fun_sum _ fun e _ =>
    hB.comp ((measurable_pi_apply (cut_twoVisitMark i j e.2)).prodMk (measurable_pi_apply e.1))

private theorem cut_asm_ref_combine_meas {X : Type*} [MeasurableSpace X]
    (m : ℝ) (W d η : ℝ → ℝ) (C V U B : X → ℝ) (L : ℝ × X → ℝ)
    (hW : Measurable W) (hd : Measurable d) (hη : Measurable η)
    (hC : Measurable C) (hV : Measurable V) (hU : Measurable U) (hB : Measurable B)
    (hL : Measurable L) :
    Measurable (fun p : ℝ × X => W p.1 *
      (m*((d p.1*C p.2-η p.1*V p.2)*L p)-((m*d p.1*U p.2-η p.1*B p.2)*L p))) := by
  have h₀ : Measurable (fun p : ℝ × X => d p.1*C p.2) :=
    (hd.comp measurable_fst).mul (hC.comp measurable_snd)
  have h₁ : Measurable (fun p : ℝ × X => η p.1*V p.2) :=
    (hη.comp measurable_fst).mul (hV.comp measurable_snd)
  have h₂ : Measurable (fun p : ℝ × X => m*d p.1*U p.2) :=
    (measurable_const.mul (hd.comp measurable_fst)).mul (hU.comp measurable_snd)
  have h₃ : Measurable (fun p : ℝ × X => η p.1*B p.2) :=
    (hη.comp measurable_fst).mul (hB.comp measurable_snd)
  have hV' : Measurable (fun p : ℝ × X => m*((d p.1*C p.2-η p.1*V p.2)*L p)) :=
    measurable_const.mul ((h₀.sub h₁).mul hL)
  have hU' : Measurable (fun p : ℝ × X => (m*d p.1*U p.2-η p.1*B p.2)*L p) :=
    (h₂.sub h₃).mul hL
  exact (hW.comp measurable_fst).mul (hV'.sub hU')

set_option maxHeartbeats 700000 in
/-- The smooth offset gate gives a measurable representative of the
exact late remainder. -/
theorem cut_asm_ref_remainder_meas (D : CutTrial) (hf : cut_flow_smooth D)
    (ha : ∀ N, 1 ≤ N → cut_moving_symbol D N) : cut_asm_ref_remainder_meas_at D := by
  intro n N s R hN hs i j
  let W (u : ℝ) := 1-u/signH D.row N
  let m := signm D.row N
  let L (p : ℝ × Config N) := cut_raw D n N s i j p.1 p.2
  let C := cutSwitch D.χ D.row i j
  let V (Z : Config N) := fderiv ℝ C Z (cut_asm_reference D s Z)
  let E := cut_twoVisitFactors i j
  let U (Z : Config N) := ∑ e ∈ E, cut_twoVisitC D.χ D.row i j Z e
  let X (Z : Config N) := ∑ e ∈ E,
    cut_asm_visit_clip D N s R (Z (cut_twoVisitMark i j e.2)) (Z e.1)
  let d := deriv (cut_asm_eta_smooth D N)
  let η := cut_asm_eta_smooth D N
  let J (p : ℝ × Config N) := W p.1 *
    (m*((d p.1*C p.2-η p.1*V p.2)*L p)-
      ((m*d p.1*U p.2-η p.1*X p.2)*L p))
  refine ⟨J,?_,?_⟩
  · have hW : Measurable W := measurable_const.sub (measurable_id.div_const _)
    have hL : Measurable L := (cut_asm_ref_raw_cont D hf n hN (ha N hN) s i j).measurable
    have hC : Measurable C := (cut_moving_switch D hN i j).continuous.measurable
    have hR : Measurable (cut_asm_reference D (N := N) s) := by
      apply measurable_pi_iff.mpr
      intro k
      exact (measurable_snd.comp (measurable_pi_apply k)).prodMk
        ((cut_swc_mix_field_meas D hs).comp (measurable_fst.comp (measurable_pi_apply k)))
    have hdC : Continuous (fderiv ℝ C) :=
      (cut_moving_switch D hN i j).continuous_fderiv (by norm_num)
    have happly : Continuous (fun p : (Config N →L[ℝ] ℝ) × Config N => p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    have hV : Measurable V := happly.measurable.comp (hdC.measurable.prodMk hR)
    have hCedge : Measurable (fun p : Phase × Phase => switchC D.χ D.row N p.1 p.2) :=
      (swi_C_contDiff D.hχ D.row hN).continuous.measurable
    have hClip : Measurable (fun p : Phase × Phase => cut_asm_visit_clip D N s R p.1 p.2) :=
      cut_asm_visit_clip_meas D (cut_path_trial D) hN s hs R
    have hU' := cut_asm_ref_edge_sum_meas i j _ hCedge
    have hX' := cut_asm_ref_edge_sum_meas i j _ hClip
    have hU : Measurable U := hU'
    have hX : Measurable X := hX'
    have hd : Measurable d := (cut_asm_ref_eta_smooth D N).continuous_deriv_one.measurable
    have hη : Measurable η := (cut_asm_ref_eta_smooth D N).continuous.measurable
    exact cut_asm_ref_combine_meas m W d η C V U X L hW hd hη hC hV hU hX hL
  · intro u hu Z
    have hu₀ : 0 ≤ u := (mul_nonneg (by norm_num : (0:ℝ) ≤ 20) (signm_pos D.row hN).le).trans hu.1.le
    simp only [J,W,m,L,C,V,U,X,E,d,η,cut_asm_ref_eta_eq D hN hu₀,cut_asm_reference_remainder,
      cut_asm_visit_jet,cut_asm_normalized_visit_clip]

end RieszChaos.ProofsB
