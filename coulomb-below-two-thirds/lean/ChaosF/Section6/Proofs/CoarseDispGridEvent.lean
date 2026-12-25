module
public import ChaosF.Section6.Proofs.CoarseSignedTest
public import ChaosF.Section6.Proofs.CoarseDispSecond
public import ChaosF.Section6.Proofs.CoarseDispScales
public import ChaosF.Section6.Proofs.CoarseDispCentered
public import ChaosF.Section6.Proofs.CoarseTimeGrid

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

private theorem coarse_grid_prob (N : ℕ) (hN : 2≤N) (a : ℝ) (hp : 1 ≤ likelihoodScale N)
    (hLog : logScale N ≤ likelihoodScale N) :
    ((N:ℝ)^3+1)*(6*(N:ℝ)*Real.exp (-((a+10)*likelihoodScale N))) ≤ Real.exp (-a*likelihoodScale N) := by
  have hn : (2:ℝ)≤N := by exact_mod_cast hN
  have hn0 : 0 < (N:ℝ) := by linarith
  have hpoly : ((N:ℝ)^3+1)*(6*(N:ℝ)) ≤ (2*(N:ℝ))^6 := by
    have hN3 : 1 ≤ (N:ℝ)^3 := one_le_pow₀ (by linarith)
    have hN2 : 1 ≤ (N:ℝ)^2 := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hN3 (show 0≤6*(N:ℝ) by positivity),
      mul_le_mul_of_nonneg_right hN2 (show 0≤(N:ℝ)^4 by positivity)]
  have he : (2*(N:ℝ))^6 = Real.exp (6*logScale N) := by
    unfold logScale RepulsiveChaos.logScale
    rw [show (6:ℝ) = (6:ℕ) from rfl, Real.exp_natCast_mul,Real.exp_log (by positivity)]
  calc
    _ = (((N:ℝ)^3+1)*(6*(N:ℝ)))*Real.exp (-((a+10)*likelihoodScale N)) := by ring
    _ ≤ (2*(N:ℝ))^6*Real.exp (-((a+10)*likelihoodScale N)) := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = Real.exp (6*logScale N-((a+10)*likelihoodScale N)) := by rw [he,←Real.exp_add]; rfl
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

private theorem coarse_grid_threshold (b v p r a N : ℝ) (hb : 0≤b) (hv : 0≤v) (hp : 0<p) (hr : 0<r) (ha : 0<a) (hN : 0≤N)
    (hbnd : b*((a+10)*p) ≤ r/100) (hvnd : N*v*((a+10)*p) ≤ r^2/10000) :
    Real.sqrt 3 * (Real.sqrt (2*(N*v)*((a+10)*p)) + (2/3)*(2*(b+r/(100*((a+10)*p))))*((a+10)*p)) ≤ r/8 := by
  let t := (a+10)*p
  have ht : 0<t := by unfold t; positivity
  have hs : Real.sqrt (2*(N*v)*t) ≤ r/50 := by
    apply (Real.sqrt_le_iff.mpr ?_)
    refine ⟨by positivity,?_⟩
    nlinarith [sq_nonneg r]
  have hb' : 2/3*(2*(b+r/(100*t)))*t ≤ r/25 := by
    have he : 2/3*(2*(b+r/(100*t)))*t = (4/3)*(b*t+r/100) := by field_simp; ring
    rw [he]
    linarith
  have h3 : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  calc
    _ ≤ 2*(r/50+r/25) := mul_le_mul h3 (add_le_add hs hb') (by positivity) (by norm_num)
    _ ≤ _ := by linarith

set_option maxHeartbeats 750000 in
theorem coarse_centered_event {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf D a : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : P.Ok) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8) (hD : 0 ≤ D) (ha : 0 < a)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (hμ : μ ≤ ENNReal.ofReal (1+D) • RepulsiveChaos.markLaw F.E.f s)
    (hbnd : coarseDispB Bs N * ((a+10)*likelihoodScale N) ≤ coarseDispTarget N/100)
    (hvnd : ((N:ℝ)*coarseDispV Bs (1+D) Cf cf N)*((a+10)*likelihoodScale N) ≤ coarseDispTarget N^2/10000)
    (hgrid : 2*max 0 (Bs 0)*scTau N^2/(scRf N^2*(N:ℝ)^3) ≤ coarseDispTarget N/100)
    (hp : 1 ≤ likelihoodScale N) (hlog : logScale N ≤ likelihoodScale N) :
    ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
      ∀ Z ∈ G, ∀ i : Fin N, ∀ t ∈ Icc F.α F.θ, ‖coarseCenteredRow F N s t μ Z i‖ ≤ coarseDispTarget N/6 := by
  let n := N^3
  let conf := (a+10)*likelihoodScale N
  let r := coarseDispTarget N
  let b := coarseDispB Bs N
  let b' := b+r/(100*conf)
  let v := coarseDispV Bs (1+D) Cf cf N
  have hconf : 0 < conf := by unfold conf; positivity
  have hr : 0 < r := by
    unfold r coarseDispTarget scRf gz powScale
    have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)
    positivity
  have ⟨hR,_,hτ,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N h.two
  have hCf := h.env.data.C_pos.le
  have hmass := coarseMassK_nonneg Cf cf hCf
  have hb : 0 ≤ b := by unfold b coarseDispB charge scTau scYv scYf scUv powScale; positivity
  have hb' : 0 < b' := by unfold b'; positivity
  have hv : 0 ≤ v := by
    have hl : 0 ≤ logScale N := by linarith
    unfold v coarseDispV charge scTau powScale
    positivity
  have hn : 0<n := by unfold n; have := h.two; positivity
  let grid := coarseGrid F.α F.θ n
  have hgm (k : Fin (n+1)) : grid k ∈ Icc F.α F.θ := coarseGrid_mem F.α F.θ h.ok.order n hn k
  have hgh (k : Fin (n+1)) : grid k ∈ F.hor N := ⟨(hgm k).1,by linarith [h.ok.length,(hgm k).2]⟩
  have htest (k : Fin (n+1)) : ∃ G : Set (Config N), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (6*(N:ℝ)*Real.exp (-conf)) ∧
      ∀ Z ∈ G, ∀ i : Fin N, ‖coarseCenteredRow F N s (grid k) μ Z i‖ ≤ r/8 := by
    let Y := coarseDispPrimitive F N s (grid k)
    have hm := coarseDispPrimitive_meas s (grid k) P Bs T pad Cf cf h hP hpad (hgh k)
    have hcap (z z' : Phase) : ‖Y z z'‖ ≤ b' := (coarseDisp_cap s (grid k) P Bs T pad Cf cf h hP hpad hsmall (hgh k) z z').trans (le_add_of_nonneg_right (by positivity))
    have hvar (z : Phase) : ∫ y, ‖Y z y‖^2 ∂μ ≤ v := by
      have hm' := coarseDispPrimitive_meas s (grid k) P Bs T pad Cf cf h hP hpad (hgh k)
      have hmap : Measurable (fun y : Phase => (z,y)) := measurable_const.prodMk measurable_id
      have hf := hm'.comp hmap
      change Measurable (Y z) at hf
      have hi : Integrable (fun y => ‖Y z y‖^2) μ := Integrable.of_bound (hf.norm.pow_const 2).aestronglyMeasurable (b'^2)
        (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hcap z y) 2)
      have hh := coarseDisp_second s (grid k) P Bs T pad Cf cf h hP hpad hsmall (hgh k) μ (1+D) (by positivity) hμ z
      change ∫⁻ y, ENNReal.ofReal (‖Y z y‖^2) ∂μ ≤ ENNReal.ofReal v at hh
      rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => sq_nonneg _)] at hh
      exact (ENNReal.ofReal_le_ofReal_iff hv).mp hh
    obtain ⟨G,hG,hP',hG'⟩ := coarse_signed_rows μ Y hm b' v conf hb' hv hconf.le hcap hvar
    refine ⟨G,hG,hP',?_⟩
    intro Z hZ i
    refine (hG' Z hZ i).trans ?_
    exact coarse_grid_threshold b v (likelihoodScale N) r a N hb hv (by linarith) hr ha (by positivity) hbnd hvnd
  choose G hG hP' hG' using htest
  refine ⟨⋂ k,G k,⟨MeasurableSet.iInter hG,?_⟩,?_⟩
  · rw [compl_iInter,one_mul]
    refine (measure_iUnion_fintype_le _ _).trans ((sum_le_sum fun i _ => hP' i).trans ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    simpa only [n,conf,Nat.cast_pow] using coarse_grid_prob N h.two a hp hlog
  · intro Z hZ i t ht
    obtain ⟨k,hk⟩ := coarseGrid_cover F.α F.θ h.ok.order n hn t ht
    have hg := hG' k Z (mem_iInter.mp hZ k) i
    have ht' : t ∈ F.hor N := ⟨ht.1,by linarith [ht.2,h.ok.length]⟩
    have hlip := coarseCentered_lip s t (grid k) P Bs T pad Cf cf h hP hpad hsmall ht' (hgh k) μ Z i
    have hkn : |t-grid k| ≤ scTau N/(N:ℝ)^3 := by
      refine hk.trans ?_
      unfold n
      push_cast
      exact div_le_div_of_nonneg_right h.ok.length (by positivity)
    have hh := (hlip.trans (mul_le_mul_of_nonneg_left hkn (by positivity))).trans_eq (by ring :
      2*scTau N*(max 0 (Bs 0)/scRf N^2)*(scTau N/(N:ℝ)^3) =
      2*max 0 (Bs 0)*scTau N^2/(scRf N^2*(N:ℝ)^3))
    have hdiff := hh.trans hgrid
    have htbound : ‖coarseCenteredRow F N s t μ Z i‖ ≤ ‖coarseCenteredRow F N s t μ Z i-coarseCenteredRow F N s (grid k) μ Z i‖+‖coarseCenteredRow F N s (grid k) μ Z i‖ := by
      calc
        _ = ‖(coarseCenteredRow F N s t μ Z i-coarseCenteredRow F N s (grid k) μ Z i)+coarseCenteredRow F N s (grid k) μ Z i‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    exact htbound.trans (by linarith [hg,hdiff])
end ChaosF.Proofs
