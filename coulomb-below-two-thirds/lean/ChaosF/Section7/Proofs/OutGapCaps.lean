module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.CappedKernelRows
public import ChaosF.Section4.Proofs.InlA
public import ChaosF.Section7.OuterDefs

/-! Capped kernel rows at the outer gap radius. -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Finset Classical
open S7
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false

noncomputable def out_gap_capped {N : ℕ} (I : Step N) (E : Env) (back : Bool) (ρ : ℝ) (z z' : Phase) : ℝ :=
  min 1 (I.Bker E back ρ z z')

set_option maxHeartbeats 700000 in
theorem out_gap_cap_mean {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2 ≤ N)
    (hh : 0 < I.h) (ρ : ℝ) (hd : 0 < ρ) (hdN : (N : ℝ)^(-1 : ℝ) ≤ ρ) (hρ : ρ ≤ 1)
    (back : Bool) (z : Phase) :
    let μ := RepulsiveChaos.markLaw E.f (I.from' back)
    (Measurable (fun z' => out_gap_capped I E back ρ z z')) ∧
    (∀ z', 0 ≤ out_gap_capped I E back ρ z z' ∧ out_gap_capped I E back ρ z z' ≤ 1) ∧
    ∫⁻ z', ENNReal.ofReal (out_gap_capped I E back ρ z z') ∂μ ≤ ENNReal.ofReal ((256*coarseMassK Cf cf+8)*logScale N*charge N) := by
  let μ := RepulsiveChaos.markLaw E.f (I.from' back)
  let J := Icc I.a I.b
  let ν := (volume : Measure ℝ).restrict J
  haveI : IsFiniteMeasure ν := ⟨by unfold ν J; rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hs := miss_padded hE ht (miss_from_mem ht back)
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData (I.from' back) hs).1
  let k := fun t : ℝ => max I.a (min t I.b)
  have hkm (t : ℝ) : k t∈J := ⟨le_max_left _ _,max_le ht.order (min_le_right _ _)⟩
  have hkc : Continuous k := continuous_const.max (continuous_id.min continuous_const)
  have hke (t : ℝ) (ht₁ : t∈J) : k t=t := by simp [k,min_eq_left ht₁.2,max_eq_right ht₁.1]
  have hF : Continuous (fun p : Phase × ℝ => I.path E back (k p.2) p.1) := by
    apply continuousOn_univ.mp
    exact hE.flow.joint_continuous.comp
      (((hkc.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst)).continuousOn)
      (fun p _ => ⟨miss_padded hE ht (hkm p.2),hs,mem_univ p.1⟩)
  let r := fun p : Phase × ℝ => ‖(I.path E back (k p.2) z).1-(I.path E back (k p.2) p.1).1‖
  have hr : Continuous r := ((hF.comp (continuous_const.prodMk continuous_snd)).fst.sub hF.fst).norm
  let g := fun p : Phase × ℝ => ((max ρ (r p))^3)⁻¹
  let g' := fun p : Phase × ℝ => ((ρ+r p)^3)⁻¹
  have hg : Measurable g := by unfold g; fun_prop
  have hg' : Measurable g' := by unfold g'; fun_prop
  have hg0 (p : Phase × ℝ) : 0 ≤ g p := by unfold g; positivity
  have hgB (p : Phase × ℝ) : g p ≤ (ρ^3)⁻¹ := by unfold g; apply inv_anti₀ (by positivity); gcongr; exact le_max_left _ _
  have hgg (p : Phase × ℝ) : g p ≤ 8*g' p := by
    unfold g g'
    have hm : ρ+r p ≤ 2*max ρ (r p) := by linarith [le_max_left ρ (r p),le_max_right ρ (r p)]
    have hpos : 0 < max ρ (r p) := hd.trans_le (le_max_left _ _)
    have hp : 0 < ρ+r p := add_pos_of_pos_of_nonneg hd (norm_nonneg _)
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hp 3)).2
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ (pow_pos hpos 3)).2
    have h := pow_le_pow_left₀ hp.le hm 3
    nlinarith
  let B := 8*(8*coarseMassK Cf cf*(Real.logb 2 (1/ρ)+2)+1)
  have hB : ∀ᵐ v ∂ν, ∫⁻ z', ENNReal.ofReal (g (z',v)) ∂μ ≤ ENNReal.ofReal B := by
    filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Icc)] with v hv
    let d := fun z' : Phase => ‖(I.path E back v z).1-(I.path E back v z').1‖
    have hc := coarse_reference_transport hE.data hE.flow hs (miss_padded hE ht hv)
    have hdm : Measurable d := (measurable_const.sub hc.1.measurable.fst).norm
    have hbb := coarse_static_cube μ d hdm (fun _ => norm_nonneg _) ρ (coarseMassK Cf cf) hd hρ
      (coarseMassK_nonneg Cf cf hE.data.C_pos.le)
      (fun R hR _ => by
        have hm := coarse_one_mass hE.data hE.flow hs (miss_padded hE ht hv) μ 1 one_pos.le (by simp [μ])
          (I.path E back v z).1 R (hd.trans_le hR)
        simpa only [one_mul,d,Step.path] using hm)
    have he (z' : Phase) : g' (z',v)=((ρ+d z')^3)⁻¹ := by simp [g',r,d,hke v hv]
    calc
      _ ≤ ∫⁻ z', ENNReal.ofReal (8*g' (z',v)) ∂μ := lintegral_mono fun z' => ENNReal.ofReal_le_ofReal (hgg (z',v))
      _ = ENNReal.ofReal 8 * ∫⁻ z', ENNReal.ofReal (((ρ+d z')^3)⁻¹) ∂μ := by
        simp_rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),he]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by unfold B; rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8)]; gcongr
  have hv := coarse_row_tonelli μ ν g hg hg0 _ hgB _ hB
  let Q := charge N/I.h
  have hQ : 0 ≤ Q := by unfold Q charge; positivity
  have hB_eq (z' : Phase) : I.Bker E back ρ z z'=Q*∫ v,g (z',v) ∂ν := by
    unfold Step.Bker Q ν J
    rw [intervalIntegral.integral_of_le ht.order,←integral_Icc_eq_integral_Ioc]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    simp only [g,r,hke v hv]
  have hBm : Measurable (fun z' => I.Bker E back ρ z z') := by
    simp_rw [hB_eq]
    exact measurable_const.mul (hg.stronglyMeasurable.integral_prod_right'.measurable)
  have hB0 (z' : Phase) : 0 ≤ I.Bker E back ρ z z' := by
    rw [hB_eq]
    exact mul_nonneg hQ (integral_nonneg fun v => hg0 (z',v))
  refine ⟨measurable_const.min hBm,fun z' => ⟨le_min zero_le_one (hB0 z'),min_le_left _ _⟩,?_⟩
  have hL : 1 ≤ logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN; exact hL
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : Real.logb 2 (1/ρ) ≤ 2*logScale N := by
    have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
      linarith
    have hdiv : 1/ρ ≤ (N:ℝ) := by
      rw [Real.rpow_neg_one] at hdN
      exact (div_le_iff₀ hd).mpr (by have h := mul_le_mul_of_nonneg_right hdN hn.le; rw [inv_mul_cancel₀ hn.ne'] at h; linarith)
    unfold Real.logb
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    have h1 := Real.log_le_log (by positivity : 0 < 1/ρ) hdiv
    have h2 : Real.log (N:ℝ) ≤ logScale N := by
      unfold logScale RepulsiveChaos.logScale
      exact Real.log_le_log hn (by linarith)
    nlinarith
  have hC := coarseMassK_nonneg Cf cf hE.data.C_pos.le
  have hBsmall : B ≤ (256*coarseMassK Cf cf+8)*logScale N := by unfold B; nlinarith [mul_le_mul_of_nonneg_left hlog hC,mul_le_mul_of_nonneg_left hL hC]
  have hν : ν univ≤ENNReal.ofReal I.h := by unfold ν J; rw [Measure.restrict_apply_univ,Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal ht.length
  have hlog0 : 0≤Real.logb 2 (1/ρ) := Real.logb_nonneg (by norm_num) ((le_div_iff₀ hd).mpr (by simpa using hρ))
  have hB0' : 0≤B := by unfold B; positivity
  calc
    _ ≤ ∫⁻ z', ENNReal.ofReal (I.Bker E back ρ z z') ∂μ := lintegral_mono fun z' => ENNReal.ofReal_le_ofReal (min_le_right _ _)
    _ = ENNReal.ofReal Q * ∫⁻ z', ENNReal.ofReal (∫ v,g (z',v) ∂ν) ∂μ := by
      simp_rw [hB_eq,ENNReal.ofReal_mul hQ]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal Q*(ENNReal.ofReal B*ν univ) := by gcongr
    _ ≤ ENNReal.ofReal Q*(ENNReal.ofReal B*ENNReal.ofReal I.h) := by gcongr
    _ = ENNReal.ofReal (B*charge N) := by rw [←ENNReal.ofReal_mul hB0',←ENNReal.ofReal_mul hQ]; congr 1; unfold Q; field_simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hBsmall (by unfold charge; positivity))

/-- Reference paths from neighbouring grid marks differ by at most d, hence
the capped true row is dominated by eight times the corresponding grid row. -/
theorem out_gap_cap_grid {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N) (hh : 0 < I.h) (ρ : ℝ) (hd : 0 < ρ) (hdN : (N : ℝ)^(-1 : ℝ) ≤ ρ)
    (hsmall : (1+Cf)*I.h≤1/2) (back : Bool) (z : Phase) (hz : ‖z‖≤(N:ℝ)^3) :
    ∃ g∈tubeGrid N, ∀ z' : Phase, out_gap_capped I E back ρ z z' ≤
      8*out_gap_capped I E back ρ (tubeIntercept N g,tubeVelocity N g) z' := by
  classical
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hz1 := (norm_fst_le z).trans hz
  have hz2 := (norm_snd_le z).trans hz
  obtain ⟨i,hi,hi'⟩ := tube_round_vec N hN z.1 (hz1.trans (by nlinarith [show 0≤(N:ℝ)^3 by positivity]))
  obtain ⟨j,hj,hj'⟩ := tube_round_vec N hN z.2 (hz2.trans (by nlinarith [show 0≤(N:ℝ)^3 by positivity]))
  let g : TubeIndex := ((i,j),0)
  have hg : g∈tubeGrid N := by unfold g tubeGrid; exact mem_product.mpr ⟨mem_product.mpr ⟨hi,hj⟩,Finset.mem_Icc.mpr (by constructor <;> omega)⟩
  let w : Phase := (tubeIntercept N g,tubeVelocity N g)
  have hw : ‖z-w‖≤tubeMesh N := by rw [Prod.norm_def]; exact max_le hi' hj'
  have hmesh := (tube_mesh_bounds N hN ρ ρ hdN le_rfl).1
  have hδ : 2*tubeMesh N≤ρ := by linarith [tube_mesh_pos N hN]
  have hdist (v : ℝ) (hv : v∈Set.Icc I.a I.b) : ‖(I.path E back v z).1-(I.path E back v w).1‖≤ρ :=
    ((norm_fst_le (I.path E back v z-I.path E back v w)).trans
      ((capped_reference_lip I E hE ht hsmall back z w v hv).trans (mul_le_mul_of_nonneg_left hw (by norm_num)))).trans hδ
  refine ⟨g,hg,?_⟩
  intro z'
  have hpoint (v : ℝ) (hv : v∈Set.Icc I.a I.b) :
      (max ρ ‖(I.path E back v z).1-(I.path E back v z').1‖^3)⁻¹ ≤
      8*(max ρ ‖(I.path E back v w).1-(I.path E back v z').1‖^3)⁻¹ := by
    let A := max ρ ‖(I.path E back v z).1-(I.path E back v z').1‖
    let B := max ρ ‖(I.path E back v w).1-(I.path E back v z').1‖
    have hA : 0<A := hd.trans_le (le_max_left _ _)
    have hB : 0<B := hd.trans_le (le_max_left _ _)
    have htri := norm_sub_le ((I.path E back v w).1-(I.path E back v z).1) ((I.path E back v z').1-(I.path E back v z).1)
    have he : (I.path E back v w).1-(I.path E back v z).1-((I.path E back v z').1-(I.path E back v z).1) =
        (I.path E back v w).1-(I.path E back v z').1 := by abel
    rw [he,norm_sub_rev (I.path E back v w).1 (I.path E back v z).1,norm_sub_rev (I.path E back v z').1 (I.path E back v z).1] at htri
    have hBA : B≤2*A := by
      unfold B
      apply max_le
      · linarith [le_max_left ρ ‖(I.path E back v z).1-(I.path E back v z').1‖]
      · have h1 := hdist v hv
        have h2 : ‖(I.path E back v z).1-(I.path E back v z').1‖≤A := le_max_right _ _
        have h3 : ρ≤A := le_max_left _ _
        linarith
    change (A^3)⁻¹≤8*(B^3)⁻¹
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hB 3)).2
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ (pow_pos hA 3)).2
    have h := pow_le_pow_left₀ hB.le hBA 3
    nlinarith
  let F := fun zz : Phase => fun v => (max ρ ‖(I.path E back v zz).1-(I.path E back v z').1‖^3)⁻¹
  have hF (zz : Phase) : ContinuousOn (F zz) (Set.Icc I.a I.b) :=
    ((continuousOn_const.sup' ((ratio_path_cont I E hE ht back zz).fst.sub (ratio_path_cont I E hE ht back z').fst).norm).pow 3).inv₀
      (fun v _ => pow_ne_zero _ (hd.trans_le (le_max_left _ _)).ne')
  have hB : I.Bker E back ρ z z'≤8*I.Bker E back ρ w z' := by
    unfold Step.Bker
    change charge N/I.h*(∫ v in I.a..I.b,F z v)≤8*(charge N/I.h*(∫ v in I.a..I.b,F w v))
    rw [show 8*(charge N/I.h*(∫ v in I.a..I.b,F w v))=charge N/I.h*(∫ v in I.a..I.b,8*F w v) by rw [intervalIntegral.integral_const_mul]; ring]
    apply mul_le_mul_of_nonneg_left _ (by unfold charge; positivity)
    apply intervalIntegral.integral_mono_on ht.order
      ((hF z).intervalIntegrable_of_Icc ht.order) ((hF w).const_mul 8 |>.intervalIntegrable_of_Icc ht.order)
    exact hpoint
  have hB0 : 0≤I.Bker E back ρ w z' := by
    unfold Step.Bker
    exact mul_nonneg (by unfold charge; positivity) (intervalIntegral.integral_nonneg ht.order fun v _ => by positivity)
  change min 1 (I.Bker E back ρ z z')≤8*min 1 (I.Bker E back ρ w z')
  by_cases h : I.Bker E back ρ w z'≤1
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans hB
  · rw [min_eq_left (le_of_not_ge h)]
    exact (min_le_left _ _).trans (by norm_num)

/-- Frozen S4.capped_kernel_rows, including the rows from discarded centres. -/
theorem out_gap_cap_rows (T pad Cf cf a : ℝ) (ha : 0<a) :
    ∃ C : ℝ, 0<C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T=T → ∀ N : ℕ, N₀≤N → 2≤N → ∀ I : Step N, I.Scales → I.InTime T → ∀ (ρ : ℝ), (N : ℝ)^(-1 : ℝ) ≤ ρ → ρ ≤ 1 → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z∈G, ∃ D : Finset (Fin N),
        (D.card:ℝ)≤C*logScale N^m*likelihoodScale N ∧ ∀ i, ∑ l∈Dᶜ.erase i, min 1 (I.Bker E back ρ (Z i) (Z l))≤C*logScale N^m := by
  classical
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,fun E hE => (hCf hE.data.C_pos).elim⟩
  by_cases hcf : 0<cf
  swap
  · exact ⟨1,one_pos,0,0,fun E hE => (hcf hE.data.c_pos).elim⟩
  obtain ⟨n₁,hsmall⟩ := ratio_small_steps (1+Cf) (by linarith)
  obtain ⟨n₂,htail⟩ := capped_phase_tail T pad Cf cf a hCf hcf ha
  let g0 : TubeIndex := ((fun _ => 0,fun _ => 0),0)
  obtain ⟨n₃,hselect⟩ := capped_grid_selection g0 (a+1) (by linarith) 98
  let K := 256*coarseMassK Cf cf+8
  have hK : 0≤K := by unfold K; linarith [coarseMassK_nonneg Cf cf hCf.le]
  let C := 8*(1+5*(100+2*Real.exp (a+4)*K))
  have hC : 5≤C := by unfold C; nlinarith [mul_nonneg (Real.exp_pos (a+4)).le hK]
  refine ⟨C,by linarith,2,max n₁ (max n₂ n₃),?_⟩
  intro E hE hT N hN hN2 I hI ht ρ hρN hρ back
  have ht' : I.InTime E.T := hT.symm ▸ ht
  have hs : I.from' back∈Set.Icc 0 T := by
    have h := miss_from_mem ht back
    exact ⟨ht.start.trans h.1,h.2.trans ht.stop⟩
  have hs' := miss_padded hE ht' (miss_from_mem ht' back)
  have hsm : (1+Cf)*I.h≤1/2 := (hsmall N (by omega) hN2 I hI).1.trans (by norm_num)
  have hh := (miss_step_scales I hN2 hI).1
  have hd : 0 < ρ := (Real.rpow_pos_of_pos (by positivity : (0:ℝ) < N) _).trans_le hρN
  let μ := RepulsiveChaos.markLaw E.f (I.from' back)
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData (I.from' back) hs').1
  let W := fun g : TubeIndex => out_gap_capped I E back ρ (tubeIntercept N g,tubeVelocity N g)
  let M := K*logScale N*charge N
  have hL : 1≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN2; exact hL
  have hL2 : 1≤logScale N^2 := one_le_pow₀ hL
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hM : 0≤M := by unfold M charge; positivity
  have hmean (g : TubeIndex) := out_gap_cap_mean I E hE ht' hN2 hh ρ hd hρN hρ back (tubeIntercept N g,tubeVelocity N g)
  obtain ⟨G,hG,hZG⟩ := hselect N (by omega) hN2 μ (tubeGrid N) (tube_grid_card N hN2) W
    (fun g => (hmean g).1) (fun g z => (hmean g).2.1 z) M hM (fun g => (hmean g).2.2)
  let H := {Z : Config N | ∀ i, ‖Z i‖≤(N:ℝ)^3}
  have hH := htail E.f (hT ▸ hE.data) N (by omega) hN2 (I.from' back) hs
  have hG' : SampleGood (a+1) 1 (productLaw E.f (I.from' back) N) G := hG
  refine ⟨G∩H,⟨hG'.1.inter hH.1,?_⟩,?_⟩
  · rw [Set.compl_inter,one_mul]
    refine (measure_union_le _ _).trans ?_
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N))+ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N)) := by
        exact add_le_add (by simpa only [one_mul] using hG'.2) (by simpa only [one_mul] using hH.2)
      _ = ENNReal.ofReal (2*Real.exp (-(a+1)*likelihoodScale N)) := by rw [←ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have h2 : (2:ℝ)≤Real.exp (likelihoodScale N) := by linarith [Real.add_one_le_exp (likelihoodScale N)]
        have h := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(a+1)*likelihoodScale N)).le
        rw [←Real.exp_add] at h
        convert h using 1 <;> ring)
  intro Z hZ
  obtain ⟨D,hD,hrow⟩ := hZG Z hZ.1
  refine ⟨D,hD.trans ?_,?_⟩
  · have h1 : 5*logScale N≤C*logScale N^2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  intro i
  obtain ⟨g,hg,hdom⟩ := out_gap_cap_grid I E hE ht' hN2 hh ρ hd hρN hsm back (Z i) (hZ.2 i)
  have hrow' := hrow g hg
  have hfactor : (N:ℝ)*M=K*logScale N := by unfold M charge; field_simp
  have hrow'' : ∑ l∈Dᶜ,W g (Z l)≤1+5*logScale N*(98*logScale N+2*Real.exp (a+4)*K*logScale N+2) := by
    refine hrow'.trans_eq ?_
    rw [show a+1+3=a+4 by ring]
    rw [show (2*Real.exp (a+4)*(N:ℝ)*M)=2*Real.exp (a+4)*((N:ℝ)*M) by ring,hfactor]
    ring
  have hrow_small : 8*(1+5*logScale N*(98*logScale N+2*Real.exp (a+4)*K*logScale N+2))≤C*logScale N^2 := by
    unfold C
    nlinarith [mul_le_mul_of_nonneg_left hL (show 0≤logScale N by linarith)]
  calc
    _ ≤ ∑ l∈Dᶜ.erase i,8*W g (Z l) := sum_le_sum fun l _ => hdom (Z l)
    _ ≤ ∑ l∈Dᶜ,8*W g (Z l) := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun l _ _ => mul_nonneg (by norm_num) ((hmean g).2.1 _).1)
    _ = 8*(∑ l∈Dᶜ,W g (Z l)) := by rw [mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hrow'' (by norm_num)).trans hrow_small

private lemma out_gap_cap_complete {ι : Type} [Fintype ι] [DecidableEq ι] (D : Finset ι)
    (f : ι → ι → ℝ) (B : ℝ) (hB : 0 < B) (hf : ∀ i j, 0 ≤ f i j)
    (hsym : ∀ i j, f i j = f j i) (hrow : ∀ i, ∑ j ∈ Dᶜ.erase i, f i j ≤ B) :
    ∃ D' : Finset ι, (D'.card : ℝ) ≤ 2 * D.card ∧ D ⊆ D' ∧
      ∀ i ∈ D'ᶜ, (∑ j ∈ univ.erase i, f i j) ≤ 2 * B := by
  let Bad := Dᶜ.filter fun i => B < ∑ j ∈ D, f i j
  have hbad : (Bad.card : ℝ) ≤ D.card := by
    apply le_of_mul_le_mul_right _ hB
    calc
      _ = ∑ _i ∈ Bad, B := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ Bad, ∑ j ∈ D, f i j :=
        sum_le_sum fun i hi => (mem_filter.mp hi).2.le
      _ ≤ ∑ i ∈ Dᶜ, ∑ j ∈ D, f i j :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sum_nonneg fun j _ => hf i j)
      _ = ∑ j ∈ D, ∑ i ∈ Dᶜ, f j i := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => hsym i j
      _ ≤ ∑ _j ∈ D, B := sum_le_sum fun j hj => by
        rw [← erase_eq_of_notMem (show j ∉ Dᶜ by simpa using hj)]
        exact hrow j
      _ = _ := by simp [nsmul_eq_mul]
  refine ⟨D ∪ Bad, ?_, subset_union_left, ?_⟩
  · calc
      _ ≤ (D.card : ℝ) + Bad.card := by exact_mod_cast card_union_le D Bad
      _ ≤ (D.card : ℝ) + D.card := add_le_add le_rfl hbad
      _ = _ := by ring
  intro i hi
  have hiD : i ∉ D := fun h => (mem_compl.mp hi) (mem_union_left _ h)
  have hmiss : ∑ j ∈ D, f i j ≤ B := le_of_not_gt fun hl =>
    (mem_compl.mp hi) (mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr hiD, hl⟩))
  have hsplit : (∑ j ∈ univ.erase i, f i j) = (∑ j ∈ Dᶜ.erase i, f i j) + ∑ j ∈ D, f i j := by
    apply add_right_cancel (b := f i i)
    rw [sum_erase_add _ _ (mem_univ _), add_right_comm, sum_erase_add _ _ (mem_compl.mpr hiD)]
    exact (sum_add_sum_compl Dᶜ (f i)).symm.trans (by rw [compl_compl])
  rw [hsplit]
  exact (add_le_add (hrow i) hmiss).trans_eq (by ring)

private lemma out_gap_cap_radius {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ)^(-1 : ℝ) ≤ scrr N ∧ scrr N ≤ 1 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have he : scrr N = (N : ℝ) ^ (-(0.4989675 : ℝ)) := by
    unfold scrr dPlus sch1 scLam powScale
    conv_lhs => arg 1; arg 1; arg 1; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hp, ← Real.rpow_mul hp.le, ← Real.rpow_sub hp]
    congr 1
    norm_num [eta]
  rw [he]
  exact ⟨Real.rpow_le_rpow_of_exponent_le hn (by norm_num),
    Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)⟩

theorem out_gap_caps (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.h = sch1 N → I.d = scd1 N → I.InTime T → ∀ back,
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧
          ∀ Z ∈ G, ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
            ∀ i ∈ Dᶜ, (∑ l ∈ Finset.univ.erase i, min 1 (I.Bker E back (scrr N) (Z i) (Z l))) ≤
              C * logScale N ^ m ∧
              ∑ l ∈ Dᶜ.erase i, min 1 (I.Bker E back (scrr N) (Z l) (Z i)) ≤ C * logScale N ^ m := by
  obtain ⟨C, hC, m, N₀, htest⟩ := out_gap_cap_rows T pad Cf cf a ha
  refine ⟨2 * C, by positivity, m, N₀, ?_⟩
  intro E hE hET N hN₀ hN I hh hd ht back
  obtain ⟨hrN, hr₁⟩ := out_gap_cap_radius hN
  have hI : I.Scales := Or.inr (Or.inl ⟨hh, hd⟩)
  obtain ⟨G, hG, hbound⟩ := htest E hE hET N hN₀ hN I hI ht (scrr N) hrN hr₁ back
  refine ⟨G, hG, fun Z hZ => ?_⟩
  obtain ⟨D, hD, hrow⟩ := hbound Z hZ
  let B := C * logScale N ^ m
  let f (i j : Fin N) := min 1 (I.Bker E back (scrr N) (Z i) (Z j))
  have hL : 1 ≤ logScale N := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN
    exact hL
  have hB : 0 < B := mul_pos hC (pow_pos (zero_lt_one.trans_le hL) _)
  have hsym (i j : Fin N) : f i j = f j i := congrArg (min 1) (inl_Bker_symm I E back _ _ _)
  have hf (i j : Fin N) : 0 ≤ f i j := by
    refine le_min zero_le_one ?_
    unfold Step.Bker
    have hh₀ := (miss_step_scales I hN hI).1
    exact mul_nonneg (by unfold charge; positivity) (intervalIntegral.integral_nonneg ht.order fun _ _ =>
      inv_nonneg.mpr (pow_nonneg (le_max_of_le_right (norm_nonneg _)) _))
  obtain ⟨D', hD', hsub, hfull⟩ := out_gap_cap_complete D f B hB hf hsym hrow
  refine ⟨D', hD'.trans ((mul_le_mul_of_nonneg_left hD (by norm_num)).trans_eq (by ring)), ?_⟩
  intro i hi
  constructor
  · exact (hfull i hi).trans_eq (by dsimp [B]; ring)
  · change (∑ l ∈ D'ᶜ.erase i, f l i) ≤ _
    rw [sum_congr rfl (fun l _ => hsym l i)]
    have hset : D'ᶜ.erase i ⊆ Dᶜ.erase i := erase_subset_erase _ (compl_subset_compl.mpr hsub)
    exact ((sum_le_sum_of_subset_of_nonneg hset (fun j _ _ => hf i j)).trans (hrow i)).trans
      (by change B ≤ _; dsimp only [B]; nlinarith [hB.le])

end ChaosF.Proofs
