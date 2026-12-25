module
public import ChaosF.Section4.Proofs.PointwiseScales
public import ChaosF.Section4.Proofs.PointwiseExteriorSecant
public import ChaosF.Section4.Proofs.MissSum
public import ChaosF.Section4.Proofs.RatioSupport
public import ChaosF.Section4.Proofs.RatioGeometry
public import ChaosF.Section4.Proofs.PriceExteriorRow

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical Filter
set_option backward.isDefEq.respectTransparency false

theorem inl_muPlus (N : ℕ) (hN : 1≤N) : muPlus (scH N) N ≤ 2*(N:ℝ)^(20000*eta) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast hN
  have hc : scH N*(N:ℝ)^(-(20000*eta))≤hc (scH N) N := by
    unfold hc
    refine le_min ?_ ?_
    · exact mul_le_of_le_one_right (by unfold scH powScale; positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta]))
    · unfold scH powScale scD scW powScale
      rw [←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hc0 : 0<scH N*(N:ℝ)^(-(20000*eta)) := by unfold scH powScale; positivity
  have h1 : 1≤(N:ℝ)^(20000*eta) := Real.one_le_rpow hn1 (by norm_num [eta])
  have h2 : scH N/ChaosF.hc (scH N) N≤(N:ℝ)^(20000*eta) := by
    rw [div_le_iff₀ (hc0.trans_le hc)]
    have h3 : (N:ℝ)^(20000*eta)*(N:ℝ)^(-(20000*eta))=1 := by rw [←Real.rpow_add hn]; simp
    calc
      scH N = (N:ℝ)^(20000*eta)*(scH N*(N:ℝ)^(-(20000*eta))) := by linear_combination (-(scH N))*h3
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
  unfold muPlus
  linarith

/-- The inequalities between the scales of the inner step used by the assembly. -/
theorem inl_scales : ∃ N₀ : ℕ, ∀ N≥N₀, 2≤N → ∀ β : ℝ, BetaRange β →
    0<coreRadius β N ∧ coreRadius β N≤scd N/16 ∧ 0<scH N ∧ scH N≤1 ∧ 0<scd N ∧ scd N≤scH N ∧ scd N≤scD N ∧
    0<scds N ∧ muPlus (scH N) N*(scH N+scds N)≤1 ∧ scH N^2*S4.aOne N≤5*powScale (-20700) N*coreRadius β N ∧
    scH N*(scH N+scds N)≤2*powScale (-20700) N*dPlus (scH N) N := by
  obtain ⟨n₁,h₁⟩ := pointwise_smallness 0 0 0 0 (by norm_num) (by norm_num)
  obtain ⟨n₂,h₂⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (4:ℝ) (110440*eta) 1 0 (by norm_num [eta]) one_pos)
  refine ⟨max n₁ n₂,fun N hN h2 β hβ=>?_⟩
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  obtain ⟨hε,hed,hh,hd,_,_,_⟩ := h₁ N (by omega) h2 β hβ
  have hds : 0<scds N := by unfold scds powScale; positivity
  have hhds : scH N≤scds N := by unfold scH scds powScale; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hh1 : scH N≤1 := by unfold scH powScale; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hdh : scd N≤scH N := by unfold scd scH powScale; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hdD : scd N≤scD N := by unfold scd scD powScale; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  refine ⟨hε,hed,hh,hh1,hd,hdh,hdD,hds,?_,?_,?_⟩
  · have hb : (4:ℝ)*(N:ℝ)^(-(110440*eta))≤1 := by simpa only [pow_zero,mul_one] using h₂ N (by omega)
    have hsum : scH N+scds N≤2*scds N := by linarith
    calc
      _ ≤ (2*(N:ℝ)^(20000*eta))*(2*scds N) :=
        mul_le_mul (inl_muPlus N (by omega)) hsum (by positivity) (by positivity)
      _ = 4*(N:ℝ)^(-(110440*eta)) := by
        have : (N:ℝ)^(20000*eta)*scds N=(N:ℝ)^(-(110440*eta)) := by
          unfold scds powScale; rw [←Real.rpow_add hn]; congr 1; norm_num [eta]
        linear_combination 4*this
      _ ≤ 1 := hb
  · have he : scH N^2*(N:ℝ)^(-1/4:ℝ)≤powScale (-20700) N*(N:ℝ)^(-739/1000:ℝ) := by
      unfold scH powScale
      simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    have hεlo : (N:ℝ)^(-739/1000:ℝ)≤coreRadius β N := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hβ.2])
    have hp : 0≤powScale (-20700) N := by unfold powScale; positivity
    calc
      _ ≤ scH N^2*(5*(N:ℝ)^(-1/4:ℝ)) := mul_le_mul_of_nonneg_left (pointwise_aOne_bound N h2) (sq_nonneg _)
      _ = 5*(scH N^2*(N:ℝ)^(-1/4:ℝ)) := by ring
      _ ≤ 5*(powScale (-20700) N*coreRadius β N) :=
        mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hεlo hp)) (by norm_num)
      _ = _ := by ring
  · have he : scH N*scds N≤powScale (-20700) N*dPlus (scH N) N := by
      have hNh : (N:ℝ)*scH N=(N:ℝ)^(1-260880*eta) := by
        unfold scH powScale
        rw [show (1:ℝ)-260880*eta=1+((-260880:ℤ):ℝ)*eta by push_cast; ring,Real.rpow_add hn,Real.rpow_one]
      unfold dPlus
      rw [hNh,←Real.rpow_mul hn.le]
      unfold scH scds powScale
      rw [←Real.rpow_add hn,←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    have hsum : scH N+scds N≤2*scds N := by linarith
    calc
      _ ≤ scH N*(2*scds N) := mul_le_mul_of_nonneg_left hsum hh.le
      _ = 2*(scH N*scds N) := by ring
      _ ≤ 2*(powScale (-20700) N*dPlus (scH N) N) := mul_le_mul_of_nonneg_left he (by norm_num)
      _ = _ := by ring

theorem inl_Bker_symm {N : ℕ} (I : Step N) (E : Env) (back : Bool) (r : ℝ) (z z' : Phase) :
    I.Bker E back r z z'=I.Bker E back r z' z := by
  unfold Step.Bker
  simp only [norm_sub_rev]

/-- The secant estimate for the exterior force of one pair of labels with small position errors. -/
theorem inl_secant (χ : ℝ → ℝ) (hχ : RadialCutoff χ) : ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} (I : Step N) (E : Env) (pad Cf cf : ℝ),
    E.Good pad Cf cf → I.InTime E.T → 0<E.ε N → 0<I.d → E.ε N≤I.d/4 → ∀ Z : ℝ → Config N, E.Solution Z → ∀ (back : Bool) (δ : ℝ), 2*δ≤I.d/4 →
    ∀ i l : Fin N, (∀ u∈Icc I.a I.b,‖(Z u i).1-(I.ref E Z back u i).1‖≤δ) → (∀ u∈Icc I.a I.b,‖(Z u l).1-(I.ref E Z back u l).1‖≤δ) →
    I.fdiff E Z (outForce χ E.ζ (E.ε N) I.d) back i l≤C*δ*∫ u in I.a..I.b,charge N/max I.d ‖(I.ref E Z back u i).1-(I.ref E Z back u l).1‖^3 := by
  obtain ⟨C,hC,hsec⟩ := pointwise_exterior_secant hχ
  refine ⟨2*C,by positivity,fun {N} I E pad Cf cf hE ht he hd hed Z hZ back δ hδ i l hi hl=>?_⟩
  have hzc : Continuous Z := continuous_iff_continuousAt.mpr fun u=>(hZ.2 u).continuousAt
  have hK := miss_out_cont χ E.ζ hχ hE.cut (E.ε N) I.d he hd
  have hX (i : Fin N) : ContinuousOn (fun u=>(Z u i).1) (Icc I.a I.b) :=
    (continuous_fst.comp ((continuous_apply i).comp hzc)).continuousOn
  have hY (i : Fin N) : ContinuousOn (fun u=>(I.ref E Z back u i).1) (Icc I.a I.b) :=
    continuous_fst.comp_continuousOn (miss_ref_cont I E Z hE ht back i)
  unfold Step.fdiff
  rw [←intervalIntegral.integral_const_mul]
  have hu : uIcc I.a I.b=Icc I.a I.b := uIcc_of_le ht.order
  apply intervalIntegral.integral_mono_on ht.order
  · apply ContinuousOn.intervalIntegrable
    rw [hu]
    exact continuousOn_const.mul ((hK.comp_continuousOn ((hX i).sub (hX l))).sub (hK.comp_continuousOn ((hY i).sub (hY l)))).norm
  · apply ContinuousOn.intervalIntegrable
    rw [hu]
    refine continuousOn_const.mul (continuousOn_const.div ?_ (fun u _=>?_))
    · exact (continuousOn_const.sup ((hY i).sub (hY l)).norm).pow 3
    · exact (pow_pos (hd.trans_le (le_max_left _ _)) 3).ne'
  · intro u huu
    have hq : 0≤charge N := by unfold charge; positivity
    have hdiff : ‖((Z u i).1-(Z u l).1)-((I.ref E Z back u i).1-(I.ref E Z back u l).1)‖≤2*δ := by
      rw [show ((Z u i).1-(Z u l).1)-((I.ref E Z back u i).1-(I.ref E Z back u l).1)=
        ((Z u i).1-(I.ref E Z back u i).1)-((Z u l).1-(I.ref E Z back u l).1) by abel]
      exact (norm_sub_le _ _).trans (by linarith [hi u huu,hl u huu])
    have h := hsec E.ζ hE.cut (E.ε N) I.d he hd hed _ _ (hdiff.trans hδ)
    have hm : 0≤((max I.d ‖(I.ref E Z back u i).1-(I.ref E Z back u l).1‖)^3)⁻¹ :=
      inv_nonneg.mpr (pow_nonneg (hd.le.trans (le_max_left _ _)) 3)
    calc
      _ ≤ charge N*(C*((max I.d ‖(I.ref E Z back u i).1-(I.ref E Z back u l).1‖)^3)⁻¹*(2*δ)) :=
        mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hdiff (mul_nonneg hC.le hm))) hq
      _ = _ := by rw [div_eq_mul_inv]; ring

/-- The speeds of the labels of `A`, at both ends and in the integral. -/
theorem inl_speed_budget {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) (hZ : E.Solution Z)
    (ht : I.InTime E.T) (hh : 0<I.h) (A : Finset (Fin N)) (L V : ℝ) (hL : 0≤L)
    (hFast : ∀ u∈Icc I.a I.b,∑ i∈univ.filter (fun i=>L^2/2≤‖(Z u i).2‖),(1+‖(Z u i).2‖)≤V) :
    ∑ j∈A,(1+‖(Z I.a j).2‖+‖(Z I.b j).2‖+I.h⁻¹*∫ u in I.a..I.b,‖(Z u j).2‖)≤3*((A.card:ℝ)*(1+L^2)+V) := by
  have hzc : Continuous Z := continuous_iff_continuousAt.mpr fun u=>(hZ.2 u).continuousAt
  have hv (j : Fin N) : Continuous (fun u=>‖(Z u j).2‖) := (continuous_snd.comp ((continuous_apply j).comp hzc)).norm
  have hpt (u : ℝ) (hu : u∈Icc I.a I.b) : ∑ j∈A,(1+‖(Z u j).2‖)≤(A.card:ℝ)*(1+L^2)+V := by
    have h1 (j : Fin N) : 1+‖(Z u j).2‖≤(1+L^2)+(if L^2/2≤‖(Z u j).2‖ then 1+‖(Z u j).2‖ else 0) := by
      split
      · exact le_add_of_nonneg_left (by positivity)
      · nlinarith [sq_nonneg L]
    refine (sum_le_sum fun j _=>h1 j).trans ?_
    rw [sum_add_distrib]
    refine add_le_add (le_of_eq (by rw [sum_const,nsmul_eq_mul])) ?_
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun j _ _=>by split <;> positivity)).trans ?_
    rw [←sum_filter]
    exact hFast u hu
  have hsum : ∑ j∈A,I.h⁻¹*∫ u in I.a..I.b,‖(Z u j).2‖≤(A.card:ℝ)*(1+L^2)+V := by
    have hV : 0≤(A.card:ℝ)*(1+L^2)+V := (sum_nonneg fun j _=>by positivity).trans (hpt I.a ⟨le_rfl,ht.order⟩)
    rw [←mul_sum,←intervalIntegral.integral_finsetSum (fun j _=>(hv j).intervalIntegrable _ _)]
    have h2 : (∫ u in I.a..I.b,∑ j∈A,‖(Z u j).2‖)≤∫ _ in I.a..I.b,((A.card:ℝ)*(1+L^2)+V) := by
      refine intervalIntegral.integral_mono_on ht.order ((continuous_finsetSum _ fun j _=>hv j).intervalIntegrable _ _)
        intervalIntegrable_const (fun u hu=>?_)
      exact (sum_le_sum fun j _=>le_add_of_nonneg_left zero_le_one).trans (hpt u hu)
    rw [intervalIntegral.integral_const,smul_eq_mul] at h2
    rw [inv_mul_le_iff₀ hh]
    exact h2.trans (mul_le_mul_of_nonneg_right ht.length hV)
  have h3 : ∑ j∈A,(1+‖(Z I.a j).2‖+‖(Z I.b j).2‖+I.h⁻¹*∫ u in I.a..I.b,‖(Z u j).2‖)≤
      ∑ j∈A,(1+‖(Z I.a j).2‖)+∑ j∈A,(1+‖(Z I.b j).2‖)+∑ j∈A,I.h⁻¹*∫ u in I.a..I.b,‖(Z u j).2‖ := by
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum fun j _=>by linarith
  refine h3.trans ?_
  linarith [hpt I.a ⟨le_rfl,ht.order⟩,hpt I.b ⟨ht.order,le_rfl⟩]
end ChaosF.Proofs
