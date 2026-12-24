module
public import RepulsiveChaos.Step.Rest.RingSecant
public import RepulsiveChaos.Step.Rest.OrderedRows

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

theorem invCubeEntry_symm {N : ℕ} (s : PhysicalStep N) (Y : ℝ → Config N) (t : ℝ) (i j : Fin N) :
    invCubeEntry s Y t i j=invCubeEntry s Y t j i := by
  unfold invCubeEntry pairDist
  by_cases h : i=j
  · subst j; simp
  · simp [h,Ne.symm h,norm_sub_rev]

/-- CP9 ring difference, summed before taking any row norm. Only retained
pairs occur and symmetry supplies the transposed row estimate. -/
theorem ring_difference_sum (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ s : PhysicalStep N,s.Valid T pad Cdata cdata → s.δ=δ → s.σ=σ →
      ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool,
      (∑ i, maxStepError s back i) ≤ Cgeom*logScale N^Kgeom/spacingD N →
      (∑ i ∈ S,∑ j ∈ S,∫ t in Icc s.a s.b,charge N*‖
        ringKernel χ (coreRadius δ N) σ (radiusR δ N) (stepSide s.tuning N) ((physical s t i).1-(physical s t j).1)-
        ringKernel χ (coreRadius δ N) σ (radiusR δ N) (stepSide s.tuning N) ((refStep s back t i).1-(refStep s back t j).1)‖) ≤
        C*logScale N^(2*Kgeom)*spacingD N := by
  obtain ⟨C₀,hC₀,hsec⟩ := ring_secant_uniform χ hχ
  refine ⟨4*C₀*Cgeom^2,by positivity,?_⟩
  intro N hN s hs hδs hσs S hS back hsum
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  let D := spacingD N
  let L := logScale N
  let d := maxStepError s back
  let I := Icc s.a s.b
  let X := physical s
  let Y := refStep s back
  let R := radiusR δ N
  let G := ringKernel χ (coreRadius δ N) σ R (stepSide s.tuning N)
  let w (i j : Fin N) (t : ℝ) := invCubeEntry s X t i j+invCubeEntry s Y t i j
  let W (i j : Fin N) := ∫ t in I,w i j t
  let A (i j : Fin N) (t : ℝ) := charge N*‖G ((X t i).1-(X t j).1)-G ((Y t i).1-(Y t j).1)‖
  have hD : 0 < D := by unfold D spacingD; positivity
  have hL := step_logScale_one_le hN
  have hLp : 0 < L := by exact zero_lt_one.trans_le hL
  have hside : 0 < stepSide s.tuning N := by unfold stepSide; exact mul_pos hs.2.2.2.2.2.1.1 hD
  have hsideR : stepSide s.tuning N ≤ 4*R := by
    have hDR : D ≤ R := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    exact (mul_le_of_le_one_left hD.le hs.2.2.2.2.2.1.2.1).trans (by linarith)
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hε : 0 < coreRadius δ N := by unfold coreRadius; positivity
  have hd (i : Fin N) : 0 ≤ d i := maxStepError_nonneg T pad Cdata cdata s hs back i
  have hXc : ContinuousOn X I := (particleFlow_cont_all s.δ s.σ s.initial).continuousOn
  have hsCopy := hs
  obtain ⟨_,_,_,_,_,_,hdata,htr,_,ha,hb,_⟩ := hsCopy
  have hYc : ContinuousOn Y I := continuousOn_pi.mpr fun i => refStep_continuousOn s hdata.pad_pos htr.1 ha hb back i
  have hwI (i j : Fin N) : IntegrableOn (w i j) I :=
    ((invCubeEntry_continuousOn s X hside hXc i j).add (invCubeEntry_continuousOn s Y hside hYc i j)).integrableOn_compact isCompact_Icc
  have hw (i j : Fin N) (t : ℝ) : 0 ≤ w i j t :=
    add_nonneg (invCubeEntry_nonneg s X t i j) (invCubeEntry_nonneg s Y t i j)
  have hrow (i : Fin N) (hi : i ∈ S) : (∑ j ∈ S,W i j) ≤ 2*Cgeom*D*L^Kgeom := by
    have hnon (j : Fin N) : 0 ≤ W i j := integral_nonneg fun t => hw i j t
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hnon j).trans ?_
    unfold W
    rw [← integral_finsetSum _ (fun j _ => hwI i j)]
    have heq (t : ℝ) : (∑ j,w i j t)=inverseCubeRow s X t i+inverseCubeRow s Y t i := by
      unfold w
      rw [Finset.sum_add_distrib,invCubeEntry_row,invCubeEntry_row]
    simp_rw [heq]
    rw [integral_add (hS.2.2.2.2.2.2.1 i hi).1 (hS.2.2.2.2.2.1 back i hi).1]
    linarith [(hS.2.2.2.2.2.2.1 i hi).2,(hS.2.2.2.2.2.1 back i hi).2]
  have hrowcol : (∑ i ∈ S,∑ j ∈ S,(d i+d j)*W i j) ≤ (2*Cgeom*D*L^Kgeom)*((∑ i ∈ S,d i)+(∑ j ∈ S,d j)) := by
    apply row_column_weighted S S d W _ hd hrow
    intro j hj
    have heq (i : Fin N) : W i j=W j i := by
      unfold W w
      simp_rw [invCubeEntry_symm s X _ i j,invCubeEntry_symm s Y _ i j]
    simp_rw [heq]
    exact hrow j hj
  have hpoint (i j : Fin N) (t : ℝ) (ht : t ∈ I) : A i j t ≤ C₀*D*((d i+d j)*w i j t) := by
    by_cases hij : i=j
    · subst j
      unfold A w
      simp [invCubeEntry]
    let x := (X t i).1-(X t j).1
    let y := (Y t i).1-(Y t j).1
    have hdx : ‖x-y‖ ≤ D*(d i+d j) := by
      have he : x-y=labelPosError s back i t-labelPosError s back j t := by unfold x y X Y labelPosError; abel
      rw [he]
      exact (norm_sub_le _ _).trans ((add_le_add (label_displacement_le T pad Cdata cdata s hs back i t ht)
        (label_displacement_le T pad Cdata cdata s hs back j t ht)).trans_eq (by unfold D; ring))
    have hs' := hsec (coreRadius δ N) σ R (stepSide s.tuning N) hε hσ (by linarith) hside hsideR x y
    have hmx : 0 < max (stepSide s.tuning N) ‖x‖ := hside.trans_le (le_max_left _ _)
    have hmy : 0 < max (stepSide s.tuning N) ‖y‖ := hside.trans_le (le_max_left _ _)
    rw [Real.rpow_neg hmx.le,Real.rpow_neg hmy.le,Real.rpow_ofNat,Real.rpow_ofNat] at hs'
    have hww : w i j t=charge N*((max (stepSide s.tuning N) ‖x‖^3)⁻¹+(max (stepSide s.tuning N) ‖y‖^3)⁻¹) := by
      unfold w invCubeEntry pairDist x y
      rw [if_neg hij,if_neg hij]
      ring
    change charge N*‖G x-G y‖ ≤ _
    exact (mul_le_mul_of_nonneg_left (hs'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdx hC₀.le) (by positivity))) hq).trans_eq
      (by rw [hww]; ring)
  have hAc (i j : Fin N) : ContinuousOn (A i j) I := by
    have hG := ringKernel_continuous χ hχ (coreRadius δ N) σ R (stepSide s.tuning N) hε hσ (by linarith)
    have hx (k : Fin N) := continuous_fst.comp_continuousOn ((continuousOn_pi.mp hXc) k)
    have hy (k : Fin N) := continuous_fst.comp_continuousOn ((continuousOn_pi.mp hYc) k)
    exact continuousOn_const.mul ((hG.comp_continuousOn ((hx i).sub (hx j))).sub (hG.comp_continuousOn ((hy i).sub (hy j)))).norm
  have hsingle (i j : Fin N) : (∫ t in I,A i j t) ≤ C₀*D*((d i+d j)*W i j) := by
    calc
      _ ≤ ∫ t in I,C₀*D*((d i+d j)*w i j t) :=
        setIntegral_mono_on ((hAc i j).integrableOn_compact isCompact_Icc) (((hwI i j).const_mul _).const_mul _) measurableSet_Icc (hpoint i j)
      _ = _ := by rw [integral_const_mul,integral_const_mul]
  change (∑ i ∈ S,∑ j ∈ S,∫ t in I,A i j t) ≤ 4*C₀*Cgeom^2*L^(2*Kgeom)*D
  have hsumS : (∑ i ∈ S,d i) ≤ Cgeom*L^Kgeom/D :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hd i).trans hsum
  calc
    _ ≤ ∑ i ∈ S,∑ j ∈ S,C₀*D*((d i+d j)*W i j) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsingle i j
    _ = C₀*D*(∑ i ∈ S,∑ j ∈ S,(d i+d j)*W i j) := by simp_rw [Finset.mul_sum]
    _ ≤ C₀*D*((2*Cgeom*D*L^Kgeom)*((∑ i ∈ S,d i)+(∑ j ∈ S,d j))) :=
      mul_le_mul_of_nonneg_left hrowcol (by positivity)
    _ ≤ C₀*D*((2*Cgeom*D*L^Kgeom)*(Cgeom*L^Kgeom/D+Cgeom*L^Kgeom/D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hsumS hsumS) (by positivity)) (by positivity)
    _ = _ := by rw [mul_comm (2:ℕ),pow_mul]; field_simp [hD.ne']; ring

end RepulsiveChaos.StepRest
