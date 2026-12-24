module
public import RepulsiveChaos.Step.Rest.RowColumn

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

theorem exterior_row_kernel {N : ℕ} (hN : 2 ≤ N) (δ σ d : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) (i : Fin N) :
    exteriorStepRow χ δ σ d f t Z Finset.univ i =
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),charge N • smallExteriorKernel χ (coreRadius δ N) σ d ((Z i).1-(Z j).1)) -
      E f t (Z i).1 := by
  have hh := exterior_split δ σ χ hχ d f t Z i
  rw [← force_sub_field_eq_rows δ σ hN] at hh
  unfold force CoulombCutoff.particleForce at hh
  unfold charge smallExteriorKernel
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib]
  have hfilter : (Finset.univ : Finset (Fin N)).filter (fun j => j ≠ i) = Finset.univ.erase i := by ext j; simp
  rw [hfilter,← Finset.smul_sum]
  rw [hfilter] at hh
  unfold charge at hh
  calc
    _ = (exteriorStepRow χ δ σ d f t Z Finset.univ i+∑ j ∈ Finset.univ.erase i,(N:ℝ)⁻¹ •
      radialForce χ (coreForce (coreRadius δ N) σ) (d/4) ((Z i).1-(Z j).1))-
      (∑ j ∈ Finset.univ.erase i,(N:ℝ)⁻¹ • radialForce χ (coreForce (coreRadius δ N) σ) (d/4) ((Z i).1-(Z j).1)) := by abel
    _ = _ := by rw [← hh]; abel

/-- CP7 integrated exterior comparison, using both column bounds as the
paper's two-position secant requires. The later packing argument must
supply these; the lemma is uniform even for variable positive side. -/
theorem exterior_secant_both_columns (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ=δ → s.σ=σ →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool,
      (∀ Y ∈ ({physical s,refStep s back} : Set (ℝ → Config N)),∀ j,
        (∫ t in Icc s.a s.b, ∑ i ∈ S.filter (fun i => i ≠ j),
          charge N/(max (stepSide s.tuning N) (pairDist (Y t) i j))^3) ≤ Cgeom*spacingD N*logScale N^Kgeom) →
      (∑ i ∈ S, ∫ t in Icc s.a s.b, ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (physical s t) Finset.univ i -
          exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (refStep s back t) Finset.univ i‖) ≤
        C*logScale N^Kgeom*(spacingD N)^2*(∑ j, maxStepError s back j) := by
  obtain ⟨C₀,hC₀,hsec⟩ := smallExterior_secant_uniform χ hχ
  let C := 4*C₀*Cgeom+max Cdata 0
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro N hN s hs hδs hσs S hS back hcol
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let D := spacingD N
  let L := logScale N
  let d := maxStepError s back
  let I := Icc s.a s.b
  let X := physical s
  let Y := refStep s back
  let w := fun i j : Fin N => fun t => invCubeEntry s X t i j+invCubeEntry s Y t i j
  let W := fun i j : Fin N => ∫ t in I,w i j t
  have hD : 0 < D := by unfold D spacingD; positivity
  have hL : 1 ≤ L := step_logScale_one_le hN
  have hLp : 0 < L := by linarith
  have hside : 0 < stepSide s.tuning N := by unfold stepSide; exact mul_pos hs.2.2.2.2.2.1.1 hD
  have hε : 0 < coreRadius δ N := by unfold coreRadius; positivity
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hd (i : Fin N) : 0 ≤ d i := maxStepError_nonneg T pad Cdata cdata s hs back i
  have hCd := hs.2.2.2.2.2.2.1.C_pos
  have hsCopy := hs
  obtain ⟨_,_,_,_,_,_,hdata,htr,_,ha,hb,_⟩ := hsCopy
  have hxc : ContinuousOn X I := (particleFlow_cont_all s.δ s.σ s.initial).continuousOn
  have hyc : ContinuousOn Y I := continuousOn_pi.mpr fun i => refStep_continuousOn s hdata.pad_pos htr.1 ha hb back i
  have hwc (i j : Fin N) : ContinuousOn (w i j) I :=
    (invCubeEntry_continuousOn s X hside hxc i j).add (invCubeEntry_continuousOn s Y hside hyc i j)
  have hwI (i j : Fin N) : IntegrableOn (w i j) I := (hwc i j).integrableOn_compact isCompact_Icc
  have hw (i j : Fin N) (t : ℝ) : 0 ≤ w i j t :=
    add_nonneg (invCubeEntry_nonneg s X t i j) (invCubeEntry_nonneg s Y t i j)
  have hrowW (i : Fin N) (hi : i ∈ S) : (∑ j,W i j) ≤ 2*Cgeom*D*L^Kgeom := by
    unfold W
    rw [← integral_finsetSum _ (fun j _ => hwI i j)]
    have hrowEq (t : ℝ) : (∑ j,w i j t) = inverseCubeRow s X t i+inverseCubeRow s Y t i := by
      unfold w
      rw [Finset.sum_add_distrib,invCubeEntry_row,invCubeEntry_row]
    simp_rw [hrowEq]
    rw [integral_add (hS.2.2.2.2.2.2.1 i hi).1 (hS.2.2.2.2.2.1 back i hi).1]
    have hx := (hS.2.2.2.2.2.2.1 i hi).2
    have hy := (hS.2.2.2.2.2.1 back i hi).2
    change _ ≤ 2*Cgeom*D*L^Kgeom
    linarith
  have hcolW (j : Fin N) : (∑ i ∈ S,W i j) ≤ 2*Cgeom*D*L^Kgeom := by
    unfold W
    rw [← integral_finsetSum _ (fun i _ => hwI i j)]
    have hcolEq (t : ℝ) : (∑ i ∈ S,w i j t) = (∑ i ∈ S,invCubeEntry s X t i j)+(∑ i ∈ S,invCubeEntry s Y t i j) := by
      unfold w
      exact Finset.sum_add_distrib
    simp_rw [hcolEq]
    have hxI : IntegrableOn (fun t => ∑ i ∈ S,invCubeEntry s X t i j) I :=
      integrable_finsetSum _ (fun i _ => (invCubeEntry_continuousOn s X hside hxc i j).integrableOn_compact isCompact_Icc)
    have hyI : IntegrableOn (fun t => ∑ i ∈ S,invCubeEntry s Y t i j) I :=
      integrable_finsetSum _ (fun i _ => (invCubeEntry_continuousOn s Y hside hyc i j).integrableOn_compact isCompact_Icc)
    rw [integral_add hxI hyI]
    simp_rw [invCubeEntry_column]
    have hhx := hcol X (by simp [X]) j
    have hhy := hcol Y (by simp [Y]) j
    change _ ≤ 2*Cgeom*D*L^Kgeom
    linarith
  have hpsum : (∑ i ∈ S,∑ j,(d i+d j)*W i j) ≤ (2*Cgeom*D*L^Kgeom)*((∑ i ∈ S,d i)+(∑ j,d j)) :=
    row_column_weighted S Finset.univ d W _ hd hrowW (fun j _ => hcolW j)
  let G := smallExteriorKernel χ (coreRadius δ N) σ (stepSide s.tuning N)
  let B (i : Fin N) (t : ℝ) := ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (X t) Finset.univ i-
    exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (Y t) Finset.univ i‖
  have hpoint (i : Fin N) (t : ℝ) (ht : t ∈ I) :
      B i t ≤ C₀*D*(∑ j,(d i+d j)*w i j t)+Cdata*D*d i := by
    let a (j : Fin N) := charge N • (G ((X t i).1-(X t j).1)-G ((Y t i).1-(Y t j).1))
    have hrowDiff : exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (X t) Finset.univ i-
      exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (Y t) Finset.univ i =
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),a j)-
        (E s.f t (X t i).1-E s.f t (Y t i).1) := by
      rw [exterior_row_kernel hN δ σ _ χ hχ,exterior_row_kernel hN δ σ _ χ hχ]
      unfold a G
      simp_rw [smul_sub,Finset.sum_sub_distrib]
      abel
    have hE := reference_field_lip hdata t (step_time_padded T pad Cdata cdata s hs t ht)
    have hE' : ‖E s.f t (X t i).1-E s.f t (Y t i).1‖ ≤ Cdata*D*d i := by
      have hh := hE.norm_sub_le (X t i).1 (Y t i).1
      change _ ≤ Cdata*‖labelPosError s back i t‖ at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (label_displacement_le T pad Cdata cdata s hs back i t ht) hCd.le).trans_eq (by ring))
    have hpair (j : Fin N) (hj : j ≠ i) : ‖a j‖ ≤ C₀*D*((d i+d j)*w i j t) := by
      let x := (X t i).1-(X t j).1
      let y := (Y t i).1-(Y t j).1
      have hdx : ‖x-y‖ ≤ D*(d i+d j) := by
        have he : x-y=labelPosError s back i t-labelPosError s back j t := by unfold x y X Y labelPosError; abel
        rw [he]
        exact (norm_sub_le _ _).trans ((add_le_add (label_displacement_le T pad Cdata cdata s hs back i t ht)
          (label_displacement_le T pad Cdata cdata s hs back j t ht)).trans_eq (by unfold D; ring))
      have hs' := hsec (coreRadius δ N) σ (stepSide s.tuning N) hε hσ (by linarith) hside x y
      have hmx : 0 < max (stepSide s.tuning N) ‖x‖ := hside.trans_le (le_max_left _ _)
      have hmy : 0 < max (stepSide s.tuning N) ‖y‖ := hside.trans_le (le_max_left _ _)
      rw [Real.rpow_neg hmx.le,Real.rpow_neg hmy.le,Real.rpow_ofNat,Real.rpow_ofNat] at hs'
      have hww : w i j t=charge N*((max (stepSide s.tuning N) ‖x‖^3)⁻¹+(max (stepSide s.tuning N) ‖y‖^3)⁻¹) := by
        unfold w invCubeEntry pairDist x y
        rw [if_neg hj.symm,if_neg hj.symm]
        ring
      unfold a
      rw [norm_smul,Real.norm_of_nonneg hq]
      change charge N*‖G x-G y‖ ≤ _
      exact (mul_le_mul_of_nonneg_left (hs'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdx hC₀.le) (by positivity))) hq).trans_eq
        (by rw [hww]; ring)
    unfold B
    rw [hrowDiff]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hE')
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),C₀*D*((d i+d j)*w i j t) :=
        Finset.sum_le_sum fun j hj => hpair j (Finset.mem_filter.mp hj).2
      _ = C₀*D*(∑ j ∈ Finset.univ.filter (fun j => j ≠ i),(d i+d j)*w i j t) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => mul_nonneg (add_nonneg (hd i) (hd j)) (hw i j t)) (by positivity)
  have hrowInt (i : Fin N) : (∫ t in I,B i t) ≤ C₀*D*(∑ j,(d i+d j)*W i j)+Cdata*D^2*d i := by
    have hcX := step_exterior_row_continuousOn T pad Cdata cdata s hs χ hχ X hxc i
    have hcY := step_exterior_row_continuousOn T pad Cdata cdata s hs χ hχ Y hyc i
    rw [hδs,hσs] at hcX hcY
    have hBI : IntegrableOn (B i) I := ((hcX.sub hcY).norm).integrableOn_compact isCompact_Icc
    have hsumI : IntegrableOn (fun t => ∑ j,(d i+d j)*w i j t) I :=
      integrable_finsetSum _ (fun j _ => (hwI i j).const_mul _)
    have hconstI : IntegrableOn (fun _ : ℝ => Cdata*D*d i) I := integrableOn_const (by simp [I])
    have hconst : (∫ _ in I,Cdata*D*d i) ≤ Cdata*D^2*d i := by
      rw [setIntegral_const,Measure.real_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hb.1),smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (step_length_le_spacing T pad Cdata cdata s hs) (mul_nonneg (mul_nonneg hCd.le hD.le) (hd i))).trans_eq (by ring)
    calc
      _ ≤ ∫ t in I,C₀*D*(∑ j,(d i+d j)*w i j t)+Cdata*D*d i :=
        setIntegral_mono_on hBI ((hsumI.const_mul _).add hconstI) measurableSet_Icc (hpoint i)
      _ = C₀*D*(∑ j,(d i+d j)*W i j)+(∫ _ in I,Cdata*D*d i) := by
        rw [integral_add (hsumI.const_mul _) hconstI,integral_const_mul,integral_finsetSum _ (fun j _ => (hwI i j).const_mul _)]
        simp_rw [integral_const_mul]
        rfl
      _ ≤ _ := add_le_add_right hconst _
  change (∑ i ∈ S, ∫ t in I,B i t) ≤ C*L^Kgeom*D^2*(∑ j,d j)
  have hsum : (∑ i ∈ S,d i) ≤ ∑ j,d j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hd j
  have hsum0 : 0 ≤ ∑ j,d j := Finset.sum_nonneg fun j _ => hd j
  have hpow : 1 ≤ L^Kgeom := one_le_pow₀ hL
  calc
    _ ≤ ∑ i ∈ S,(C₀*D*(∑ j,(d i+d j)*W i j)+Cdata*D^2*d i) :=
      Finset.sum_le_sum fun i _ => hrowInt i
    _ = C₀*D*(∑ i ∈ S,∑ j,(d i+d j)*W i j)+Cdata*D^2*(∑ i ∈ S,d i) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    _ ≤ C₀*D*((2*Cgeom*D*L^Kgeom)*((∑ i ∈ S,d i)+(∑ j,d j)))+Cdata*D^2*(∑ j,d j) :=
      add_le_add (mul_le_mul_of_nonneg_left hpsum (by positivity)) (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ ≤ _ := by
      unfold C
      rw [max_eq_left hCd.le]
      have h1 := mul_le_mul_of_nonneg_left (add_le_add_right hsum (∑ j,d j)) (by positivity : 0 ≤ C₀*D*(2*Cgeom*D*L^Kgeom))
      have h2 := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ Cdata*D^2*(∑ j,d j))
      nlinarith

end RepulsiveChaos.StepRest
