module
public import RepulsiveChaos.Step.Rest.NearBudget
public import RepulsiveChaos.Step.Rest.LinearBudget

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- CP9 with the square estimate already furnished by CP8. This is not
an additional premise of the frozen comparison theorem: CP10 calls CP8
first and supplies it. -/
theorem absolute_work_bound_of_square (δ σ T pad Cdata cdata Cgeom Cerr : ℝ) (Kgeom Kerr : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) (herr : 0 ≤ Cerr)
    (tuning : StepTuning) (ht : tuning.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata →
    s.δ = δ → s.σ = σ → s.tuning = tuning →
    ∀ S : Finset (Fin N), GeometricStepOutput s S Cgeom Kgeom →
    (∀ back : Bool, (∑ i ∈ S,(maxStepError s back i)^2) ≤ Cerr*logScale N^Kerr*spacingD N) →
    (∀ back : Bool, (∑ i, maxStepError s back i) ≤ Cgeom*logScale N^Kgeom/(spacingD N)) →
    (∀ back : Bool, ∀ t ∈ Icc s.a s.b, ∀ i ∈ S,
      (∑ j ∈ S.filter (fun j => j ≠ i),
        charge N*‖radialForce χ (coreForce (coreRadius δ N) σ) (radiusR δ N)
          ((refStep s back t i).1-(refStep s back t j).1) -
          radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4)
          ((refStep s back t i).1-(refStep s back t j).1)‖) ≤
        Cgeom*logScale N^Kgeom*radiusR δ N) →
    ∀ back : Bool, stepAbsoluteError χ s S back ≤ C*logScale N^K*radiusR δ N := by
  obtain ⟨C₁,hC₁,K₁,N₁,hDiff⟩ := near_difference_sum δ σ T pad Cdata cdata Cgeom Kgeom χ hχ hδ hδ' hσ hσ' hgeom
  obtain ⟨C₂,hC₂,K₂,N₂,hWeight⟩ := weighted_near_reference δ σ T pad Cdata cdata Cgeom Cerr Kgeom Kerr χ hχ hδ hδ' hσ hσ' hgeom herr
  obtain ⟨M,hM,hCent⟩ := centred_near_difference_bound T pad Cdata cdata χ hχ
  let C := 1+2*max Cdata 0*C₁+max Cdata 0*C₂+2*M*Cgeom
  let K := K₁+K₂+Kgeom
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,K,max (max N₁ N₂) 2,?_⟩
  intro N hN s hs hδs hσs htune S hS hsq hsum hrow back
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  let D := spacingD N
  let L := logScale N
  let R := radiusR δ N
  let q := charge N
  let d := maxStepError s back
  let I := Icc s.a s.b
  let X := physical s
  let Y := refStep s back
  let F := nearForce χ δ σ N
  let V (i j : Fin N) (t : ℝ) := q*‖F ((X t i).1-(X t j).1)-F ((Y t i).1-(Y t j).1)‖
  let W (i j : Fin N) (t : ℝ) := q*‖F ((Y t i).1-(Y t j).1)‖
  let A (i j : Fin N) (t : ℝ) := |centredScore s.f F t (X t i) (X t j)-centredScore s.f F t (Y t i) (Y t j)|
  have hD : 0 < D := by unfold D spacingD; positivity
  have hL : 1 ≤ L := step_logScale_one_le hN2
  have hLp : 0 < L := by linarith
  have hR : 0 < R := by unfold R radiusR; positivity
  have hDR : D ≤ R := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hqN : q*(N:ℝ)=1 := by unfold q charge; exact inv_mul_cancel₀ hp.ne'
  have hd (i : Fin N) : 0 ≤ d i := maxStepError_nonneg T pad Cdata cdata s hs back i
  have hCd := hs.2.2.2.2.2.2.1.C_pos
  have hε : 0 < coreRadius δ N := by unfold coreRadius; positivity
  have hpoint (i j : Fin N) (t : ℝ) (ht : t ∈ I) :
      q*A i j t ≤ 2*Cdata*V i j t+Cdata*(d i+d j)*W i j t+M*R*q*(d i+d j) := by
    have hh := hCent s.f hs.2.2.2.2.2.2.1 t (step_time_padded T pad Cdata cdata s hs t ht)
      (coreRadius δ N) σ R hε hσ (by linarith) hR (X t i) (X t j) (Y t i) (Y t j)
    change A i j t ≤ 2*Cdata*‖F ((X t i).1-(X t j).1)-F ((Y t i).1-(Y t j).1)‖+
      Cdata*(‖X t i-Y t i‖+‖X t j-Y t j‖)*‖F ((Y t i).1-(Y t j).1)‖+
      M*R*(‖X t i-Y t i‖+‖X t j-Y t j‖) at hh
    have hsumd := add_le_add (label_phase_error_le T pad Cdata cdata s hs back i t ht)
      (label_phase_error_le T pad Cdata cdata s hs back j t ht)
    change ‖X t i-Y t i‖+‖X t j-Y t j‖ ≤ d i+d j at hsumd
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsumd hCd.le) (norm_nonneg (F ((Y t i).1-(Y t j).1)))
    have h2 := mul_le_mul_of_nonneg_left hsumd (mul_nonneg hM hR.le)
    have hh' := hh.trans (add_le_add (add_le_add le_rfl h1) h2)
    exact (mul_le_mul_of_nonneg_left hh' hq).trans_eq (by unfold V W; ring)
  have hFc : Continuous F := (near_radial_facts χ hχ (coreRadius δ N) σ R hε hσ (by linarith)).1
  have hcX : ContinuousOn X I := (particleFlow_cont_all s.δ s.σ s.initial).continuousOn
  have hsCopy := hs
  obtain ⟨_,_,_,_,_,_,hd',htr,_,ha,hb,_⟩ := hsCopy
  have hcY : ContinuousOn Y I := continuousOn_pi.mpr fun k => refStep_continuousOn s hd'.pad_pos htr.1 ha hb back k
  have hVI (i j : Fin N) : IntegrableOn (V i j) I := by
    have hx (k : Fin N) := continuous_fst.comp_continuousOn ((continuousOn_pi.mp hcX) k)
    have hy (k : Fin N) := continuous_fst.comp_continuousOn ((continuousOn_pi.mp hcY) k)
    exact (continuousOn_const.mul ((hFc.comp_continuousOn ((hx i).sub (hx j))).sub (hFc.comp_continuousOn ((hy i).sub (hy j)))).norm).integrableOn_compact isCompact_Icc
  have hWI (i j : Fin N) : IntegrableOn (W i j) I := by
    have hy (k : Fin N) := continuous_fst.comp_continuousOn ((continuousOn_pi.mp hcY) k)
    exact (continuousOn_const.mul (hFc.comp_continuousOn ((hy i).sub (hy j))).norm).integrableOn_compact isCompact_Icc
  have hsingle (i j : Fin N) : q*(∫ t in I,A i j t) ≤
      2*Cdata*(∫ t in I,V i j t)+Cdata*(d i+d j)*(∫ t in I,W i j t)+M*R*q*(d i+d j)*D := by
    have hconstI : IntegrableOn (fun _ : ℝ => M*R*q*(d i+d j)) I := integrableOn_const (by simp [I])
    have hconst : (∫ _ in I,M*R*q*(d i+d j)) ≤ M*R*q*(d i+d j)*D := by
      rw [setIntegral_const,Measure.real_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hb.1),smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (step_length_le_spacing T pad Cdata cdata s hs) (mul_nonneg (mul_nonneg (mul_nonneg hM hR.le) hq) (add_nonneg (hd i) (hd j)))).trans_eq (by ring)
    rw [← integral_const_mul]
    calc
      _ ≤ ∫ t in I,2*Cdata*V i j t+Cdata*(d i+d j)*W i j t+M*R*q*(d i+d j) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => mul_nonneg hq (abs_nonneg _))
          (((hVI i j).const_mul _ |>.add ((hWI i j).const_mul _)).add hconstI)
          (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht; exact hpoint i j t ht)
      _ = 2*Cdata*(∫ t in I,V i j t)+Cdata*(d i+d j)*(∫ t in I,W i j t)+(∫ _ in I,M*R*q*(d i+d j)) := by
        have hsum1 := integral_add (((hVI i j).const_mul (2*Cdata)).add ((hWI i j).const_mul (Cdata*(d i+d j)))) hconstI
        have hsum2 := integral_add ((hVI i j).const_mul (2*Cdata)) ((hWI i j).const_mul (Cdata*(d i+d j)))
        simp only [Pi.add_apply] at hsum1 hsum2
        have hi₁ : (∫ t in I,2*Cdata*V i j t)=2*Cdata*(∫ t in I,V i j t) := integral_const_mul _ _
        have hi₂ : (∫ t in I,Cdata*(d i+d j)*W i j t)=Cdata*(d i+d j)*(∫ t in I,W i j t) := integral_const_mul _ _
        rw [hsum1,hsum2,hi₁,hi₂]
      _ ≤ _ := add_le_add_right hconst _
  have hbound₁ := hDiff N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) s hs hδs hσs S hS back (hsum back)
  have hbound₂ := hWeight N ((le_max_right _ _).trans ((le_max_left _ _).trans hN)) s hs hδs hσs S hS back (hsq back) (hsum back) (hrow back)
  change (∑ i ∈ S,∑ j ∈ S,∫ t in I,V i j t) ≤ C₁*L^K₁*D at hbound₁
  change (∑ i ∈ S,∑ j ∈ S,(d i+d j)*(∫ t in I,W i j t)) ≤ C₂*L^K₂*R at hbound₂
  have hsumS : (∑ i ∈ S,d i) ≤ Cgeom*L^Kgeom/D :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hd i).trans (hsum back)
  have hcard : (S.card:ℝ) ≤ N := by exact_mod_cast (S.card_le_univ.trans_eq (Fintype.card_fin N))
  have hcent : (∑ i ∈ S,∑ j ∈ S,M*R*q*(d i+d j)*D) ≤ 2*M*Cgeom*L^Kgeom*R := by
    have he (i j : Fin N) : M*R*q*(d i+d j)*D = (M*R*q*D)*(d i+d j) := by ring
    simp_rw [he,← Finset.mul_sum]
    have hh : (∑ i ∈ S,∑ j ∈ S,(d i+d j)) = 2*(S.card:ℝ)*(∑ i ∈ S,d i) := by
      simp_rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
      ring
    rw [hh]
    have hh' : q*(S.card:ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left hcard hq).trans_eq hqN
    calc
      _ = (2*M*R*D)*(q*(S.card:ℝ))*(∑ i ∈ S,d i) := by ring
      _ ≤ (2*M*R*D)*1*(Cgeom*L^Kgeom/D) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hh' (by positivity)) hsumS (Finset.sum_nonneg fun i _ => hd i) (by positivity)
      _ = _ := by field_simp [hD.ne']
  have hstep : stepAbsoluteError χ s S back ≤ ∑ i ∈ S,∑ j ∈ S,q*(∫ t in I,A i j t) := by
    unfold stepAbsoluteError
    rw [hδs,hσs]
    change q*(∑ i ∈ S,∑ j ∈ S.filter (fun j => i<j),∫ t in I,A i j t) ≤ _
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
      mul_nonneg hq (integral_nonneg fun _ => abs_nonneg _)
  have htotal := hstep.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsingle i j)
  refine htotal.trans ?_
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum]
  have hp₁ : L^K₁ ≤ L^K := pow_le_pow_right₀ hL (by dsimp [K]; omega)
  have hp₂ : L^K₂ ≤ L^K := pow_le_pow_right₀ hL (by dsimp [K]; omega)
  have h₁ : 2*Cdata*(∑ i ∈ S,∑ j ∈ S,∫ t in I,V i j t) ≤ 2*Cdata*C₁*L^K*R := by
    refine (mul_le_mul_of_nonneg_left hbound₁ (by positivity)).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hp₁ hC₁.le) hDR hD.le (by positivity)) (by positivity)).trans_eq (by ring)
  have h₂ : Cdata*(∑ i ∈ S,∑ j ∈ S,(d i+d j)*(∫ t in I,W i j t)) ≤ Cdata*C₂*L^K*R := by
    refine (mul_le_mul_of_nonneg_left hbound₂ hCd.le).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp₂ hC₂.le) hR.le) hCd.le).trans_eq (by ring)
  have h₃ : 2*M*Cgeom*L^Kgeom*R ≤ 2*M*Cgeom*L^K*R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by dsimp [K]; omega)) (by positivity)) hR.le
  -- Directly combine the three sums, keeping the constant-centering term in its original form.
  have hh : (∑ i ∈ S,∑ j ∈ S,M*R*q*(d i+d j)*D) ≤ 2*M*Cgeom*L^K*R := hcent.trans h₃
  -- All products are nonnegative, so the extra unit in C is harmless.
  have hfinal : 2*Cdata*C₁*L^K*R+Cdata*C₂*L^K*R+2*M*Cgeom*L^K*R ≤ C*L^K*R := by
    unfold C
    rw [max_eq_left hCd.le]
    nlinarith [show 0 ≤ L^K*R by positivity]
  have hPull : (∑ i ∈ S,∑ j ∈ S,Cdata*(d i+d j)*(∫ t in I,W i j t)) =
      Cdata*(∑ i ∈ S,∑ j ∈ S,(d i+d j)*(∫ t in I,W i j t)) := by
    simp_rw [mul_assoc,Finset.mul_sum]
  rw [hPull]
  exact (add_le_add (add_le_add h₁ h₂) hh).trans hfinal

end RepulsiveChaos.StepRest
