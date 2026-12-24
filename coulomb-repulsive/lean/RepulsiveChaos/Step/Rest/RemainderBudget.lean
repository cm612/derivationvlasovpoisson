module
public import RepulsiveChaos.Step.Rest.Remainder
public import RepulsiveChaos.Step.Rest.InternalDifference
public import RepulsiveChaos.Step.Rest.ExteriorAssembly

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- The unordered interval between the two launch/finish endpoints is the
whole step. -/
theorem launch_finish_uIcc {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c) (back : Bool) :
    uIcc (stepLaunch s back) (stepFinish s back)=Icc s.a s.b := by
  have hab := hs.2.2.2.2.2.2.2.2.2.2.1.1
  unfold stepLaunch stepFinish
  split_ifs <;> simp [uIcc_of_le hab,uIcc_of_ge hab]

/-- CP2 in norm: compare with the unweighted acceleration difference
integral and split it into exterior, internal, and reference-field terms. -/
theorem remainder_row_bound {N : ℕ} (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (s : PhysicalStep N) (hs : s.Valid T pad Cdata cdata) (hδs : s.δ=δ) (hσs : s.σ=σ)
    (back : Bool) (i : Fin N) :
    stepRemainder s back i ≤
      (∫ t in Icc s.a s.b,‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (physical s t) Finset.univ i-
          exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (refStep s back t) Finset.univ i‖)+
      (∫ t in Icc s.a s.b,‖smallInternalRow χ δ σ s (physical s) t i-
          smallInternalRow χ δ σ s (refStep s back) t i‖)+
      Cdata*(spacingD N)^2*maxStepError s back i := by
  let D := spacingD N
  let d := maxStepError s back i
  let I := Icc s.a s.b
  let X := physical s
  let Y := refStep s back
  let l := stepLaunch s back
  let t := stepFinish s back
  let A := fun v => force s.δ s.σ (X v) i-force s.δ s.σ (Y v) i
  let E := fun v => ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f v (X v) Finset.univ i-
          exteriorStepRow χ δ σ (stepSide s.tuning N) s.f v (Y v) Finset.univ i‖
  let F := fun v => ‖smallInternalRow χ δ σ s X v i-smallInternalRow χ δ σ s Y v i‖
  have hN := hs.1
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hD : 0 < D := by unfold D spacingD; positivity
  have hd : 0 ≤ d := maxStepError_nonneg T pad Cdata cdata s hs back i
  have ht := finish_mem_step T pad Cdata cdata s hs back
  have hlen := step_length_le_spacing T pad Cdata cdata s hs
  have hgap (v : ℝ) (hv : v ∈ I) : |t-v| ≤ D := by
    exact (abs_le.mpr ⟨by linarith [ht.1,hv.2],by linarith [ht.2,hv.1]⟩ : |t-v| ≤ s.b-s.a).trans hlen
  have hI : uIcc l t=I := launch_finish_uIcc T pad Cdata cdata s hs back
  have hab := hs.2.2.2.2.2.2.2.2.2.2.1.1
  have hcore : stepRemainder s back i ≤ ∫ v in I,‖phaseWeight D t v (A v)‖ := by
    unfold stepRemainder
    rw [remainder_identity T pad Cdata cdata s hs back i]
    change ‖∫ v in l..t,phaseWeight D t v (∑ j ∈ Finset.univ.filter (fun j => j≠i),charge N •
      (coreForce (coreRadius s.δ N) s.σ ((X v i).1-(X v j).1)-
        coreForce (coreRadius s.δ N) s.σ ((Y v i).1-(Y v j).1)))‖ ≤ _
    have heq (v : ℝ) : (∑ j ∈ Finset.univ.filter (fun j => j≠i),charge N •
      (coreForce (coreRadius s.δ N) s.σ ((X v i).1-(X v j).1)-
        coreForce (coreRadius s.δ N) s.σ ((Y v i).1-(Y v j).1))) = A v := by
      unfold A force CoulombCutoff.particleForce charge
      have hh : Finset.univ.filter (fun j : Fin N => j ≠ i)=Finset.univ.erase i := by ext j; simp
      rw [hh,← smul_sub,← Finset.sum_sub_distrib,Finset.smul_sum]
    simp_rw [heq]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans_eq ?_
    have hmin : min l t=s.a := by unfold l t stepLaunch stepFinish; split_ifs <;> simp [hab]
    have hmax : max l t=s.b := by unfold l t stepLaunch stepFinish; split_ifs <;> simp [hab]
    unfold Set.uIoc I
    rw [hmin,hmax,integral_Icc_eq_integral_Ioc]
  have hsCopy := hs
  obtain ⟨_,_,_,_,_,_,hdata,htr,_,ha,hb,_⟩ := hsCopy
  have hcX : ContinuousOn X I := (particleFlow_cont_all s.δ s.σ s.initial).continuousOn
  have hcY : ContinuousOn Y I := continuousOn_pi.mpr fun j => refStep_continuousOn s hdata.pad_pos htr.1 ha hb back j
  have hCd := hdata.C_pos
  have hAc : ContinuousOn A I := by
    have hcK : Continuous (coreForce (coreRadius s.δ N) s.σ) :=
      (coreForce_bound_proof (by unfold coreRadius; positivity) hs.2.2.2.1 (by linarith [hs.2.2.2.2.1,hs.2.2.1])).1
    have hforce (Z : ℝ → Config N) (hZ : ContinuousOn Z I) : ContinuousOn (fun v => force s.δ s.σ (Z v) i) I := by
      unfold force CoulombCutoff.particleForce
      have hsum : ContinuousOn (fun v => ∑ j ∈ Finset.univ.erase i,coreForce (coreRadius s.δ N) s.σ ((Z v i).1-(Z v j).1)) I := by
        apply continuousOn_finsetSum
        intro j hj
        exact hcK.comp_continuousOn ((continuous_fst.comp_continuousOn ((continuousOn_pi.mp hZ) i)).sub
          (continuous_fst.comp_continuousOn ((continuousOn_pi.mp hZ) j)))
      exact hsum.const_smul ((N:ℝ)⁻¹)
    exact (hforce X hcX).sub (hforce Y hcY)
  have hAI : IntegrableOn (fun v => ‖A v‖) I := hAc.norm.integrableOn_compact isCompact_Icc
  have hWAI : IntegrableOn (fun v => ‖phaseWeight D t v (A v)‖) I :=
    (phaseWeight_continuousOn D t A I hAc).norm.integrableOn_compact isCompact_Icc
  have htotal : stepRemainder s back i ≤ ∫ v in I,‖A v‖ := hcore.trans
    (setIntegral_mono_on hWAI hAI measurableSet_Icc fun v hv => phaseWeight_norm_le D t v hD (hgap v hv) _)
  have hpoint (v : ℝ) (hv : v ∈ I) : ‖A v‖ ≤ E v+F v+Cdata*D*d := by
    have hsplit (Z : Config N) : force s.δ s.σ Z i =
      exteriorStepRow χ s.δ s.σ (stepSide s.tuning N) s.f v Z Finset.univ i+
      (∑ j ∈ Finset.univ.filter (fun j => j≠i),charge N • radialForce χ (coreForce (coreRadius s.δ N) s.σ)
        (stepSide s.tuning N/4) ((Z i).1-(Z j).1))+RepulsiveChaos.E s.f v (Z i).1 := by
      have hh := exterior_split s.δ s.σ χ hχ (stepSide s.tuning N) s.f v Z i
      rw [← force_sub_field_eq_rows s.δ s.σ hN] at hh
      calc _ = (force s.δ s.σ Z i-RepulsiveChaos.E s.f v (Z i).1)+RepulsiveChaos.E s.f v (Z i).1 := by abel
           _ = _ := by rw [hh]
    -- Local name E is used for the exterior row norm, so refer to the field by its namespace.
    have hEq : A v =
      (exteriorStepRow χ δ σ (stepSide s.tuning N) s.f v (X v) Finset.univ i-
        exteriorStepRow χ δ σ (stepSide s.tuning N) s.f v (Y v) Finset.univ i)+
      (smallInternalRow χ δ σ s X v i-smallInternalRow χ δ σ s Y v i)+
      (RepulsiveChaos.E s.f v (X v i).1-RepulsiveChaos.E s.f v (Y v i).1) := by
      unfold A
      rw [hsplit (X v),hsplit (Y v)]
      unfold smallInternalRow
      rw [hδs,hσs]
      abel
    have hLip := reference_field_lip hdata v (step_time_padded T pad Cdata cdata s hs v hv)
    have hfield := hLip.norm_sub_le (X v i).1 (Y v i).1
    change _ ≤ Cdata*‖labelPosError s back i v‖ at hfield
    have hf' : ‖RepulsiveChaos.E s.f v (X v i).1-RepulsiveChaos.E s.f v (Y v i).1‖ ≤ Cdata*D*d :=
      hfield.trans ((mul_le_mul_of_nonneg_left (label_displacement_le T pad Cdata cdata s hs back i v hv) hCd.le).trans_eq (by ring))
    rw [hEq]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans le_rfl) hf')
  have hX := step_exterior_row_continuousOn T pad Cdata cdata s hs χ hχ X hcX i
  have hY := step_exterior_row_continuousOn T pad Cdata cdata s hs χ hχ Y hcY i
  rw [hδs,hσs] at hX hY
  have hEI : IntegrableOn E I := ((hX.sub hY).norm).integrableOn_compact isCompact_Icc
  have hIX := smallInternalRow_continuousOn T pad Cdata cdata s hs χ hχ X hcX i
  have hIY := smallInternalRow_continuousOn T pad Cdata cdata s hs χ hχ Y hcY i
  rw [hδs,hσs] at hIX hIY
  have hFI : IntegrableOn F I := ((hIX.sub hIY).norm).integrableOn_compact isCompact_Icc
  have hconstI : IntegrableOn (fun _ : ℝ => Cdata*D*d) I := integrableOn_const (by simp [I])
  have hconst : (∫ _ in I,Cdata*D*d) ≤ Cdata*D^2*d := by
    rw [setIntegral_const,Measure.real_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab),smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hlen (by positivity)).trans_eq (by ring)
  change _ ≤ (∫ v in I,E v)+(∫ v in I,F v)+Cdata*D^2*d
  refine htotal.trans ?_
  calc
    _ ≤ ∫ v in I,E v+F v+Cdata*D*d := setIntegral_mono_on hAI ((hEI.add hFI).add hconstI) measurableSet_Icc hpoint
    _ = (∫ v in I,E v)+(∫ v in I,F v)+(∫ _ in I,Cdata*D*d) := by
      have hsum1 := integral_add (hEI.add hFI) hconstI
      have hsum2 := integral_add hEI hFI
      simp only [Pi.add_apply] at hsum1 hsum2
      rw [hsum1,hsum2]
    _ ≤ _ := add_le_add_right hconst _

end RepulsiveChaos.StepRest
