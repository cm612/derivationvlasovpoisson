module
public import RepulsiveChaos.Step.Rest.LabelDuhamel
public import RepulsiveChaos.Step.Rest.Scales

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

theorem phaseWeight_norm_le (D t v : ℝ) (hD : 0 < D) (hgap : |t-v| ≤ D) (x : Pos) :
    ‖phaseWeight D t v x‖ ≤ ‖x‖ := by
  unfold phaseWeight
  rw [Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hD]
  exact max_le (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hD).mpr hgap)) le_rfl

theorem scaled_error_extrema {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c)
    (back : Bool) (i : Fin N) :
    IsGreatest ((fun t => ‖scaledError s back t i‖) '' Icc s.a s.b) (maxStepError s back i) := by
  have hN := hs.1
  obtain ⟨j,hj⟩ : ∃ j : Fin N,j ≠ i := by
    let j₀ : Fin N := ⟨0,by omega⟩
    by_cases h : i=j₀
    · refine ⟨⟨1,by omega⟩,?_⟩
      intro he
      rw [h] at he
      have hh := congrArg Fin.val he
      simp [j₀] at hh
    · exact ⟨j₀,Ne.symm h⟩
  exact (step_extrema_facts T pad C c s hs back (i,j) (Ne.symm hj)).2.2.2.2 i

/-- CP3: direct Duhamel absorption for the globally Lipschitz reference
field. This handles either launch direction without an extra Gronwall axiom. -/
theorem scaled_error_gronwall (δ σ T pad Cdata cdata : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ →
      ∀ back : Bool, ∀ i : Fin N, IntegrableOn (fun u => ‖∑ j, forceRow δ σ s.f u (physical s u) i j‖) (Icc s.a s.b) volume ∧
        maxStepError s back i ≤ C*∫ u in Icc s.a s.b, ‖∑ j, forceRow δ σ s.f u (physical s u) i j‖ := by
  obtain ⟨N₀,hsmall⟩ := eventually_atTop.mp (logPow_rpow_small Cdata (2/3) (1/2) 0 (by norm_num) (by norm_num))
  refine ⟨2,by norm_num,max N₀ 2,?_⟩
  intro N hN s hs hδs hσs back i
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let D := spacingD N
  let I := Icc s.a s.b
  let d := maxStepError s back i
  let B := fun v => ‖∑ j,forceRow s.δ s.σ s.f v (physical s v) i j‖
  have hD : 0 < D := by unfold D spacingD; positivity
  have hCd := hs.2.2.2.2.2.2.1.C_pos
  have hext := scaled_error_extrema T pad Cdata cdata s hs back i
  obtain ⟨t,ht,hdt⟩ := hext.1
  change ‖scaledError s back t i‖=d at hdt
  have hd : 0 ≤ d := hdt ▸ norm_nonneg _
  have hBI : IntegrableOn B I := by
    have hc : ContinuousOn (physical s) I := (particleFlow_cont_all s.δ s.σ s.initial).continuousOn
    exact ((continuousOn_finsetSum _ fun j _ => step_forceRow_continuousOn T pad Cdata cdata s hs (physical s) hc i j).norm).integrableOn_compact isCompact_Icc
  have hlen := step_length_le_spacing T pad Cdata cdata s hs
  let J := uIcc (stepLaunch s back) t
  have hl := launch_mem_step T pad Cdata cdata s hs back
  have hsub : J ⊆ I := fun v hv => ⟨(le_min hl.1 ht.1).trans hv.1,hv.2.trans (max_le hl.2 ht.2)⟩
  have hgap (v : ℝ) (hv : v ∈ I) : |t-v| ≤ D := (abs_le.mpr ⟨by linarith [ht.1,hv.2],by linarith [ht.2,hv.1]⟩ : |t-v| ≤ s.b-s.a).trans hlen
  have hpos (v : ℝ) (hv : v ∈ I) : ‖labelPosError s back i v‖ ≤ D*d := by
    have h := (norm_fst_le (scaledError s back v i)).trans (hext.2 ⟨v,hv,rfl⟩)
    change ‖D⁻¹ • labelPosError s back i v‖ ≤ d at h
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hD.le),← div_eq_inv_mul] at h
    exact ((div_le_iff₀ hD).mp h).trans_eq (by ring)
  have hA (v : ℝ) (hv : v ∈ I) : ‖labelAccelError s back i v‖ ≤ B v+Cdata*D*d := by
    have hLip := reference_field_lip hs.2.2.2.2.2.2.1 v (step_time_padded T pad Cdata cdata s hs v hv)
    have hL := hLip.norm_sub_le (physical s v i).1 (refStep s back v i).1
    change ‖E s.f v (physical s v i).1-E s.f v (refStep s back v i).1‖ ≤ Cdata*‖labelPosError s back i v‖ at hL
    have heq : labelAccelError s back i v = (∑ j,forceRow s.δ s.σ s.f v (physical s v) i j)+
        (E s.f v (physical s v i).1-E s.f v (refStep s back v i).1) := by
      rw [← force_sub_field_eq_rows s.δ s.σ hN2]
      unfold labelAccelError
      abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hL.trans ((mul_le_mul_of_nonneg_left (hpos v hv) hCd.le).trans_eq (by ring))))
  have hG : IntegrableOn (fun v => ‖phaseWeight D t v (labelAccelError s back i v)‖) J :=
    (phaseWeight_continuousOn D t _ J ((labelAccel_continuousOn T pad Cdata cdata s hs back i).mono hsub)).norm.integrableOn_compact isCompact_uIcc
  have hconst : IntegrableOn (fun _ : ℝ => Cdata*D*d) I := integrableOn_const (by simp [I])
  have hsumI : IntegrableOn (fun v => B v+Cdata*D*d) I := hBI.add hconst
  have hnorm : d ≤ ∫ v in J, ‖phaseWeight D t v (labelAccelError s back i v)‖ := by
    rw [← hdt,scaled_error_integral T pad Cdata cdata s hs back i t ht]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans_eq ?_
    unfold J Set.uIcc Set.uIoc
    exact integral_Icc_eq_integral_Ioc.symm
  have htotal : d ≤ ∫ v in I,B v+Cdata*D*d :=
    hnorm.trans ((setIntegral_mono_on hG (hsumI.mono_set hsub) measurableSet_uIcc
      (fun v hv => (phaseWeight_norm_le D t v hD (hgap v (hsub hv)) _).trans (hA v (hsub hv)))).trans
      (setIntegral_mono_set hsumI (Filter.Eventually.of_forall fun _ => by unfold B; positivity) (Filter.Eventually.of_forall hsub)))
  have hconstB : (∫ _ in I,Cdata*D*d) ≤ Cdata*D^2*d := by
    rw [setIntegral_const,Measure.real_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr (ht.1.trans ht.2)),smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hlen (by positivity)).trans_eq (by ring)
  rw [integral_add hBI hconst] at htotal
  have hsmall' : Cdata*D^2 ≤ 1/2 := by
    have h := hsmall N ((le_max_left _ _).trans hN)
    rw [pow_zero,mul_one] at h
    unfold D spacingD
    rw [← Real.rpow_mul_natCast hp.le]
    convert h using 2 <;> ring
  have hfinal : d ≤ 2*(∫ v in I,B v) := by
    have h := mul_le_mul_of_nonneg_right hsmall' hd
    linarith [hconstB]
  change IntegrableOn (fun v => ‖∑ j,forceRow δ σ s.f v (physical s v) i j‖) I ∧ d ≤ _
  rw [← hδs,← hσs]
  exact ⟨hBI,hfinal⟩

end RepulsiveChaos.StepRest
