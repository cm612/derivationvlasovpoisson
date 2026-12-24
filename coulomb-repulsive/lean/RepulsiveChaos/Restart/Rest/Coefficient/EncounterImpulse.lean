module
public import RepulsiveChaos.Restart.Rest.Coefficient.EncounterDwell

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

set_option maxHeartbeats 500000 in
/-- Both orientations use the right endpoint as the mark. A force impulse
on a reference encounter is bounded by the reciprocal-square occupation
integral plus the bounded mean-field correction. -/
theorem encounter_impulse_bound {N : ℕ} (δ σ T pad Cd cd : ℝ)
    (f : ℝ → Phase → ℝ) (hf : RepulsiveData T pad Cd cd f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : TransportsReference T pad f φ)
    (hN : 2≤N) (hσ : 0<σ) (hσ1 : σ<1) (a b : ℝ)
    (ha : a∈Icc 0 T) (hb : b∈Icc a T) (hlen : b-a≤spacingD N)
    (back : Bool) (z z' : Phase) (r : ℝ) (hr : 0<r)
    (hsmall : 4*Cd*spacingD N≤r/spacingD N)
    (hmin : ∀ t∈Icc a b,r≤max (coreRadius δ N) ‖(φ t b z).1-(φ t b z').1‖) :
    ‖impulseAtEnd δ σ N back f φ a b z z'‖ ≤
      16*charge N/(r*max ‖z.2-z'.2‖ (r/spacingD N))+2*Cd*charge N*spacingD N := by
  let D := spacingD N
  let ε := coreRadius δ N
  let ρ := fun t : ℝ => max ε ‖(φ t b z).1-(φ t b z').1‖
  let l := if back then b else a
  let t := if back then a else b
  let A := fun u : ℝ => charge N • coreForce ε σ ((φ u b z).1-(φ u b z').1) -
      ((N:ℝ)-1)⁻¹ • E f u (φ u b z).1
  have hD : 0<D := spacingD_pos (by omega)
  have hε : 0<ε := coreRadius_pos (by omega) δ
  have hq : 0≤charge N := by unfold charge;positivity
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN2 : (2:ℝ)≤N := by exact_mod_cast hN
  have hfac : ((N:ℝ)-1)⁻¹≤2*charge N := by
    unfold charge;rw [inv_eq_one_div,inv_eq_one_div,← mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ (by linarith) hn).2
    linarith
  have hF (x : Pos) : ‖coreForce ε σ x‖≤(max ε ‖x‖)⁻¹^2 := by
    rcases le_total ε ‖x‖ with h|h
    · rw [max_eq_right h]
      exact coreForce_norm_away ε σ ‖x‖ hε hσ1 (hε.trans_le h) x le_rfl
    · rw [max_eq_left h]
      have hh := (coreForce_bound hε hσ hσ1).2 x
      rw [Real.rpow_neg hε.le,Real.rpow_two] at hh
      simpa only [inv_pow] using hh
  have hA (u : ℝ) (hu : u∈Icc a b) : ‖A u‖≤charge N*(ρ u)⁻¹^2+2*Cd*charge N := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    have h1 := mul_le_mul_of_nonneg_left (hF ((φ u b z).1-(φ u b z').1)) hq
    have h2 := mul_le_mul hfac (E_norm_le hf (stop_padded hf ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩) (φ u b z).1)
      (norm_nonneg _) (show 0≤2*charge N by positivity)
    change _≤charge N*(ρ u)⁻¹^2+2*Cd*charge N
    change charge N*‖coreForce ε σ ((φ u b z).1-(φ u b z').1)‖≤charge N*(ρ u)⁻¹^2 at h1
    nlinarith only [h1,h2]
  have hc (w : Phase) : ContinuousOn (fun u => (φ u b w).1) (Icc a b) :=
    continuous_fst.comp_continuousOn (hφ.1.joint_continuous.comp
      ((continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn)
      (fun u hu => ⟨stop_padded hf ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩,stop_padded hf ⟨ha.1.trans hb.1,hb.2⟩,mem_univ _⟩))
  have hE := reference_clamped_field hf (tpClamp T) (tpClamp_continuous T)
    (fun u => stop_padded hf (tpClamp_mem hf.T_pos.le u))
  have hEc : ContinuousOn (fun u => E f u (φ u b z).1) (Icc a b) := by
    apply (hE.comp_continuousOn (continuousOn_id.prodMk (hc z))).congr
    intro u hu
    change E f u (φ u b z).1 = E f (tpClamp T u) (φ u b z).1
    rw [tpClamp_of_mem ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩]
  have hAc : ContinuousOn A (Icc a b) := by
    have hFc : ContinuousOn (fun u => coreForce ε σ ((φ u b z).1-(φ u b z').1)) (Icc a b) :=
      (coreForce_bound hε hσ hσ1).1.comp_continuousOn ((hc z).sub (hc z'))
    exact ((show ContinuousOn (fun _ : ℝ => charge N) (Icc a b) from continuousOn_const).smul hFc).sub
      ((show ContinuousOn (fun _ : ℝ => ((N:ℝ)-1)⁻¹) (Icc a b) from continuousOn_const).smul hEc)
  have hρc : ContinuousOn ρ (Icc a b) := encounter_pair_rho_continuous hf hφ a b ε ha hb z z'
  have hρi : IntegrableOn (fun u=> (ρ u)⁻¹^2) (Icc a b) :=
    ((hρc.inv₀ fun u hu => (hr.trans_le (hmin u hu)).ne').pow 2).integrableOn_Icc
  have hIi : IntegrableOn (fun u=>‖StepRest.phaseWeight D t u (A u)‖) (Icc a b) :=
    (StepRest.phaseWeight_continuousOn D t _ _ hAc).norm.integrableOn_Icc
  have he : uIcc l t=Icc a b := by cases back <;> simp [l,t,uIcc_of_le hb.1,uIcc_comm]
  have ht' : t∈Icc a b := by cases back <;> simp [t,hb.1]
  have hsub : uIoc l t⊆Icc a b := by rw [← he];exact uIoc_subset_uIcc
  change ‖∫ u in l..t, StepRest.phaseWeight D t u (A u)‖≤_
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  refine (setIntegral_mono_set hIi (ae_of_all _ fun _=>norm_nonneg _) (ae_of_all _ fun _ h=>hsub h)).trans ?_
  have hI2 : IntegrableOn (fun u=>charge N*(ρ u)⁻¹^2+2*Cd*charge N) (Icc a b) :=
    (hρi.const_mul _).add integrableOn_const
  refine (setIntegral_mono_on hIi hI2 measurableSet_Icc fun u hu => ?_).trans ?_
  · exact (StepRest.phaseWeight_norm_le D t u hD ((abs_le.mpr ⟨by linarith [ht'.1,hu.2],by linarith [ht'.2,hu.1]⟩).trans hlen) _).trans (hA u hu)
  · rw [integral_add (hρi.const_mul _) integrableOn_const,integral_const_mul,setIntegral_const,
      Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hb.1),smul_eq_mul]
    have hd := encounter_pair_dwell hf hφ a b D ε r ha hb hlen hD hr hsmall z z' hmin
    have h1 := mul_le_mul_of_nonneg_left hd hq
    have h2 := mul_le_mul_of_nonneg_right hlen (show 0≤2*Cd*charge N by have := hf.C_pos;positivity)
    change _≤16*charge N/(r*max ‖z.2-z'.2‖ (r/D))+2*Cd*charge N*D
    calc
      _ ≤ charge N*(16/(r*max ‖z.2-z'.2‖ (r/D)))+D*(2*Cd*charge N) := by nlinarith only [h1,h2]
      _ = _ := by ring

end RepulsiveChaos.RestartRest
