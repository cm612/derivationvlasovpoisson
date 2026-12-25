module
public import RepulsiveChaos.Stress.Rest.Growing.TransitionInterval
public import RepulsiveChaos.Stress.Rest.Growing.TransitionFrozen
public import RepulsiveChaos.Stress.Rest.Growing.MemberSplit
public import RepulsiveChaos.Stress.Rest.TransitionAssembly

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal
open StressChord StressRest

def growingEmptyFrames : FrameTests 1 := ⟨∅,fun _ _ => 0⟩

def growingProj : CoordinateProj 1 :=
  ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩

theorem growingEmptyFrames_valid : growingEmptyFrames.Valid := by
  intro b hb
  simp [growingEmptyFrames] at hb

theorem growingEmpty_affine_zero {n : ℕ} (a : StressPaths n) (i j : Fin n) (e : ℝ × ℝ) :
    excursionAffine a growingProj 1 growingEmptyFrames i j e = 0 := by
  simp [excursionAffine,growingEmptyFrames]

/-- All shallow increments are paid for by the common density. -/
theorem scalarK_shallow_variation {n : ℕ} {p : StressParams} {Cs : ℝ}
    {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) (a : StressPaths n) (ha : StressData p a)
    {Cψ : ℝ} (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ) {i j : Fin n} (hij : i ≠ j)
    {ρ : ℝ} (hρ : ρ ∈ Icc (1/2:ℝ) 1) {e : ℝ × ℝ}
    (he : CompleteExcursion (fun t => relR a t i j) p.T ρ e)
    (hn : ¬DeepExcursion (fun t => relR a t i j) p.T ρ e) :
    |scalarK g a e.2 i j-scalarK g a e.1 i j| ≤
      ∫ t in Ioo e.1 e.2,growingTransitionDensity p a Cs Cψ i j t := by
  have hsub : Ioo e.1 e.2 ⊆ Icc 0 p.T := Ioo_subset_Icc_self.trans
    (Icc_subset_Icc he.1 he.2.2.1)
  have hD := (growingTransitionDensity_integrable a ha Cs Cψ hij).mono_set hsub
  obtain ⟨hAC,hd⟩ := scalarK_ac_deriv a ha g hg i j hij
  obtain ⟨_,hftc⟩ := ac_ftc_subinterval ha.valid.2.2.1 hAC hd
  rw [hftc _ _ he.1 he.2.1.le he.2.2.1,integral_Icc_eq_integral_Ioo,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hD ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs]
  exact scalarKDeriv_shallow_le a ha hg hCψ (hsub ht) hij (shallow_band hρ he hn ht)

set_option maxHeartbeats 2000000 in
/-- Pair version of G9, with the member interval transferred to the whole
physical level budget. Deep fast and retained excursions are disjoint. -/
theorem growing_transition_pair {n : ℕ} {p : StressParams} {Cs : ℝ}
    {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) (a : StressPaths n) (ha : StressData p a)
    {Cψ Cθ : ℝ} (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ)
    (hθ : ∀ r, 0 ≤ deriv stressTheta r ∧ deriv stressTheta r ≤ Cθ)
    {i j : Fin n} (hij : i ≠ j) {m : ℝ → Finset (Fin n)} (hm : GrowingList p m) :
    ENNReal.ofReal |∫ t in Icc 0 p.T,(growingPairSet m p.T i j).indicator
      (fun t => deriv stressTheta (relR a t i j)*inner ℝ (relN a t i j) (relV a t i j)*scalarK g a t i j) t| ≤
      ENNReal.ofReal (2*Cθ*Cs)+ENNReal.ofReal Cθ*
        (ENNReal.ofReal (∫ t in Icc 0 p.T,growingTransitionDensity p a Cs Cψ i j t)+
          ENNReal.ofReal (2*Cs)*(∫⁻ ρ in Icc (1/2:ℝ) 1,fastLevel a 1 p.T ρ i j)+
          ENNReal.ofReal (4*Cs)*(∫⁻ ρ in Icc (1/2:ℝ) 1,
            pairLevel a growingProj 1 p.T ρ growingEmptyFrames i j)) := by
  have hT := ha.valid.2.2.1
  have hTmem : p.T ∈ Icc 0 p.T := ⟨hT,le_rfl⟩
  have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le hT hg ⟨le_rfl,hT⟩ 0)
  have hCψ0 : 0 ≤ Cψ := le_trans (norm_nonneg _) (hCψ 0)
  let S := growingPairSet m p.T i j
  let K := fun t => scalarK g a t i j
  let D := growingTransitionDensity p a Cs Cψ i j
  let M := ∫ t in Icc 0 p.T,D t
  let μ := volume.restrict (Icc (1/2:ℝ) 1)
  let V := fun ρ => ENNReal.ofReal (2*Cs)*fastLevel a 1 p.T ρ i j +
    ENNReal.ofReal (4*Cs)*pairLevel a growingProj 1 p.T ρ growingEmptyFrames i j
  have hD := growingTransitionDensity_integrable a ha Cs Cψ hij
  have hD0 : ∀ t, 0 ≤ D t := growingTransitionDensity_nonneg a ha.valid hCs hCψ0 i j
  have hM : 0 ≤ M := integral_nonneg hD0
  have hH := pressure_speed_one p ha.valid
  have hFm := fastLevel_aemeasurable p a ha hH hTmem i j hij
  have hRm := pairBudget_aemeasurable p a ha hH hTmem growingProj growingEmptyFrames growingEmptyFrames_valid i j hij
  have hVm : AEMeasurable V μ := (aemeasurable_const.mul hFm).add (aemeasurable_const.mul hRm)
  by_cases hne : S.Nonempty
  · obtain ⟨hl,hsub,hcov⟩ := growingPairSet_structure hm i j hne
    let l := sInf S
    have hl' : l ∈ Icc 0 p.T := hl
    obtain ⟨r,hr,heq,hd,_⟩ := scaledR_c1_extension p a ha hH hTmem hij
    have he (t : ℝ) (ht : t ∈ Icc 0 p.T) : r t = relR a t i j := by
      simpa [scaledR] using heq t (by simpa using ht)
    have hdr (t : ℝ) (ht : t ∈ Icc 0 p.T) :
        deriv r t = inner ℝ (relN a t i j) (relV a t i j) := by
      simpa [scaledN,scaledW,scaledV,relV] using hd t (by simpa using ht)
    let W (ρ : ℝ) (e : ℝ × ℝ) : ℝ≥0∞ :=
      ENNReal.ofReal (2*Cs)*(if DeepExcursion (fun t => scaledR a 1 t i j) (1*p.T) ρ e ∧
        (1 < ‖scaledW a 1 e.1 i j‖ ∨ 1 < ‖scaledW a 1 e.2 i j‖) then 1 else 0) +
      ENNReal.ofReal (4*Cs)*(if retainedExcursion a 1 p.T ρ i j e then
        ENNReal.ofReal (excursionDirection a 1 i j e+excursionAffine a growingProj 1 growingEmptyFrames i j e) else 0)
    have hW (ρ : ℝ) : (∑' e, W ρ e) = V ρ := by
      unfold W V fastLevel pairLevel
      rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left]
    have hinc (ρ : ℝ) (hρ : ρ ∈ Icc (1/2:ℝ) 1) (e : ℝ × ℝ)
        (hc : CompleteExcursion r p.T ρ e) (_ : l ≤ e.1) :
        ENNReal.ofReal |K e.2-K e.1| ≤ ENNReal.ofReal (∫ t in Ioo e.1 e.2,D t)+W ρ e := by
      have hc' := (complete_congr_interval he e).1 hc
      have h1 : e.1 ∈ Icc 0 p.T := ⟨hc.1,hc.2.1.le.trans hc.2.2.1⟩
      have h2 : e.2 ∈ Icc 0 p.T := ⟨hc.1.trans hc.2.1.le,hc.2.2.1⟩
      by_cases hdeep : DeepExcursion (fun t => relR a t i j) p.T ρ e
      · have hd' : DeepExcursion (fun t => scaledR a 1 t i j) (1*p.T) ρ e := by
          simpa [scaledR] using hdeep
        by_cases hf : 1 < ‖scaledW a 1 e.1 i j‖ ∨ 1 < ‖scaledW a 1 e.2 i j‖
        · have hcap : |K e.2-K e.1| ≤ 2*Cs := by
            have hh := abs_sub_le (K e.2) 0 (K e.1)
            simp only [sub_zero,zero_sub,abs_neg] at hh
            exact hh.trans (by linarith [scalarK_abs_le hT hg a h1 i j, scalarK_abs_le hT hg a h2 i j])
          have hW' : ENNReal.ofReal (2*Cs) ≤ W ρ e := by
            unfold W
            simp only [hd',hf,and_self,if_true,mul_one]
            exact le_add_right le_rfl
          exact (ENNReal.ofReal_le_ofReal hcap).trans (hW'.trans (le_add_left le_rfl))
        · have hret : retainedExcursion a 1 p.T ρ i j e := by
            exact ⟨hd',le_of_not_gt (fun h => hf (Or.inl h)),le_of_not_gt (fun h => hf (Or.inr h))⟩
          have hb := scalarK_deep_variation hg a ha hCψ hij hρ.2 hc'
          have hdir0 : 0 ≤ excursionDirection a 1 i j e := Real.sqrt_nonneg _
          have hDint : 0 ≤ ∫ t in Ioo e.1 e.2,D t := integral_nonneg hD0
          refine (ENNReal.ofReal_le_ofReal hb).trans ?_
          rw [ENNReal.ofReal_add hDint (mul_nonneg (by positivity) hdir0),
            ENNReal.ofReal_mul (by positivity : 0 ≤ 4*Cs)]
          apply add_le_add le_rfl
          unfold W
          simp only [hret,if_true,growingEmpty_affine_zero,add_zero]
          exact le_add_left le_rfl
      · exact (ENNReal.ofReal_le_ofReal (scalarK_shallow_variation hg a ha hCψ hij hρ hc' hdeep)).trans
          (le_add_right le_rfl)
    have hlevel := suffix_level_abs_bound (l:=l) (I:=K) hT hr hD hD0 W hinc
    have hlevel' : ∀ᵐ ρ ∂μ,
        ENNReal.ofReal |∑' e : ℝ × ℝ, if CompleteExcursion r p.T ρ e ∧ l ≤ e.1 then K e.2-K e.1 else 0| ≤
          ENNReal.ofReal M+V ρ := hlevel.mono (fun ρ hh => by rw [hW] at hh; exact hh)
    have hb := suffix_integral_le hl' hr (scalarK_continuousOn a ha g hg hij)
      (fun t ht => scalarK_abs_le hT hg a ht i j) hθ hM V hVm hlevel'
    have hEq : (∫ t in Icc l p.T, deriv stressTheta (r t)*deriv r t*K t) =
        ∫ t in Icc l p.T,deriv stressTheta (relR a t i j)*inner ℝ (relN a t i j) (relV a t i j)*K t := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      have ht' : t ∈ Icc 0 p.T := ⟨hl'.1.trans ht.1,ht.2⟩
      change deriv stressTheta (r t)*deriv r t*K t = _
      rw [he t ht',hdr t ht']
    change ENNReal.ofReal |∫ t in Icc l p.T,deriv stressTheta (r t)*deriv r t*K t| ≤ _ at hb
    rw [hEq] at hb
    unfold V at hb
    have hfmeas : AEMeasurable (fun ρ => ENNReal.ofReal (2*Cs)*fastLevel a 1 p.T ρ i j) μ := aemeasurable_const.mul hFm
    rw [lintegral_add_left' hfmeas,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← add_assoc] at hb
    rw [indicator_setIntegral_eq (growingPairSet_measurable hm i j)
      (fun _ ht => ht.1) hsub hcov]
    exact hb
  · have hS : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    change ENNReal.ofReal |∫ t in Icc 0 p.T,S.indicator _ t| ≤ _
    rw [hS,Set.indicator_empty]
    simp

end RepulsiveChaos
