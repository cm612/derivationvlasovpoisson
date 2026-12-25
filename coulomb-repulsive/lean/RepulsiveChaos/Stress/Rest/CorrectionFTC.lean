module
public import RepulsiveChaos.Stress.Chord.CorrectionDeriv
public import RepulsiveChaos.Stress.Rest.Shallow

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal
open StressChord

/-- FTC on every subinterval of an absolutely continuous function with the given
a.e. derivative. -/
theorem ac_ftc_subinterval {f f' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hd : ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt f (f' t) t) :
    IntegrableOn f' (Icc 0 T) ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ T →
      f y - f x = ∫ t in Icc x y, f' t := by
  have hi := (ac_ftc hT hf hd).1
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hi, ?_⟩
  intro x y hx hxy hy
  have hsub : uIcc x y ⊆ uIcc 0 T := by
    rw [uIcc_of_le hxy,uIcc_of_le hT]
    exact Icc_subset_Icc hx hy
  have hd' : ∀ᵐ t, t ∈ Ioo x y → HasDerivAt f (f' t) t := by
    filter_upwards [hd] with t ht hmem
    exact ht ⟨hx.trans_lt hmem.1, hmem.2.trans_le hy⟩
  have he := (ac_ftc hxy (hf.mono hsub) hd').2
  rw [intervalIntegral.integral_of_le hxy,← integral_Icc_eq_integral_Ioc] at he
  exact he.symm

theorem correctionIntegrand_ftc {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) {H s : ℝ}
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (c : FrameTests d) (hc : c.Valid) (b : Frame)
    (hb : b ∈ c.frames) (i j : Fin n) (hij : i ≠ j) :
    IntegrableOn (fun τ => ciDeriv p a P H τ (c.test b) b i j) (Icc 0 (H * s)) ∧
      ∀ x y, 0 ≤ x → x ≤ y → y ≤ H * s →
        correctionIntegrand a P H y c b i j - correctionIntegrand a P H x c b i j =
          ∫ τ in Icc x y, ciDeriv p a P H τ (c.test b) b i j := by
  obtain ⟨hAC,hd⟩ := ci_ac_deriv p a ha P hH hs c hc hb hij
  exact ac_ftc_subinterval (mul_nonneg (speedScale_pos hH).le hs.1) hAC hd

theorem complete_congr_interval {r g : ℝ → ℝ} {T ρ : ℝ}
    (heq : ∀ τ ∈ Icc 0 T, g τ = r τ) (e : ℝ × ℝ) :
    CompleteExcursion g T ρ e ↔ CompleteExcursion r T ρ e := by
  constructor <;> intro h
  · obtain ⟨h0,hlt,hT,hl,hr,hi⟩ := h
    refine ⟨h0,hlt,hT,?_,?_,?_⟩
    · rwa [← heq e.1 ⟨h0,hlt.le.trans hT⟩]
    · rwa [← heq e.2 ⟨h0.trans hlt.le,hT⟩]
    · intro τ ht
      rw [← heq τ ⟨h0.trans ht.1.le,ht.2.le.trans hT⟩]
      exact hi τ ht
  · obtain ⟨h0,hlt,hT,hl,hr,hi⟩ := h
    refine ⟨h0,hlt,hT,?_,?_,?_⟩
    · rwa [heq e.1 ⟨h0,hlt.le.trans hT⟩]
    · rwa [heq e.2 ⟨h0.trans hlt.le,hT⟩]
    · intro τ ht
      rw [heq τ ⟨h0.trans ht.1.le,ht.2.le.trans hT⟩]
      exact hi τ ht

theorem shallow_part_le {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) {H s : ℝ}
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (c : FrameTests d) (hc : c.Valid)
    (i j : Fin n) (hij : i ≠ j) {Cθ : ℝ} (hθ : ∀ r, 0 ≤ deriv stressTheta r ∧ deriv stressTheta r ≤ Cθ) :
    |∫ ρ in Icc (1 / 2 : ℝ) 1, deriv stressTheta ρ *
        ∑' e : ℝ × ℝ, if CompleteExcursion (fun τ => scaledR a H τ i j) (H * s) ρ e ∧
            ¬ DeepExcursion (fun τ => scaledR a H τ i j) (H * s) ρ e then
          (ciSum a P H e.2 c i j - ciSum a P H e.1 c i j) else 0| ≤
      Cθ * ∫ τ in Icc 0 (H * s), (if 1 / 4 ≤ scaledR a H τ i j ∧ scaledR a H τ i j ≤ 1 then
        ∑ b ∈ c.frames, |ciDeriv p a P H τ (c.test b) b i j| else 0) := by
  obtain ⟨r,hr,heq,_,_⟩ := scaledR_c1_extension p a ha hH hs hij
  have ht := mul_nonneg (speedScale_pos hH).le hs.1
  let D₀ := fun τ => ∑ b ∈ c.frames, |ciDeriv p a P H τ (c.test b) b i j|
  let D := fun τ => if 1/4 ≤ r τ ∧ r τ ≤ 1 then D₀ τ else 0
  have hD₀ : IntegrableOn D₀ (Icc 0 (H*s)) :=
    integrable_finsetSum _ (fun b hb => (correctionIntegrand_ftc p a ha hH hs P c hc b hb i j hij).1.abs)
  have hD : IntegrableOn D (Icc 0 (H*s)) := by
    have hm : MeasurableSet {t | 1/4 ≤ r t ∧ r t ≤ 1} :=
      (measurableSet_le measurable_const hr.continuous.measurable).inter
        (measurableSet_le hr.continuous.measurable measurable_const)
    refine (hD₀.indicator hm).congr_fun (fun t _ => ?_) measurableSet_Icc
    by_cases h : 1/4 ≤ r t ∧ r t ≤ 1
    · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | 1/4 ≤ r t ∧ r t ≤ 1} from h)]
      exact (if_pos h).symm
    · rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | 1/4 ≤ r t ∧ r t ≤ 1} from h)]
      exact (if_neg h).symm
  have hD0 (t : ℝ) : 0 ≤ D t := by
    unfold D
    split
    · exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    · exact le_rfl
  have hinc : ∀ ρ ∈ Icc (1/2:ℝ) 1, ∀ e : ℝ × ℝ, CompleteExcursion r (H*s) ρ e →
      ¬DeepExcursion r (H*s) ρ e → |ciSum a P H e.2 c i j - ciSum a P H e.1 c i j| ≤
        ∫ t in Ioo e.1 e.2,D t := by
    intro ρ hρ e he hne
    have hsub : Icc e.1 e.2 ⊆ Icc 0 (H*s) :=
      Icc_subset_Icc he.1 he.2.2.1
    have hsub' : Ioo e.1 e.2 ⊆ Icc 0 (H*s) := Ioo_subset_Icc_self.trans hsub
    unfold ciSum
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ b ∈ c.frames, |correctionIntegrand a P H e.2 c b i j -
          correctionIntegrand a P H e.1 c b i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ c.frames, ∫ t in Ioo e.1 e.2, |ciDeriv p a P H t (c.test b) b i j| := by
        apply Finset.sum_le_sum
        intro b hb
        obtain ⟨hi,hftc⟩ := correctionIntegrand_ftc p a ha hH hs P c hc b hb i j hij
        rw [hftc e.1 e.2 he.1 he.2.1.le he.2.2.1, integral_Icc_eq_integral_Ioo, ← Real.norm_eq_abs]
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := volume.restrict (Ioo e.1 e.2)) (f := fun t => ciDeriv p a P H t (c.test b) b i j)
      _ = _ := by
        have hI (b : Frame) (hb : b ∈ c.frames) :
            IntegrableOn (fun t => |ciDeriv p a P H t (c.test b) b i j|) (Ioo e.1 e.2) :=
          by
            have hi : IntegrableOn (fun t => |ciDeriv p a P H t (c.test b) b i j|) (Icc 0 (H*s)) :=
              (correctionIntegrand_ftc p a ha hH hs P c hc b hb i j hij).1.abs
            exact hi.mono_set hsub'
        rw [← integral_finsetSum _ hI]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        have hb := shallow_band hρ he hne ht
        change D₀ t = D t
        exact (if_pos hb).symm
  have h := generic_shallow_part_le (I := fun t => ciSum a P H t c i j) ht hr hD hD0 hθ hinc
  -- Transfer back from the C¹ radius extension.
  have hL : (∫ ρ in Icc (1 / 2 : ℝ) 1, deriv stressTheta ρ *
       ∑' e : ℝ × ℝ, if CompleteExcursion r (H * s) ρ e ∧
           ¬ DeepExcursion r (H * s) ρ e then
         (ciSum a P H e.2 c i j - ciSum a P H e.1 c i j) else 0) =
      ∫ ρ in Icc (1 / 2 : ℝ) 1, deriv stressTheta ρ *
       ∑' e : ℝ × ℝ, if CompleteExcursion (fun τ => scaledR a H τ i j) (H * s) ρ e ∧
           ¬ DeepExcursion (fun τ => scaledR a H τ i j) (H * s) ρ e then
         (ciSum a P H e.2 c i j - ciSum a P H e.1 c i j) else 0 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro ρ hρ
    apply congrArg (fun z : ℝ => deriv stressTheta ρ*z)
    apply tsum_congr
    intro e
    rw [complete_congr_interval heq e,deep_congr_interval heq e]
  have hR : (∫ τ in Icc 0 (H*s), D τ) =
      ∫ τ in Icc 0 (H*s), (if 1/4 ≤ scaledR a H τ i j ∧ scaledR a H τ i j ≤ 1 then D₀ τ else 0) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro τ hτ
    unfold D
    rw [heq τ hτ]
  rw [hL,hR] at h
  exact h

end RepulsiveChaos.StressRest
