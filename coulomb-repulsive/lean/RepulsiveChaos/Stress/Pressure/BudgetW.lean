module
public import RepulsiveChaos.Stress.Pressure.BudgetScalars

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

noncomputable def pressureWeightedClose (u : ℝ) (g : ℝ → ℝ) (r v : ℝ) : ℝ :=
  if r ≤ u then g v else 0

theorem pressure_weightedClose_integrable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (u : ℝ)
    (g : ℝ → ℝ) (hg : Measurable g) (A : ℝ) (hA : 0 ≤ A) (hgb : ∀ v, ‖g v‖ ≤ A) :
    IntegrableOn (pressurePairSum a (pressureWeightedClose u g)) (Icc 0 s) := by
  refine pressure_pairSum_integrable p a ha s hs _ ?_ A hA ?_
  · exact (hg.comp measurable_snd).ite
      (measurableSet_le (measurable_fst : Measurable (fun z : ℝ × ℝ => z.1)) measurable_const) measurable_const
  · intro r v
    unfold pressureWeightedClose
    split
    · exact hgb v
    · simpa

noncomputable def pressureForceWeighted (p : StressParams) (g : ℝ → ℝ) (r v : ℝ) : ℝ :=
  dimForce p (max 0 r)*g v

theorem pressure_forceWeighted_integrable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T)
    (g : ℝ → ℝ) (hg : Measurable g) (A : ℝ) (hA : 0 ≤ A) (hgb : ∀ v, ‖g v‖ ≤ A) :
    IntegrableOn (pressurePairSum a (pressureForceWeighted p g)) (Icc 0 s) := by
  have hl := ha.valid.2.2.2.2.2.2.2.1
  refine pressure_pairSum_integrable p a ha s hs _ ?_ (ProfileFamily.Cg*p.lam*A) (mul_nonneg (mul_nonneg (zero_le_one.trans ProfileFamily.one_le) hl.le) hA) ?_
  · have hf : Measurable (fun z : ℝ × ℝ => max 0 z.1) := measurable_const.max measurable_fst
    unfold pressureForceWeighted
    exact ((dimForce_clamp_measurable p).comp measurable_fst).mul (hg.comp measurable_snd)
  · intro r v
    have hn := pressure_dimForce_nonneg p ha.valid (max 0 r) (le_max_left _ _)
    unfold pressureForceWeighted
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hn]
    exact mul_le_mul (pressure_dimForce_le_lam p ha.valid _ (le_max_left _ _)) (hgb v)
      (norm_nonneg _) (mul_nonneg (zero_le_one.trans ProfileFamily.one_le) hl.le)

/-- The same finite geometric radius sum works with a bounded nonnegative
weight depending on speed; no lower cutoff on separation is needed. -/
theorem pressure_forceWeighted_bound {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T)
    (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ v, 0 ≤ g v)
    (A : ℝ) (hA : 0 ≤ A) (hgb : ∀ v, ‖g v‖ ≤ A)
    (K : ℝ) (hK : 0 ≤ K)
    (hClose : ∀ u > 0, (∫ t in Icc 0 s, pressurePairSum a (pressureWeightedClose u g) t) ≤ K*u) :
    (∫ t in Icc 0 s, pressurePairSum a (pressureForceWeighted p g) t) ≤ 4*(ProfileFamily.Cg*p.lam)*K := by
  obtain ⟨m,hm⟩ := pressure_dyadic_cap ((p.N:ℝ)^p.D)
  have hL := ha.valid.2.2.2.2.2.2.2.1
  let f (j : ℕ) (t : ℝ) := ((ProfileFamily.Cg*p.lam)*(((2:ℝ)^j)⁻¹)^2) *
    pressurePairSum a (pressureWeightedClose ((2:ℝ)^(j+1)) g) t
  have hf (j : ℕ) : IntegrableOn (f j) (Icc 0 s) :=
    (pressure_weightedClose_integrable p a ha s hs _ g hg A hA hgb).const_mul _
  have hsum : IntegrableOn (fun t => ∑ j ∈ Finset.range (m+1), f j t) (Icc 0 s) :=
    integrable_finsetSum _ fun j _ => hf j
  have hpoint : ∀ t ∈ Icc 0 s, pressurePairSum a (pressureForceWeighted p g) t ≤
      ∑ j ∈ Finset.range (m+1), f j t := by
    intro t ht
    have htt : t ∈ Icc 0 p.T := ⟨ht.1,ht.2.trans hs.2⟩
    unfold f pressurePairSum
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro k _
    have hr0 : 0 ≤ relR a t i k := norm_nonneg _
    have hnon (l : ℕ) : 0 ≤ ((ProfileFamily.Cg*p.lam)*(((2:ℝ)^l)⁻¹)^2) *
          pressureWeightedClose ((2:ℝ)^(l+1)) g (relR a t i k) ‖relV a t i k‖ := by
        unfold pressureWeightedClose
        have hgpos := hg0 ‖relV a t i k‖
        have hCl : 0 ≤ (ProfileFamily.Cg*p.lam)*(((2:ℝ)^l)⁻¹)^2 :=
          mul_nonneg (mul_nonneg (zero_le_one.trans ProfileFamily.one_le) hL.le) (sq_nonneg _)
        split
        · exact mul_nonneg hCl hgpos
        · simp
    unfold pressureForceWeighted
    rw [max_eq_right hr0]
    by_cases hr : relR a t i k ≤ 1
    · refine le_trans ?_ (Finset.single_le_sum (fun l _ => hnon l) (Finset.mem_range.mpr (Nat.zero_lt_succ m)))
      unfold pressureWeightedClose
      rw [if_pos (by norm_num; linarith)]
      norm_num
      exact mul_le_mul_of_nonneg_right (pressure_dimForce_le_lam p ha.valid _ hr0) (hg0 _)
    · have hc := ha.polyBound t htt i k
      have hk : 0 ≤ (p.k:ℝ) := by positivity
      have hT := ha.valid.2.2.1
      have hn := norm_nonneg (a.v t i)
      have hr' : relR a t i k ≤ (2:ℝ)^m := le_trans (by linarith) hm
      obtain ⟨j,hj,h₁,h₂⟩ := pressure_dyadic_select m _ (lt_of_not_ge hr) hr'
      refine le_trans ?_ (Finset.single_le_sum (fun l _ => hnon l) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj)))
      unfold pressureWeightedClose
      rw [if_pos h₂]
      exact mul_le_mul_of_nonneg_right (pressure_dimForce_dyadic p ha.valid _ j h₁) (hg0 _)
  have hh := integral_mono_ae (pressure_forceWeighted_integrable p a ha s hs g hg A hA hgb) hsum (by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=s))] with t ht
    exact hpoint t ht)
  refine hh.trans ?_
  rw [integral_finsetSum _ (fun j _ => hf j)]
  calc
    _ ≤ ∑ j ∈ Finset.range (m+1), ((ProfileFamily.Cg*p.lam)*(((2:ℝ)^j)⁻¹)^2) * (K*2^(j+1)) := by
      apply Finset.sum_le_sum
      intro j hj
      unfold f
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hClose _ (by positivity))
        (mul_nonneg (mul_nonneg (zero_le_one.trans ProfileFamily.one_le) hL.le) (sq_nonneg _))
    _ = ∑ j ∈ Finset.range (m+1), ((2:ℝ)^j)⁻¹*(2*(ProfileFamily.Cg*p.lam)*K) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_succ]
      have h0 : (2:ℝ)^j ≠ 0 := by positivity
      field_simp
      <;> ring
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      calc
        _ ≤ 2*(2*(ProfileFamily.Cg*p.lam)*K) := mul_le_mul_of_nonneg_right (pressure_geo_sum _)
          (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (zero_le_one.trans ProfileFamily.one_le) hL.le)) hK)
        _ = _ := by ring

noncomputable def pressureSlowSpeed (v : ℝ) : ℝ :=
  if 0 ≤ v ∧ v ≤ 1 then v^2 else 0

noncomputable def pressureFastSpeed (H v : ℝ) : ℝ :=
  if H/2 < v ∧ v ≤ H then v else 0

theorem pressure_slowSpeed_facts :
    Measurable pressureSlowSpeed ∧ (∀ v, 0 ≤ pressureSlowSpeed v) ∧
      ∀ v, ‖pressureSlowSpeed v‖ ≤ 1 := by
  refine ⟨?_,?_,?_⟩
  · exact (measurable_id.pow_const 2).ite
      ((measurableSet_le measurable_const measurable_id).inter (measurableSet_le measurable_id measurable_const))
      measurable_const
  · intro v
    unfold pressureSlowSpeed
    split <;> positivity
  · intro v
    unfold pressureSlowSpeed
    split
    · rename_i h
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [h.1,h.2]
    · norm_num

theorem pressure_fastSpeed_facts (H : ℝ) (hH : 0 ≤ H) :
    Measurable (pressureFastSpeed H) ∧ (∀ v, 0 ≤ pressureFastSpeed H v) ∧
      ∀ v, ‖pressureFastSpeed H v‖ ≤ H := by
  refine ⟨?_,?_,?_⟩
  · exact measurable_id.ite
      ((measurableSet_lt measurable_const measurable_id).inter (measurableSet_le measurable_id measurable_const))
      measurable_const
  · intro v
    unfold pressureFastSpeed
    split
    · rename_i h
      linarith [h.1]
    · norm_num
  · intro v
    unfold pressureFastSpeed
    split
    · rename_i h
      rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [h.1])]
      exact h.2
    · simpa

theorem pressure_slowWeighted_bound {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (K : ℝ) (hK : 0 ≤ K)
    (hSlow : ∀ u > 0,
      (∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i,
        if relR a t i j ≤ u ∧ ‖relV a t i j‖ ≤ 1 then ‖relV a t i j‖^2 else 0) ≤ K*u) :
    (∫ t in Icc 0 s, pressurePairSum a (pressureForceWeighted p pressureSlowSpeed) t) ≤ 4*(ProfileFamily.Cg*p.lam)*K := by
  apply pressure_forceWeighted_bound p a ha s hs _ pressure_slowSpeed_facts.1
    pressure_slowSpeed_facts.2.1 1 (by norm_num) pressure_slowSpeed_facts.2.2 K hK
  intro u hu
  have he (t : ℝ) : pressurePairSum a (pressureWeightedClose u pressureSlowSpeed) t =
      ∑ i, ∑ j ∈ Finset.Ioi i, if relR a t i j ≤ u ∧ ‖relV a t i j‖ ≤ 1 then ‖relV a t i j‖^2 else 0 := by
    unfold pressurePairSum pressureWeightedClose pressureSlowSpeed
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hr : relR a t i j ≤ u <;> simp [hr,norm_nonneg]
  simpa only [he] using hSlow u hu

theorem pressure_fastWeighted_bound {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (H : ℝ) (hH : speedScale p H)
    (K : ℝ) (hK : 0 ≤ K)
    (hFast : ∀ u > 0,
      (∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i,
        if relR a t i j ≤ u ∧ H/2 < ‖relV a t i j‖ ∧ ‖relV a t i j‖ ≤ H
          then ‖relV a t i j‖ else 0) ≤ K*u) :
    (∫ t in Icc 0 s, pressurePairSum a (pressureForceWeighted p (pressureFastSpeed H)) t) ≤ 4*(ProfileFamily.Cg*p.lam)*K := by
  have hH0 : 0 ≤ H := zero_le_one.trans hH.choose_spec.2.1
  have hg := pressure_fastSpeed_facts H hH0
  apply pressure_forceWeighted_bound p a ha s hs _ hg.1 hg.2.1 H hH0 hg.2.2 K hK
  intro u hu
  have he (t : ℝ) : pressurePairSum a (pressureWeightedClose u (pressureFastSpeed H)) t =
      ∑ i, ∑ j ∈ Finset.Ioi i, if relR a t i j ≤ u ∧ H/2 < ‖relV a t i j‖ ∧ ‖relV a t i j‖ ≤ H
        then ‖relV a t i j‖ else 0 := by
    unfold pressurePairSum pressureWeightedClose pressureFastSpeed
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hr : relR a t i j ≤ u <;> simp [hr]
  simpa only [he] using hFast u hu

theorem pressure_budgetW_of_line {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (K : ℝ) (hK : 0 ≤ K)
    (hSlow : ∀ u > 0,
      (∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i,
        if relR a t i j ≤ u ∧ ‖relV a t i j‖ ≤ 1 then ‖relV a t i j‖^2 else 0) ≤ K*u)
    (hFast : ∀ H, speedScale p H → ∀ u > 0,
      (∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i,
        if relR a t i j ≤ u ∧ H/2 < ‖relV a t i j‖ ∧ ‖relV a t i j‖ ≤ H
          then ‖relV a t i j‖ else 0) ≤ K*u) :
    budgetW p a s ≤ 4*(4+2*p.D)*logScale p.N*(ProfileFamily.Cg*p.lam)*K := by
  obtain ⟨m,hm,hm'⟩ := pressure_dyadic_logCap p ha.valid
  have hL := ha.valid.2.2.2.2.2.2.2.1
  have hCl : 0 ≤ ProfileFamily.Cg*p.lam := mul_nonneg (zero_le_one.trans ProfileFamily.one_le) hL.le
  let L := (Finset.range m).filter fun j => speedScale p ((2:ℝ)^(j+1))
  let f (j : ℕ) (t : ℝ) := pressurePairSum a (pressureForceWeighted p (pressureFastSpeed ((2:ℝ)^(j+1)))) t
  let f₀ (t : ℝ) := pressurePairSum a (pressureForceWeighted p pressureSlowSpeed) t
  have hi₀ : IntegrableOn f₀ (Icc 0 s) :=
    pressure_forceWeighted_integrable p a ha s hs _ pressure_slowSpeed_facts.1 1 (by norm_num) pressure_slowSpeed_facts.2.2
  have hi (j : ℕ) : IntegrableOn (f j) (Icc 0 s) := by
    have hg := pressure_fastSpeed_facts ((2:ℝ)^(j+1)) (by positivity)
    exact pressure_forceWeighted_integrable p a ha s hs _ hg.1 _ (by positivity) hg.2.2
  have hsum : IntegrableOn (fun t => f₀ t + ∑ j ∈ L, f j t) (Icc 0 s) :=
    hi₀.add (integrable_finsetSum _ fun j _ => hi j)
  have hpoint : ∀ t ∈ Icc 0 s, (∑ i, ∑ j ∈ Finset.Ioi i,
      dimForce p (relR a t i j)*‖relV a t i j‖*min 1 ‖relV a t i j‖) ≤ f₀ t + ∑ j ∈ L, f j t := by
    intro t ht
    have htt : t ∈ Icc 0 p.T := ⟨ht.1,ht.2.trans hs.2⟩
    unfold f₀ f pressurePairSum
    rw [Finset.sum_comm (s:=L)]
    simp_rw [Finset.sum_comm (s:=L)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    have hr : 0 ≤ relR a t i k := norm_nonneg _
    have hv : 0 ≤ ‖relV a t i k‖ := norm_nonneg _
    have hF := pressure_dimForce_nonneg p ha.valid _ hr
    unfold pressureForceWeighted
    rw [max_eq_right hr]
    have hnon (j : ℕ) : 0 ≤ dimForce p (relR a t i k)*pressureFastSpeed ((2:ℝ)^(j+1)) ‖relV a t i k‖ :=
      mul_nonneg hF ((pressure_fastSpeed_facts _ (by positivity)).2.1 _)
    by_cases hslow : ‖relV a t i k‖ ≤ 1
    · unfold pressureSlowSpeed
      rw [if_pos ⟨hv,hslow⟩,min_eq_right hslow]
      have hh : 0 ≤ ∑ j ∈ L, dimForce p (relR a t i k) * pressureFastSpeed ((2:ℝ)^(j+1)) ‖relV a t i k‖ :=
        Finset.sum_nonneg fun j _ => hnon j
      nlinarith
    · have hcap := pressure_rel_speed_cap p a ha t htt i k
      obtain ⟨j,hj,h₁,h₂⟩ := pressure_dyadic_select m _ (lt_of_not_ge hslow) (hcap.trans hm)
      have hjL : j ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,
        pressure_selected_speedScale p ha.valid j _ h₁ hcap⟩
      have hmid : (2:ℝ)^(j+1)/2 = 2^j := by rw [pow_succ]; ring
      have hh := Finset.single_le_sum (fun j _ => hnon j) hjL
      rw [pressureFastSpeed,if_pos ⟨by rw [hmid]; exact h₁,h₂⟩] at hh
      rw [min_eq_left (le_of_not_ge hslow),mul_one]
      unfold pressureSlowSpeed
      rw [if_neg (fun h => hslow h.2),mul_zero,zero_add]
      exact hh
  have h0 : ∀ t : ℝ, 0 ≤ ∑ i, ∑ j ∈ Finset.Ioi i,
      dimForce p (relR a t i j)*‖relV a t i j‖*min 1 ‖relV a t i j‖ := by
    intro t
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (pressure_dimForce_nonneg p ha.valid _ (norm_nonneg _)) (norm_nonneg _))
        (le_min (by norm_num) (norm_nonneg _))
  have hmono := integral_mono_of_nonneg (μ:=volume.restrict (Icc 0 s))
    (Filter.Eventually.of_forall h0) hsum (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=s))] with t ht
      exact hpoint t ht)
  unfold budgetW
  refine hmono.trans ?_
  rw [integral_add hi₀ (integrable_finsetSum _ fun j _ => hi j),integral_finsetSum L (fun j _ => hi j)]
  have hsumB : (∑ j ∈ L, ∫ t in Icc 0 s, f j t) ≤ (m:ℝ)*(4*(ProfileFamily.Cg*p.lam)*K) := by
    calc
      _ ≤ ∑ j ∈ L, 4*(ProfileFamily.Cg*p.lam)*K := Finset.sum_le_sum fun j hj =>
        pressure_fastWeighted_bound p a ha s hs _ (Finset.mem_filter.mp hj).2 K hK (hFast _ (Finset.mem_filter.mp hj).2)
      _ ≤ ∑ j ∈ Finset.range m, 4*(ProfileFamily.Cg*p.lam)*K :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; exact mul_nonneg (mul_nonneg (by norm_num) hCl) hK)
      _ = _ := by simp
  have hslow := pressure_slowWeighted_bound p a ha s hs K hK hSlow
  have hlog := pressure_logScale_one_le p ha.valid
  have hh : 1+(m:ℝ) ≤ (4+2*p.D)*logScale p.N := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hh (show 0 ≤ 4*(ProfileFamily.Cg*p.lam)*K from mul_nonneg (mul_nonneg (by norm_num) hCl) hK)
  dsimp [f₀]
  linarith

end RepulsiveChaos
