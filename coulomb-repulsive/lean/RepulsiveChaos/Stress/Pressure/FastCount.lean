module
public import RepulsiveChaos.Stress.Pressure.Dyadic

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

/-- The finite cap is determined from the polynomial velocity bound, but does
not occur in the resulting constant. Invalid speed scales are discarded. -/
theorem pressure_fastCount_bound {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (u : ℝ) (hu : 0 < u)
    (K : ℝ) (hK : 0 ≤ K)
    (hShell : ∀ H, speedScale p H →
      (∫ t in Icc 0 s, pressurePairSum a (pressureFastShell H u) t) ≤ K*u) :
    (∫ t in Icc 0 s, pressurePairSum a (pressureFastCount u) t) ≤ 2*K*u := by
  obtain ⟨m,hm⟩ := pressure_dyadic_cap (2*(p.N:ℝ)^p.D)
  let L := (Finset.range m).filter fun j => speedScale p ((2:ℝ)^(j+1))
  let f (j : ℕ) (t : ℝ) := ((2:ℝ)^j)⁻¹ *
    pressurePairSum a (pressureFastShell ((2:ℝ)^(j+1)) u) t
  have hfi (j : ℕ) : IntegrableOn (f j) (Icc 0 s) :=
    (pressure_fastShell_integrable p a ha s hs _ u (by positivity)).const_mul _
  have hsum : IntegrableOn (fun t => ∑ j ∈ L, f j t) (Icc 0 s) :=
    integrable_finsetSum L fun j _ => hfi j
  have hpoint : ∀ t ∈ Icc 0 s, pressurePairSum a (pressureFastCount u) t ≤ ∑ j ∈ L, f j t := by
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
    unfold pressureFastCount
    split
    · rename_i hh
      have hcap := pressure_rel_speed_cap p a ha t htt i k
      obtain ⟨j,hj,h₁,h₂⟩ := pressure_dyadic_select m _ hh.2 (hcap.trans hm)
      have hjL : j ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,
        pressure_selected_speedScale p ha.valid j _ h₁ hcap⟩
      have hnon (l : ℕ) : 0 ≤ ((2:ℝ)^l)⁻¹ *
          pressureFastShell ((2:ℝ)^(l+1)) u (relR a t i k) ‖relV a t i k‖ := by
        unfold pressureFastShell
        split <;> positivity
      refine le_trans ?_ (Finset.single_le_sum (fun l _ => hnon l) hjL)
      have hmid : (2:ℝ)^(j+1)/2 = 2^j := by rw [pow_succ]; ring
      unfold pressureFastShell
      rw [if_pos ⟨hh.1, by rw [hmid]; exact h₁, h₂⟩]
      rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
      simpa using h₁.le
    · exact Finset.sum_nonneg fun l _ => by unfold pressureFastShell; split <;> positivity
  have hmono := integral_mono_ae (pressure_fastCount_integrable p a ha s hs u) hsum (by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=s))] with t ht
    exact hpoint t ht)
  refine hmono.trans ?_
  rw [integral_finsetSum L (fun j _ => hfi j)]
  calc
    _ ≤ ∑ j ∈ L, ((2:ℝ)^j)⁻¹*(K*u) := by
      apply Finset.sum_le_sum
      intro j hj
      unfold f
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hShell _ (Finset.mem_filter.mp hj).2) (by positivity)
    _ ≤ ∑ j ∈ Finset.range m, ((2:ℝ)^j)⁻¹*(K*u) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      calc
        _ ≤ 2*(K*u) := mul_le_mul_of_nonneg_right (pressure_geo_sum m) (mul_nonneg hK hu.le)
        _ = _ := by ring

theorem pressure_mu_large (r : ℝ) (hr : 2 ≤ r) : stressMu r = r⁻¹ := by
  unfold stressMu
  rw [smoothSwitch_eq_smoothTransition,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ r-1)]
  congr 1
  ring

theorem pressure_mu_dyadic (r : ℝ) (j : ℕ) (hr : (2:ℝ)^j < r) :
    stressMu r ≤ ((2:ℝ)^j)⁻¹ := by
  cases j with
  | zero => simpa using (stressMu_pos_le_one r).2
  | succ j =>
    have h₂ : (2:ℝ) ≤ 2^(j+1) := by
      rw [pow_succ]
      have h : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
      linarith
    rw [pressure_mu_large r (h₂.trans hr.le)]
    exact inv_anti₀ (by positivity) hr.le

noncomputable def pressureFastMu (r v : ℝ) : ℝ := if 1 < v then stressMu r^2 else 0

theorem pressure_fastMu_integrable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) :
    IntegrableOn (pressurePairSum a pressureFastMu) (Icc 0 s) := by
  refine pressure_pairSum_integrable p a ha s hs _ ?_ 1 (by norm_num) ?_
  · unfold pressureFastMu
    have hf : Measurable (fun z : ℝ × ℝ => z.1) := measurable_fst
    have hv : Measurable (fun z : ℝ × ℝ => z.2) := measurable_snd
    exact (stressMu_continuous.measurable.comp hf |>.pow_const 2).ite
      (measurableSet_lt measurable_const hv) measurable_const
  · intro r v
    unfold pressureFastMu
    split
    · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [(stressMu_pos_le_one r).1, (stressMu_pos_le_one r).2]
    · norm_num

theorem pressure_fastMu_bound {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T)
    (K : ℝ) (hK : 0 ≤ K)
    (hCount : ∀ u > 0, (∫ t in Icc 0 s, pressurePairSum a (pressureFastCount u) t) ≤ K*u) :
    (∫ t in Icc 0 s, pressurePairSum a pressureFastMu t) ≤ 4*K := by
  obtain ⟨m,hm⟩ := pressure_dyadic_cap ((p.N:ℝ)^p.D)
  let f (j : ℕ) (t : ℝ) := (((2:ℝ)^j)⁻¹)^2 *
    pressurePairSum a (pressureFastCount ((2:ℝ)^(j+1))) t
  have hf (j : ℕ) : IntegrableOn (f j) (Icc 0 s) :=
    (pressure_fastCount_integrable p a ha s hs _).const_mul _
  have hsum : IntegrableOn (fun t => ∑ j ∈ Finset.range (m+1), f j t) (Icc 0 s) :=
    integrable_finsetSum _ fun j _ => hf j
  have hpoint : ∀ t ∈ Icc 0 s, pressurePairSum a pressureFastMu t ≤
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
    have hnon (l : ℕ) : 0 ≤ (((2:ℝ)^l)⁻¹)^2 *
          pressureFastCount ((2:ℝ)^(l+1)) (relR a t i k) ‖relV a t i k‖ := by
        unfold pressureFastCount
        split <;> positivity
    unfold pressureFastMu
    split
    · rename_i hv
      by_cases hr : relR a t i k ≤ 1
      · refine le_trans ?_ (Finset.single_le_sum (fun l _ => hnon l) (Finset.mem_range.mpr (Nat.zero_lt_succ m)))
        unfold pressureFastCount
        rw [if_pos ⟨by norm_num; linarith, hv⟩]
        norm_num
        rw [abs_of_nonneg (stressMu_pos_le_one _).1.le]
        exact (stressMu_pos_le_one _).2
      · have hc := ha.polyBound t htt i k
        have hk : 0 ≤ (p.k:ℝ) := by positivity
        have hT := ha.valid.2.2.1
        have hn := norm_nonneg (a.v t i)
        have hr' : relR a t i k ≤ (2:ℝ)^m := le_trans (by linarith) hm
        obtain ⟨j,hj,h₁,h₂⟩ := pressure_dyadic_select m _ (lt_of_not_ge hr) hr'
        refine le_trans ?_ (Finset.single_le_sum (fun l _ => hnon l) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj)))
        unfold pressureFastCount
        rw [if_pos ⟨h₂,hv⟩,mul_one]
        exact pow_le_pow_left₀ (stressMu_pos_le_one _).1.le (pressure_mu_dyadic _ j h₁) 2
    · exact Finset.sum_nonneg fun l _ => hnon l
  have hh := integral_mono_ae (pressure_fastMu_integrable p a ha s hs) hsum (by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=s))] with t ht
    exact hpoint t ht)
  refine hh.trans ?_
  rw [integral_finsetSum _ (fun j _ => hf j)]
  calc
    _ ≤ ∑ j ∈ Finset.range (m+1), (((2:ℝ)^j)⁻¹)^2 * (K*2^(j+1)) := by
      apply Finset.sum_le_sum
      intro j hj
      unfold f
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hCount _ (by positivity)) (by positivity)
    _ = ∑ j ∈ Finset.range (m+1), ((2:ℝ)^j)⁻¹*(2*K) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_succ]
      have h0 : (2:ℝ)^j ≠ 0 := by positivity
      field_simp
      <;> ring
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      calc
        _ ≤ 2*(2*K) := mul_le_mul_of_nonneg_right (pressure_geo_sum _) (by positivity)
        _ = _ := by ring

end RepulsiveChaos
