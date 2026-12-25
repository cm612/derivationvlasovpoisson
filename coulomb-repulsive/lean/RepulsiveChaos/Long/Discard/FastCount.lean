module
public import RepulsiveChaos.Long.Discard.Cells
public import RepulsiveChaos.Stress.Pressure

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal

noncomputable def discardFastCount (H u r v : ℝ) : ℝ :=
  if r ≤ u ∧ H < v then 1 else 0

theorem discard_fastCount_integrable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (H u : ℝ) :
    IntegrableOn (pressurePairSum a (discardFastCount H u)) (Icc 0 s) := by
  refine pressure_pairSum_integrable p a ha s hs _ ?_ 1 (by norm_num) ?_
  · unfold discardFastCount
    have hf : Measurable (fun z : ℝ × ℝ => z.1) := measurable_fst
    have hv : Measurable (fun z : ℝ × ℝ => z.2) := measurable_snd
    exact measurable_const.ite ((measurableSet_le hf measurable_const).inter
      (measurableSet_lt measurable_const hv)) measurable_const
  · intro r v
    unfold discardFastCount
    split <;> norm_num

theorem discard_fastCount_bound {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (H0 u : ℝ) (hH0 : speedScale p H0) (hu : 0 < u)
    (K : ℝ) (hK : 0 ≤ K)
    (hShell : ∀ H, speedScale p H →
      (∫ t in Icc 0 s, pressurePairSum a (pressureFastShell H u) t) ≤ K*u) :
    (∫ t in Icc 0 s, pressurePairSum a (discardFastCount H0 u) t) ≤ 2*K*u/H0 := by
  have hHpos := speed_pos hH0
  obtain ⟨h,hheq,hH1,hH8⟩ := hH0
  obtain ⟨m,hm⟩ := pressure_dyadic_cap (2*(p.N:ℝ)^p.D/H0)
  let L := (Finset.range m).filter fun j => speedScale p (H0*(2:ℝ)^(j+1))
  let f (j : ℕ) (t : ℝ) := ((2:ℝ)^j)⁻¹ / H0 *
    pressurePairSum a (pressureFastShell (H0*(2:ℝ)^(j+1)) u) t
  have hfi (j : ℕ) : IntegrableOn (f j) (Icc 0 s) :=
    (pressure_fastShell_integrable p a ha s hs _ u (by positivity)).const_mul _
  have hsum : IntegrableOn (fun t => ∑ j ∈ L, f j t) (Icc 0 s) :=
    integrable_finsetSum L fun j _ => hfi j
  have hpoint : ∀ t ∈ Icc 0 s, pressurePairSum a (discardFastCount H0 u) t ≤ ∑ j ∈ L, f j t := by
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
    unfold discardFastCount
    split
    · rename_i hh
      have hcap := pressure_rel_speed_cap p a ha t htt i k
      obtain ⟨j,hj,h₁,h₂⟩ := pressure_dyadic_select m (‖relV a t i k‖/H0)
        (by rw [lt_div_iff₀ hHpos,one_mul]; exact hh.2)
        ((div_le_div_of_nonneg_right hcap hHpos.le).trans hm)
      rw [lt_div_iff₀ hHpos,mul_comm _ H0] at h₁
      rw [div_le_iff₀ hHpos,mul_comm _ H0] at h₂
      have hsel : speedScale p (H0 * (2:ℝ)^(j+1)) := by
        rw [hheq,← pow_add]
        have hs := pressure_selected_speedScale p ha.valid (h+j) _ (by rw [pow_add,← hheq]; exact h₁) hcap
        simpa [Nat.add_assoc] using hs
      have hjL : j ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,
        hsel⟩
      have hnon (l : ℕ) : 0 ≤ ((2:ℝ)^l)⁻¹ / H0 *
          pressureFastShell (H0*(2:ℝ)^(l+1)) u (relR a t i k) ‖relV a t i k‖ := by
        unfold pressureFastShell
        split <;> positivity
      refine le_trans ?_ (Finset.single_le_sum (fun l _ => hnon l) hjL)
      have hmid : H0*(2:ℝ)^(j+1)/2 = H0*2^j := by rw [pow_succ]; ring
      unfold pressureFastShell
      rw [if_pos ⟨hh.1, by rw [hmid]; exact h₁, h₂⟩]
      rw [show ((2:ℝ)^j)⁻¹ / H0 * ‖relV a t i k‖ =
        ‖relV a t i k‖ / (H0*(2:ℝ)^j) by field_simp]
      rw [le_div_iff₀ (by positivity),one_mul]
      exact h₁.le
    · exact Finset.sum_nonneg fun l _ => by unfold pressureFastShell; split <;> positivity
  have hmono := integral_mono_ae (discard_fastCount_integrable p a ha s hs H0 u) hsum (by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=s))] with t ht
    exact hpoint t ht)
  refine hmono.trans ?_
  rw [integral_finsetSum L (fun j _ => hfi j)]
  calc
    _ ≤ ∑ j ∈ L, ((2:ℝ)^j)⁻¹/H0*(K*u) := by
      apply Finset.sum_le_sum
      intro j hj
      unfold f
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hShell _ (Finset.mem_filter.mp hj).2) (by positivity)
    _ ≤ ∑ j ∈ Finset.range m, ((2:ℝ)^j)⁻¹/H0*(K*u) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
    _ ≤ _ := by
      simp_rw [div_mul_eq_mul_div]
      rw [← Finset.sum_div,← Finset.sum_mul]
      rw [mul_assoc 2 K u]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pressure_geo_sum m) (mul_nonneg hK hu.le)) hHpos.le


noncomputable def discardFastMu (H r v : ℝ) : ℝ := if H < v then stressMu r^2 else 0

theorem discard_fastMu_integrable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (H : ℝ) :
    IntegrableOn (pressurePairSum a (discardFastMu H)) (Icc 0 s) := by
  refine pressure_pairSum_integrable p a ha s hs _ ?_ 1 (by norm_num) ?_
  · unfold discardFastMu
    have hf : Measurable (fun z : ℝ × ℝ => z.1) := measurable_fst
    have hv : Measurable (fun z : ℝ × ℝ => z.2) := measurable_snd
    exact (stressMu_continuous.measurable.comp hf |>.pow_const 2).ite
      (measurableSet_lt measurable_const hv) measurable_const
  · intro r v
    unfold discardFastMu
    split
    · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [(stressMu_pos_le_one r).1, (stressMu_pos_le_one r).2]
    · norm_num

theorem discard_fastMu_bound {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T)
    (H : ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hCount : ∀ u > 0, (∫ t in Icc 0 s, pressurePairSum a (discardFastCount H u) t) ≤ K*u) :
    (∫ t in Icc 0 s, pressurePairSum a (discardFastMu H) t) ≤ 4*K := by
  obtain ⟨m,hm⟩ := pressure_dyadic_cap ((p.N:ℝ)^p.D)
  let f (j : ℕ) (t : ℝ) := (((2:ℝ)^j)⁻¹)^2 *
    pressurePairSum a (discardFastCount H ((2:ℝ)^(j+1))) t
  have hf (j : ℕ) : IntegrableOn (f j) (Icc 0 s) :=
    (discard_fastCount_integrable p a ha s hs H _).const_mul _
  have hsum : IntegrableOn (fun t => ∑ j ∈ Finset.range (m+1), f j t) (Icc 0 s) :=
    integrable_finsetSum _ fun j _ => hf j
  have hpoint : ∀ t ∈ Icc 0 s, pressurePairSum a (discardFastMu H) t ≤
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
          discardFastCount H ((2:ℝ)^(l+1)) (relR a t i k) ‖relV a t i k‖ := by
        unfold discardFastCount
        split <;> positivity
    unfold discardFastMu
    split
    · rename_i hv
      by_cases hr : relR a t i k ≤ 1
      · refine le_trans ?_ (Finset.single_le_sum (fun l _ => hnon l) (Finset.mem_range.mpr (Nat.zero_lt_succ m)))
        unfold discardFastCount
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
        unfold discardFastCount
        rw [if_pos ⟨h₂,hv⟩,mul_one]
        exact pow_le_pow_left₀ (stressMu_pos_le_one _).1.le (pressure_mu_dyadic _ j h₁) 2
    · exact Finset.sum_nonneg fun l _ => hnon l
  have hh := integral_mono_ae (discard_fastMu_integrable p a ha s hs H) hsum (by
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


/-- DB6: a physical high-speed count with the scaled-time factor cancelled. -/
theorem fastObs_time_integral (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ H s, speedScale p H → s ∈ Icc 0 p.T →
      (∫ u in Icc 0 (H * s), ∑ i, fastObsM a H u i) ≤ C * (stressJReal p a s) ^ 2 := by
  obtain ⟨C,hC,hline⟩ := stress_line_fast
  obtain ⟨_,_,N,hact⟩ := stress_action_bound D Delta sigma B hDelta hD hσ (by linarith) hB
  refine ⟨64*C,by positivity,N,?_⟩
  intro n p a hp hN ha H s hH hs
  have hHpos := speed_pos hH
  have hJ := (hact p a hp hN ha s hs).2.1
  let K := C*(stressJReal p a s)^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hCnt (u : ℝ) (hu : 0 < u) :
      (∫ t in Icc 0 s, pressurePairSum a (discardFastCount H u) t) ≤ (2*K/H)*u := by
    calc
      _ ≤ 2*K*u/H := discard_fastCount_bound p a ha s hs H u hH hu K hK
         (fun Q hQ => by
            have hh := (hline p a ha s hs hJ).2.1 Q hQ u hu
            unfold pressurePairSum pressureFastShell
            dsimp [K]
            convert hh using 1 <;> ring)
      _ = _ := by ring
  have hMu := discard_fastMu_bound p a ha s hs H (2*K/H) (by positivity) hCnt
  let g (r v : ℝ) := if H < v then (1+r)^(-3:ℝ) else 0
  have hPt (u : ℝ) : (∑ i, fastObsM a H u i) = 2*pressurePairSum a g (u/H) := by
    rw [← pressure_row_sum_eq_pairSum]
    apply Finset.sum_congr rfl
    intro i hi
    unfold fastObsM pressureRow
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [pressure_scaledW_norm a H u hHpos,lt_div_iff₀ hHpos,one_mul]
    simp only [scaledR,g]
    by_cases h : j = i
    · subst j
      simp
    · have h' : i ≠ j := Ne.symm h
      by_cases hv : H < ‖relV a (u/H) i j‖ <;> simp [h,h',hv]
  simp_rw [hPt]
  rw [integral_const_mul,pressure_integral_rescale H s hHpos hs.1]
  have hpt2 (t : ℝ) : pressurePairSum a g t ≤ 4*pressurePairSum a (discardFastMu H) t := by
    unfold pressurePairSum
    simp_rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    dsimp [g,discardFastMu]
    split_ifs with hv
    · let r := relR a t i j
      have hr : 0 ≤ r := norm_nonneg _
      change (1+r)^(-3:ℝ) ≤ 4*stressMu r^2
      have h1 : (1+r)^(-3:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      by_cases h2 : 2 ≤ r
      · rw [pressure_mu_large _ h2]
        have hc : (1+r)^(-3:ℝ) ≤ r^(-2:ℝ) := by
          calc
            _ ≤ (1+r)^(-2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
        rw [Real.rpow_neg hr,Real.rpow_two,← inv_pow] at hc
        nlinarith [sq_nonneg r⁻¹]
      · have hd : 1+smoothSwitch (r-1)*(r-1) ≤ 2 := by
          have hh := smoothSwitch_mem_Icc (r-1)
          by_cases h : r ≤ 1
          · nlinarith [mul_nonpos_of_nonneg_of_nonpos hh.1 (show r-1 ≤ 0 by linarith)]
          · nlinarith [mul_le_mul_of_nonneg_right hh.2 (show 0 ≤ r-1 by linarith)]
        have hm : (1/2:ℝ) ≤ stressMu r := by
          unfold stressMu
          simpa using inv_anti₀ (by linarith [stressMu_den_ge_one r] : 0 < 1+smoothSwitch (r-1)*(r-1)) hd
        nlinarith [sq_nonneg (stressMu r-1/2)]
    · simp
  have hnon (t : ℝ) : 0 ≤ pressurePairSum a g t := by
    unfold pressurePairSum
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    dsimp [g]
    split
    · exact Real.rpow_nonneg (by have hr : 0 ≤ relR a t i j := norm_nonneg _; linarith) _
    · exact le_rfl
  have hI := integral_mono_of_nonneg (ae_of_all _ hnon)
    ((discard_fastMu_integrable p a ha s hs H).const_mul 4) (ae_of_all _ hpt2)
  rw [integral_const_mul] at hI
  have hIR : (∫ t in Icc 0 s, pressurePairSum a g t) ≤ 4*(4*(2*K/H)) :=
    hI.trans (mul_le_mul_of_nonneg_left hMu (by norm_num))
  calc
    _ ≤ 2*(H*(4*(4*(2*K/H)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIR hHpos.le) (by norm_num)
    _ = _ := by dsimp [K]; field_simp; ring

end RepulsiveChaos
