module
public import RepulsiveChaos.Restart.Pure.Intervals
public import RepulsiveChaos.Restart.Pure.Canon
public import RepulsiveChaos.Restart.Rest.Step.CoefficientError

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical

/-- Uniform number of intervals O(D⁻¹), and a polynomial number of
prescribed steps and endpoints for a polynomial mesh of final times. -/
theorem short_mesh (tuning : StepTuning) (ht : tuning.Valid) (T : ℝ) :
    ∃ M : ℝ,0<M ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N →
    ∀ meshPower : ℕ,∀ mesh : Finset ℝ,mesh.card≤N^meshPower →
      (∀ t∈mesh,t∈Icc 0 T) →
      let steps := mesh.biUnion (fun t=>(shortIntervals tuning N t).toFinset)
      let times := insert 0 (mesh∪steps.image Prod.fst∪steps.image Prod.snd)
      steps.card≤N^(meshPower+1) ∧ times.card≤N^(meshPower+2) ∧
      (∀ ab∈steps,ab.1∈Icc 0 T ∧ ab.2∈Icc ab.1 T ∧ ab.2-ab.1≤stepLength tuning N) ∧
      (0≤T→∀ t∈times,t∈Icc 0 T) ∧
      (∀ t∈mesh,((shortIntervals tuning N t).length:ℝ)≤M/spacingD N ∧
        ∀ ab∈shortIntervals tuning N t, ab∈steps ∧ ab.1∈times ∧ ab.2∈times) := by
  let M := |T|/(tuning.c₁*tuning.c₀)+1
  have hM : 0<M := by unfold M;have := ht.1;have := ht.2.2.1;positivity
  obtain ⟨N₀,hN₀⟩ := polylog_le_rpow (2/3) M (by norm_num) 0 hM.le
  refine ⟨M,hM,max N₀ 4,?_⟩
  intro N hN hN2 meshPower mesh hmesh htimes steps times
  let D := spacingD N
  have hD : 0<D := spacingD_pos (by omega)
  have hD1 : D≤1 := spacingD_le_one N (by omega)
  have hℓ : stepLength tuning N=tuning.c₁*tuning.c₀*D := by unfold stepLength stepSide D;ring
  have hden : 0<tuning.c₁*tuning.c₀ := mul_pos ht.2.2.1 ht.1
  have hlength (t : ℝ) (ht' : t∈mesh) : ((shortIntervals tuning N t).length:ℝ)≤M/D := by
    have ht0 := (htimes t ht').1
    refine (shortIntervals_facts tuning ht N (by omega) t ht0).2.1.trans ?_
    rw [hℓ]
    have he : t/(tuning.c₁*tuning.c₀*D)+1=(t/(tuning.c₁*tuning.c₀)+D)/D := by field_simp [hden.ne',hD.ne']
    rw [he]
    apply div_le_div_of_nonneg_right _ hD.le
    unfold M
    exact add_le_add (div_le_div_of_nonneg_right ((htimes t ht').2.trans (le_abs_self T)) hden.le) hD1
  have hlenN (t : ℝ) (ht' : t∈mesh) : (shortIntervals tuning N t).length≤N := by
    have h := hN₀ N (by omega)
    simp only [pow_zero,mul_one] at h
    have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have he : ((N:ℝ)^(2/3:ℝ))/D=N := by
      unfold D spacingD
      rw [← Real.rpow_sub hn,show (2/3:ℝ)-(-1/3)=1 by norm_num,Real.rpow_one]
    exact_mod_cast (hlength t ht').trans ((div_le_div_of_nonneg_right h hD.le).trans_eq he)
  have hsteps : steps.card≤N^(meshPower+1) := by
    have hc : steps.card≤∑ t∈mesh,((shortIntervals tuning N t).toFinset).card := Finset.card_biUnion_le
    have hc' : (∑ t∈mesh,((shortIntervals tuning N t).toFinset).card)≤∑ _t∈mesh,N :=
      Finset.sum_le_sum fun t ht=>(List.toFinset_card_le (l:=shortIntervals tuning N t)).trans (hlenN t ht)
    rw [Finset.sum_const,nsmul_eq_mul] at hc'
    exact (hc.trans hc').trans ((Nat.mul_le_mul_right N hmesh).trans_eq (pow_succ N meshPower).symm)
  have hTimes : times.card≤N^(meshPower+2) := by
    have h1 := Finset.card_insert_le 0 (mesh∪steps.image Prod.fst∪steps.image Prod.snd)
    have h2 := Finset.card_union_le (mesh∪steps.image Prod.fst) (steps.image Prod.snd)
    have h3 := Finset.card_union_le mesh (steps.image Prod.fst)
    have h4 : (steps.image Prod.fst).card≤steps.card := Finset.card_image_le
    have h5 : (steps.image Prod.snd).card≤steps.card := Finset.card_image_le
    have h6 : N^meshPower≤N^(meshPower+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h7 : 1≤N^(meshPower+1) := Nat.one_le_pow _ _ (by omega)
    have hh : times.card≤4*N^(meshPower+1) := by change times.card≤_ at *;omega
    exact hh.trans ((Nat.mul_le_mul_right _ (show 4≤N by omega)).trans_eq (by rw [pow_succ];exact Nat.mul_comm _ _))
  have hStepValid (ab : ℝ × ℝ) (hab : ab∈steps) :
      ab.1∈Icc 0 T ∧ ab.2∈Icc ab.1 T ∧ ab.2-ab.1≤stepLength tuning N := by
    obtain ⟨t,ht',hab'⟩ := Finset.mem_biUnion.mp hab
    have hh := (shortIntervals_facts tuning ht N (by omega) t (htimes t ht').1).1 ab (List.mem_toFinset.mp hab')
    exact ⟨⟨hh.1,hh.2.1.trans (hh.2.2.1.trans (htimes t ht').2)⟩,⟨hh.2.1,hh.2.2.1.trans (htimes t ht').2⟩,hh.2.2.2⟩
  refine ⟨hsteps,hTimes,hStepValid,?_,?_⟩
  · intro hT t h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact ⟨le_rfl,hT⟩
    rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_union.mp h with h|h
      · exact htimes t h
      · obtain ⟨ab,hab,rfl⟩ := Finset.mem_image.mp h
        exact (hStepValid ab hab).1
    · obtain ⟨ab,hab,rfl⟩ := Finset.mem_image.mp h
      exact ⟨(hStepValid ab hab).1.1.trans (hStepValid ab hab).2.1.1,(hStepValid ab hab).2.1.2⟩
  · intro t ht'
    refine ⟨hlength t ht',?_⟩
    intro ab hab
    have hs : ab∈steps := Finset.mem_biUnion.mpr ⟨t,ht',List.mem_toFinset.mpr hab⟩
    exact ⟨hs,Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ab,hs,rfl⟩))),
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ab,hs,rfl⟩))⟩

/-- Integral along the deterministic min-grid, by the checked telescoping
identity on the indefinite integral. -/
theorem shortIntervals_integral_sum (tuning : StepTuning) (ht : tuning.Valid) (N : ℕ) (hN : 1≤N)
    (t : ℝ) (ht₀ : 0≤t) (F : ℝ→ℝ) (hi : IntegrableOn F (Icc 0 t)) :
    (∫ u in Icc 0 t,F u)=((shortIntervals tuning N t).map (fun ab=>∫ u in Icc ab.1 ab.2,F u)).sum := by
  let P := fun v : ℝ=>∫ u in 0..v,F u
  have hI (v : ℝ) (hv : v∈Icc 0 t) : IntervalIntegrable F volume 0 v := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le hv.1]
    exact hi.mono_set (Icc_subset_Icc_right hv.2)
  have he (ab : ℝ × ℝ) (hab : ab∈shortIntervals tuning N t) : (∫ u in Icc ab.1 ab.2,F u)=P ab.2-P ab.1 := by
    have h := (shortIntervals_facts tuning ht N hN t ht₀).1 ab hab
    have h1 := hI ab.1 ⟨h.1,h.2.1.trans h.2.2.1⟩
    have h2 := hI ab.2 ⟨h.1.trans h.2.1,h.2.2.1⟩
    have hh := intervalIntegral.integral_add_adjacent_intervals h1 (h1.symm.trans h2)
    rw [intervalIntegral.integral_of_le h.2.1,← integral_Icc_eq_integral_Ioc] at hh
    unfold P
    linarith
  rw [List.map_congr_left he,(shortIntervals_facts tuning ht N hN t ht₀).2.2 P]
  unfold P
  rw [intervalIntegral.integral_same,sub_zero,intervalIntegral.integral_of_le ht₀,← integral_Icc_eq_integral_Ioc]

end RepulsiveChaos.RestartRest
