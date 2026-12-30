module

public import RieszChaos.ProofsB.SoftReverse.Sdme2Err
public import RieszChaos.ProofsB.SoftReverse.Sds1T
public import RieszChaos.ProofsB.SoftReverse.Sds2Inc
public import RieszChaos.ProofsB.SoftReverse.Sdsb1Small

/-! # Measurability of the sup term `sdsb_k` and of the integrand `sdsb_G` (prefix `sdme_`)

For `s ∈ [0,T]` the supremum over `t ∈ [s,T]` is the supremum over `t = s + q(T-s)`, `q ∈ ℚ ∩ [0,1]`,
by continuity of `t ↦ sdeErr s (P s t) ξ` on `[s,T]` (`sds2_hDt`). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

variable {C C₁ d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- `t ↦ sdeErr s (P s t) ξ` is continuous on `[s,T]`. -/
lemma sdme_errCont (hD : SdyData C d T χ g Φ)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) {s : ℝ} (hs : s ∈ softTimeInterval T)
    {N : ℕ} (ξ : Config N) :
    ContinuousOn (fun t => sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t) ξ)
      (Icc s T) := by
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  have hsub : Icc s T ⊆ softTimeInterval T := fun t ht => ⟨hs.1.trans ht.1, ht.2⟩
  obtain ⟨CW, hCW0, hCW⟩ := sdk_W_bound C
  have hB : 0 ≤ CW / d ^ 2 := div_nonneg hCW0 (sq_nonneg d)
  have hCp : 0 ≤ |C₁ / d| := abs_nonneg _
  have hWB : ∀ a b, |sdyW χ d g Φ s a b| ≤ CW / d ^ 2 :=
    fun a b => (hCW d T χ g Φ hD s hs a b).2
  have hPb : ∀ t ∈ softTimeInterval T, ∀ a b, |O.P s t a b| ≤ |C₁ / d| :=
    fun t ht a b => (O.P_sup s hs t ht a b).trans (le_abs_self _)
  have hWc : Continuous (fun q : Phase × Phase => sdyW χ d g Φ s q.1 q.2) :=
    (sdk_W_jointCont hD).comp_continuous (f := fun q : Phase × Phase => (s, q))
      (continuous_const.prodMk continuous_id) (fun q => ⟨hs, mem_univ _⟩)
  have hDt := fun a b => sds2_hDt hD O s hs a b
  unfold sdeErr
  have t1 : ContinuousOn (fun t => ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      ∑ k ∈ Finset.univ.erase i, sdeD1 (O.P s t) (ξ i) (ξ j) (sdeK χ d g Φ s (ξ i) (ξ k)))
      (Icc s T) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      continuousOn_finsetSum _ fun k _ => (hDt (ξ i) (ξ j)).clm_apply continuousOn_const
  have t2 : ContinuousOn (fun t => ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      sdeD1 (O.P s t) (ξ i) (ξ j) (sdeE χ d g Φ s (ξ i))) (Icc s T) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hDt (ξ i) (ξ j)).clm_apply continuousOn_const
  have t3 : ContinuousOn (fun t => pairKernelAverage
      (sdeTQ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t)) ξ) (Icc s T) :=
    sds1_pKA_contOn_t (fun a b =>
      (sds1_TQ_contOn_t hs hB hCp hWc hWB O.P_cont hPb a b).mono hsub) ξ
  have t4 := (sds1_dbl_contOn_t (μ := vlasovMeasure g 0) (W := sdyW χ d g Φ) (P := O.P) hs hB hCp
    hWc hWB O.P_cont hPb).mono hsub
  exact (((continuousOn_const.mul t1).sub (continuousOn_const.mul t2)).add t3).add t4

/-- A supremum over `[s,T]` of a continuous function is attained on the rational points. -/
lemma sdme_iSup_rat {s T : ℝ} (hsT : s ≤ T) (F : ℝ → ℝ≥0∞) (hF : ContinuousOn F (Icc s T)) :
    (⨆ t : Icc s T, F t)
      = ⨆ q : {q : ℚ // 0 ≤ q ∧ q ≤ 1}, F (s + (q.1 : ℝ) * (T - s)) := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, s + u * (T - s) ∈ Icc s T := by
    intro u hu
    have h1 : 0 ≤ u * (T - s) := mul_nonneg hu.1 (sub_nonneg.2 hsT)
    have h2 : u * (T - s) ≤ 1 * (T - s) := mul_le_mul_of_nonneg_right hu.2 (sub_nonneg.2 hsT)
    exact ⟨by linarith, by linarith⟩
  apply le_antisymm
  · set M : ℝ≥0∞ := ⨆ q : {q : ℚ // 0 ≤ q ∧ q ≤ 1}, F (s + (q.1 : ℝ) * (T - s)) with hM
    have hh : ContinuousOn (fun u : ℝ => F (s + u * (T - s))) (Icc (0 : ℝ) 1) :=
      hF.comp (by fun_prop) hmem
    have hcl : closure (Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) = Icc (0 : ℝ) 1 := by
      apply subset_antisymm
      · exact closure_minimal (inter_subset_left.trans Ioo_subset_Icc_self) isClosed_Icc
      · rw [← closure_Ioo (zero_ne_one' ℝ)]
        exact closure_minimal
          (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo) isClosed_closure
    have key : ∀ u ∈ Icc (0 : ℝ) 1, F (s + u * (T - s)) ≤ M := by
      intro u hu
      refine le_on_closure (s := Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ))
        (f := fun u : ℝ => F (s + u * (T - s))) (g := fun _ => M) ?_ (hcl ▸ hh)
        continuousOn_const (hcl.symm ▸ hu)
      rintro x ⟨hx, q, rfl⟩
      have h0 : (0 : ℚ) ≤ q := by exact_mod_cast hx.1.le
      have h1 : q ≤ (1 : ℚ) := by exact_mod_cast hx.2.le
      exact le_iSup (fun q : {q : ℚ // 0 ≤ q ∧ q ≤ 1} => F (s + (q.1 : ℝ) * (T - s))) ⟨q, h0, h1⟩
    refine iSup_le fun t => ?_
    obtain ⟨t, ht⟩ := t
    have hu : ∃ u ∈ Icc (0 : ℝ) 1, s + u * (T - s) = t := by
      rcases eq_or_lt_of_le hsT with h | h
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        have h1 := ht.1
        have h2 := ht.2
        linarith
      · have hpos : 0 < T - s := sub_pos.2 h
        refine ⟨(t - s) / (T - s), ⟨div_nonneg (sub_nonneg.2 ht.1) hpos.le,
          (div_le_one hpos).2 (by linarith [ht.2])⟩, ?_⟩
        rw [div_mul_cancel₀ _ hpos.ne']
        ring
    obtain ⟨u, hu, rfl⟩ := hu
    exact key u hu
  · refine iSup_le fun q => ?_
    have hq : (q.1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by exact_mod_cast q.2.1, by exact_mod_cast q.2.2⟩
    exact le_iSup (fun t : Icc s T => F t) ⟨_, hmem _ hq⟩

/-- **(d)** `(s,ξ) ↦ sdsb_k s ξ` is jointly measurable. -/
theorem sdme_k (hD : SdyData C d T χ g Φ)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) (N : ℕ) :
    Measurable (fun p : ℝ × Config N => sdsb_k χ d g Φ O.P T (sdgClamp T p.1) p.2) := by
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  have hT := hD.T_pos
  have e : (fun p : ℝ × Config N => sdsb_k χ d g Φ O.P T (sdgClamp T p.1) p.2)
      = fun p : ℝ × Config N => ⨆ q : {q : ℚ // 0 ≤ q ∧ q ≤ 1},
        ENNReal.ofReal |sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) (sdgClamp T p.1)
          (O.P (sdgClamp T p.1)
            (sdgClamp T (sdgClamp T p.1 + (q.1 : ℝ) * (T - sdgClamp T p.1)))) p.2| := by
    funext p
    have hs := sdgClamp_mem hT p.1
    have hF : ContinuousOn (fun t => ENNReal.ofReal |sdeErr χ d g Φ (vlasovMeasure g 0)
        (sdyW χ d g Φ) (sdgClamp T p.1) (O.P (sdgClamp T p.1) t) p.2|) (Icc (sdgClamp T p.1) T) :=
      ENNReal.continuous_ofReal.comp_continuousOn (sdme_errCont hD O hs p.2).abs
    unfold sdsb_k
    rw [sdme_iSup_rat hs.2 (fun t => ENNReal.ofReal |sdeErr χ d g Φ (vlasovMeasure g 0)
        (sdyW χ d g Φ) (sdgClamp T p.1) (O.P (sdgClamp T p.1) t) p.2|) hF]
    refine iSup_congr fun q => ?_
    have h0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2.1
    have h1 : (q.1 : ℝ) ≤ 1 := by exact_mod_cast q.2.2
    have h2 : 0 ≤ (q.1 : ℝ) * (T - sdgClamp T p.1) := mul_nonneg h0 (sub_nonneg.2 hs.2)
    have h3 : (q.1 : ℝ) * (T - sdgClamp T p.1) ≤ 1 * (T - sdgClamp T p.1) :=
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hs.2)
    have hmem : sdgClamp T p.1 + (q.1 : ℝ) * (T - sdgClamp T p.1) ∈ softTimeInterval T :=
      ⟨by linarith [hs.1], by linarith⟩
    rw [sdgClamp_eq hmem]
  rw [e]
  refine Measurable.iSup fun q => ?_
  have hc : Measurable (fun p : ℝ × Config N => sdgClamp T p.1) :=
    (sdgClamp_cont T).measurable.comp measurable_fst
  have hm := (sdme_err hD O N).comp
    (f := fun p : ℝ × Config N => ((sdgClamp T p.1,
      sdgClamp T p.1 + (q.1 : ℝ) * (T - sdgClamp T p.1)), p.2))
    ((hc.prodMk (hc.add (measurable_const.mul (measurable_const.sub hc)))).prodMk measurable_snd)
  have hidem : ∀ x : ℝ, sdgClamp T (sdgClamp T x) = sdgClamp T x :=
    fun x => sdgClamp_eq (sdgClamp_mem hT x)
  simp only [Function.comp_def, hidem] at hm
  exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hm)

/-- **(a)** of `SdvMeasStmt`: for `s ∈ [0,T]` the sup term is measurable in `ξ`. -/
theorem sdme_kx (hD : SdyData C d T χ g Φ)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) (N : ℕ) {s : ℝ}
    (hs : s ∈ softTimeInterval T) : Measurable (sdsb_k χ d g Φ O.P T s (N := N)) := by
  have h := (sdme_k hD O N).comp (measurable_prodMk_left (x := s))
  simp only [Function.comp_def, sdgClamp_eq hs] at h
  exact h

/-- `{Λ_s ≤ L}` is measurable for `s ∈ [0,T]`. -/
theorem sdme_levelSet (hD : SdyData C d T χ g Φ) {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ d S) (L : ℝ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    MeasurableSet {Z : Config N | pathLogRatio S g (g 0) s Z ≤ L} := by
  have h := (sdme_plr hD hS).comp (measurable_prodMk_left (x := s))
  simp only [Function.comp_def, sdgClamp_eq hs] at h
  exact measurableSet_le h measurable_const

/-- The integrand `sdsb_G`, set to `0` for `s ∉ [0,T]`, is jointly measurable in `(s,Z)`. -/
theorem sdme_G (hD : SdyData C d T χ g Φ)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ d S) (L : ℝ) :
    Measurable (fun p : ℝ × Config N => (softTimeInterval T).indicator
      (fun s => sdsb_G χ d g Φ O.P S T L s p.2) p.1) := by
  have hT := hD.T_pos
  have hc : Measurable (fun p : ℝ × Config N => sdgClamp T p.1) :=
    (sdgClamp_cont T).measurable.comp measurable_fst
  have hSc : Measurable (fun p : ℝ × Config N => S (sdgClamp T p.1) p.2) :=
    (sdme_S hS).comp (f := fun p : ℝ × Config N => (sdgClamp T p.1, p.2)) (hc.prodMk measurable_snd)
  have hk : Measurable (fun p : ℝ × Config N => sdsb_k χ d g Φ O.P T (sdgClamp T p.1)
      (sdeξ Φ S (sdgClamp T p.1) p.2)) := by
    have h := (sdme_k hD O N).comp
      (f := fun p : ℝ × Config N => (sdgClamp T p.1, sdeξ Φ S (sdgClamp T p.1) p.2))
      (hc.prodMk (sdme_xi hD hS))
    have hidem : ∀ x : ℝ, sdgClamp T (sdgClamp T x) = sdgClamp T x :=
      fun x => sdgClamp_eq (sdgClamp_mem hT x)
    simp only [Function.comp_def, hidem] at h
    exact h
  have hF : Measurable (fun p : ℝ × Config N =>
      sdsa_F χ d g (sdgClamp T p.1) N (S (sdgClamp T p.1) p.2)) := by
    have h := (sdme_sdsa hD N).comp
      (f := fun p : ℝ × Config N => (sdgClamp T p.1, S (sdgClamp T p.1) p.2)) (hc.prodMk hSc)
    have hidem : ∀ x : ℝ, sdgClamp T (sdgClamp T x) = sdgClamp T x :=
      fun x => sdgClamp_eq (sdgClamp_mem hT x)
    simp only [Function.comp_def, hidem] at h
    exact h
  have hset : MeasurableSet {p : ℝ × Config N | pathLogRatio S g (g 0) (sdgClamp T p.1) p.2 ≤ L} :=
    measurableSet_le (sdme_plr hD hS) measurable_const
  have hmain := ((hk.add (ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp hF))).indicator hset).indicator
    (show MeasurableSet {p : ℝ × Config N | p.1 ∈ softTimeInterval T} from
      measurable_fst measurableSet_Icc)
  convert hmain using 1
  funext p
  by_cases hp : p.1 ∈ softTimeInterval T
  · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ {p : ℝ × Config N |
      p.1 ∈ softTimeInterval T} from hp)]
    have hcl : sdgClamp T p.1 = p.1 := sdgClamp_eq hp
    unfold sdsb_G
    by_cases hL : pathLogRatio S g (g 0) p.1 p.2 ≤ L
    · rw [indicator_of_mem (show p.2 ∈ {Z : Config N | pathLogRatio S g (g 0) p.1 Z ≤ L} from hL),
        indicator_of_mem (show p ∈ {p : ℝ × Config N |
          pathLogRatio S g (g 0) (sdgClamp T p.1) p.2 ≤ L} by rw [mem_ofPred_eq, hcl]; exact hL)]
      simp only [Pi.add_apply, Function.comp_apply, hcl]
      rfl
    · rw [indicator_of_notMem (show p.2 ∉ {Z : Config N | pathLogRatio S g (g 0) p.1 Z ≤ L} from hL),
        indicator_of_notMem (show p ∉ {p : ℝ × Config N |
          pathLogRatio S g (g 0) (sdgClamp T p.1) p.2 ≤ L} by rw [mem_ofPred_eq, hcl]; exact hL)]
  · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ {p : ℝ × Config N |
      p.1 ∈ softTimeInterval T} from hp)]

end RieszChaos.ProofsB
