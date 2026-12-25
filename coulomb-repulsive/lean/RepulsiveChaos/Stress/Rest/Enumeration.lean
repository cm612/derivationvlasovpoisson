module
public import RepulsiveChaos.Stress.Rest.Weight

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- The deep-excursion predicate is unchanged by extension of a function
from the closed interval. -/
theorem deep_congr_interval {r g : ℝ → ℝ} {T rho : ℝ} (heq : ∀ τ ∈ Icc 0 T, g τ = r τ)
    (e : ℝ × ℝ) : DeepExcursion g T rho e ↔ DeepExcursion r T rho e := by
  unfold DeepExcursion
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩
  · have hleft : e.1 ∈ Icc 0 T := ⟨h1,h2.le.trans h3⟩
    have hright : e.2 ∈ Icc 0 T := ⟨h1.trans h2.le,h3⟩
    have hmid (u : ℝ) (hu : u ∈ Ioo e.1 e.2) : u ∈ Icc 0 T :=
      ⟨h1.trans hu.1.le,hu.2.le.trans h3⟩
    refine ⟨h1,h2,h3,?_,?_,?_,?_⟩
    · rw [← heq _ hleft]; exact h4
    · rw [← heq _ hright]; exact h5
    · intro u hu; rw [← heq _ (hmid u hu)]; exact h6 u hu
    · obtain ⟨u,hu,hu'⟩ := h7
      exact ⟨u,hu,by rw [← heq _ (hmid u hu)]; exact hu'⟩
  · have hleft : e.1 ∈ Icc 0 T := ⟨h1,h2.le.trans h3⟩
    have hright : e.2 ∈ Icc 0 T := ⟨h1.trans h2.le,h3⟩
    have hmid (u : ℝ) (hu : u ∈ Ioo e.1 e.2) : u ∈ Icc 0 T :=
      ⟨h1.trans hu.1.le,hu.2.le.trans h3⟩
    refine ⟨h1,h2,h3,?_,?_,?_,?_⟩
    · rw [heq _ hleft]; exact h4
    · rw [heq _ hright]; exact h5
    · intro u hu; rw [heq _ (hmid u hu)]; exact h6 u hu
    · obtain ⟨u,hu,hu'⟩ := h7
      exact ⟨u,hu,by rw [heq _ (hmid u hu)]; exact hu'⟩

/-- The radius extension gives measurable enumeration of every physical deep
excursion, before the endpoint speed test. -/
theorem scaled_deep_enum {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) (hij : i ≠ j) :
    ∃ count : ℝ → ℕ, ∃ pairs : ℕ → ℝ → ℝ × ℝ, Measurable count ∧
      (∀ m, Measurable (pairs m)) ∧ ∀ rho ∈ Icc (1/2:ℝ) 1,
      (∀ m < count rho, DeepExcursion (fun τ => scaledR a H τ i j) (H*s) rho (pairs m rho)) ∧
      (∀ e, DeepExcursion (fun τ => scaledR a H τ i j) (H*s) rho e → ∃ m < count rho, pairs m rho = e) ∧
      (∀ m l, m < count rho → l < count rho → pairs m rho = pairs l rho → m = l) := by
  obtain ⟨g,hg,heq,_,hb⟩ := scaledR_c1_extension p a ha hH hs hij
  obtain ⟨_,_,hH1,_⟩ := hH
  have hH0 : 0 ≤ H := zero_le_one.trans hH1
  obtain ⟨count,pairs,hc,hp,henum⟩ := excursions_enumerable g
    (mul_nonneg hH0 hs.1) hg
    (by positivity : 0 ≤ 2*(p.N:ℝ)^p.D/H) (fun u _ => hb u)
  refine ⟨count,pairs,hc,hp,?_⟩
  intro rho hrho
  obtain ⟨h1,h2,h3⟩ := henum rho hrho
  exact ⟨fun m hm => (deep_congr_interval heq _).mp (h1 m hm),
    fun e he => h2 e ((deep_congr_interval heq _).mpr he),h3⟩

/-- For the finite deep-excursion enumeration, the sum over retained events
equals the sum over the enumerated indices after the speed test. -/
theorem enum_retained_sum {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H s rho : ℝ)
    (c : FrameTests d) (i j : Fin n) (count : ℕ) (pairs : ℕ → ℝ × ℝ)
    (h1 : ∀ m < count, DeepExcursion (fun τ => scaledR a H τ i j) (H*s) rho (pairs m))
    (h2 : ∀ e, DeepExcursion (fun τ => scaledR a H τ i j) (H*s) rho e → ∃ m < count, pairs m = e)
    (h3 : ∀ m l, m < count → l < count → pairs m = pairs l → m = l) :
    (∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e then
      ENNReal.ofReal (excursionDirection a H i j e + excursionAffine a P H c i j e) else 0) =
      ∑ m ∈ Finset.range count, if retainedExcursion a H s rho i j (pairs m) then
        ENNReal.ofReal (excursionDirection a H i j (pairs m) +
          excursionAffine a P H c i j (pairs m)) else 0 := by
  classical
  let F : ℝ × ℝ → ℝ≥0∞ := fun e =>
    if retainedExcursion a H s rho i j e then
      ENNReal.ofReal (excursionDirection a H i j e + excursionAffine a P H c i j e) else 0
  let I := Finset.range count
  have hsupport : ∀ e ∉ I.image pairs, F e = 0 := by
    intro e he
    have hn : ¬retainedExcursion a H s rho i j e := by
      intro h
      obtain ⟨m,hm,heq⟩ := h2 e h.1
      exact he (Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr hm,heq⟩)
    simp [F,hn]
  have hinj : Set.InjOn pairs ↑I := by
    intro m hm l hl heq
    exact h3 m l (Finset.mem_range.mp hm) (Finset.mem_range.mp hl) heq
  change ∑' e, F e = ∑ m ∈ I, F (pairs m)
  rw [tsum_eq_sum hsupport, Finset.sum_image hinj]

/-- A6: exact blueprint enumeration formula. -/
theorem levelBudget_enum {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (c : FrameTests d)
    (hc : c.Valid) (i j : Fin n) (hij : i ≠ j) :
    ∃ count : ℝ → ℕ, ∃ pairs : ℕ → ℝ → ℝ × ℝ, Measurable count ∧ (∀ m, Measurable (pairs m)) ∧
      ∀ rho ∈ Icc (1 / 2 : ℝ) 1,
        (∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e then
            ENNReal.ofReal (excursionDirection a H i j e + excursionAffine a P H c i j e) else 0) =
          ∑ m ∈ Finset.range (count rho), if retainedExcursion a H s rho i j (pairs m rho) then
            ENNReal.ofReal (excursionDirection a H i j (pairs m rho) +
              excursionAffine a P H c i j (pairs m rho)) else 0 := by
  obtain ⟨count,pairs,hc',hp,he⟩ := scaled_deep_enum p a ha hH hs i j hij
  refine ⟨count,pairs,hc',hp,fun rho hrho => ?_⟩
  obtain ⟨h1,h2,h3⟩ := he rho hrho
  exact enum_retained_sum a P H s rho c i j (count rho) (fun m => pairs m rho) h1 h2 h3

/-- The endpoint speed test is Borel on the closed square, via clamping. -/
theorem scaledW_clamp_cont {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) :
    Continuous (fun τ => scaledW a H (restClamp (H*s) τ) i j) := by
  obtain ⟨_,_,hH1,_⟩ := hH
  have hi := (continuousOn_time (ha.continuous_v i) hH1 hs).const_smul H⁻¹
  have hj := (continuousOn_time (ha.continuous_v j) hH1 hs).const_smul H⁻¹
  have hW : ContinuousOn (fun τ => scaledW a H τ i j) (Icc 0 (H*s)) := by
    unfold scaledW scaledV
    exact hi.sub hj
  exact hW.comp_continuous (restClamp_cont _) (restClamp_mem (mul_nonneg (zero_le_one.trans hH1) hs.1))

/-- The ρ-dependent single pair sum, equal almost everywhere to a measurable
countable sum of extended weights over the enumerated deep intervals. -/
theorem pairBudget_aemeasurable {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (c : FrameTests d)
    (hc : c.Valid) (i j : Fin n) (hij : i ≠ j) :
    AEMeasurable (fun rho => ∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e then
      ENNReal.ofReal (excursionDirection a H i j e + excursionAffine a P H c i j e) else 0)
      (volume.restrict (Icc (1/2:ℝ) 1)) := by
  classical
  obtain ⟨count,pairs,hcount,hpairs,hd⟩ := scaled_deep_enum p a ha hH hs i j hij
  let w := fun e : ℝ × ℝ => if e ∈ Icc 0 (H*s) ×ˢ Icc 0 (H*s) then
    ENNReal.ofReal (excursionDirection a H i j e + excursionAffine a P H c i j e) else 0
  have hw : Measurable w := excursion_weight_measurable p a ha hH hs P c hc i j hij
  let W := fun u => scaledW a H (restClamp (H*s) u) i j
  have hW : Continuous W := scaledW_clamp_cont p a ha hH hs i j
  let F : ℕ → ℝ → ℝ≥0∞ := fun m rho => if m < count rho ∧
      ‖W (pairs m rho).1‖ ≤ 1 ∧ ‖W (pairs m rho).2‖ ≤ 1 then w (pairs m rho) else 0
  have hF (m : ℕ) : Measurable (F m) := by
    apply Measurable.ite
    · exact (measurableSet_lt measurable_const hcount).inter
        ((measurableSet_le ((hW.measurable.comp (measurable_fst.comp (hpairs m))).norm) measurable_const).inter
        (measurableSet_le ((hW.measurable.comp (measurable_snd.comp (hpairs m))).norm) measurable_const))
    · exact hw.comp (hpairs m)
    · exact measurable_const
  have hmF : Measurable (fun rho => ∑' m : ℕ, F m rho) := Measurable.tsum hF
  refine hmF.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with rho hrho
  obtain ⟨h1,h2,h3⟩ := hd rho hrho
  change (∑' m : ℕ, F m rho) = _
  rw [enum_retained_sum a P H s rho c i j (count rho) (fun m => pairs m rho) h1 h2 h3]
  rw [tsum_eq_sum (s := Finset.range (count rho)) (fun m hm => by
    have hn : ¬m < count rho := fun hh => hm (Finset.mem_range.mpr hh)
    simp [F,hn])]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeep := h1 m (Finset.mem_range.mp hm)
  have hleft : (pairs m rho).1 ∈ Icc 0 (H*s) := ⟨hdeep.1,hdeep.2.1.le.trans hdeep.2.2.1⟩
  have hright : (pairs m rho).2 ∈ Icc 0 (H*s) := ⟨hdeep.1.trans hdeep.2.1.le,hdeep.2.2.1⟩
  have hmem : pairs m rho ∈ Icc 0 (H*s) ×ˢ Icc 0 (H*s) := ⟨hleft,hright⟩
  simp only [F,w,W,Finset.mem_range.mp hm,true_and,restClamp_eq hleft,restClamp_eq hright,if_pos hmem,retainedExcursion,hdeep]

/-- A6: all pairs in the level budget are measurable after the restriction. -/
theorem levelBudget_aemeasurable {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (c : FrameTests d)
    (hc : c.Valid) :
    AEMeasurable (fun rho => levelBudget p a P H s rho c (fun _ _ _ => True))
      (volume.restrict (Icc (1 / 2 : ℝ) 1)) := by
  unfold levelBudget
  simp only [and_true]
  let U : Fin n → Fin n → ℝ → ℝ≥0∞ := fun i j rho => ∑' e : ℝ × ℝ,
    if retainedExcursion a H s rho i j e then ENNReal.ofReal
      (excursionDirection a H i j e+excursionAffine a P H c i j e) else 0
  let μ := volume.restrict (Icc (1/2:ℝ) 1)
  have hJ (i : Fin n) : AEMeasurable (fun rho => ∑ j ∈ Finset.Ioi i,U i j rho) μ := by
    have h := Finset.aemeasurable_sum (Finset.Ioi i) (f:=fun j => U i j)
      (fun j hj => pairBudget_aemeasurable p a ha hH hs P c hc i j (ne_of_lt (Finset.mem_Ioi.mp hj)))
    convert h using 1
    funext rho
    rw [Finset.sum_apply]
  have hI : AEMeasurable (fun rho => ∑ i : Fin n,∑ j ∈ Finset.Ioi i,U i j rho) μ := by
    have h := Finset.aemeasurable_sum Finset.univ (fun i _ => hJ i)
    convert h using 1
    funext rho; rw [Finset.sum_apply]
  exact aemeasurable_const.mul hI

/-- A5. Finiteness is already implied by the measurable finite enumeration:
no quantitative cardinality bound is needed for this declaration. -/
theorem levelBudget_lt_top {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s rho : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1 / 2 : ℝ) 1)
    (P : CoordinateProj d) (c : FrameTests d) (hc : c.Valid)
    (select : Fin n → Fin n → ℝ × ℝ → Prop) :
    levelBudget p a P H s rho c select < ⊤ := by
  classical
  unfold levelBudget
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  refine ENNReal.sum_lt_top.mpr (fun i _ => ENNReal.sum_lt_top.mpr (fun j hj => ?_))
  obtain ⟨count,pairs,_,_,he⟩ := levelBudget_enum p a ha hH hs P c hc i j (ne_of_lt (Finset.mem_Ioi.mp hj))
  have hm : (∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e ∧ select i j e then
        ENNReal.ofReal (excursionDirection a H i j e + excursionAffine a P H c i j e) else 0) ≤
      ∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e then
        ENNReal.ofReal (excursionDirection a H i j e + excursionAffine a P H c i j e) else 0 := by
    apply ENNReal.tsum_le_tsum
    intro e
    by_cases h : retainedExcursion a H s rho i j e ∧ select i j e
    · rw [if_pos h,if_pos h.1]
    · simp only [if_neg h,zero_le]
  refine hm.trans_lt ?_
  rw [he rho hrho]
  refine ENNReal.sum_lt_top.mpr (fun m _ => ?_)
  split <;> simp

/-- A7: the level budgets are monotone in time for any unchanged selector. -/
theorem levelBudget_mono {n d : ℕ} (p : StressParams) (a : StressPaths n) {H s t rho : ℝ} (hH : 0 < H) (hst : s ≤ t)
    (P : CoordinateProj d) (c : FrameTests d) (select : Fin n → Fin n → ℝ × ℝ → Prop) :
    levelBudget p a P H s rho c select ≤ levelBudget p a P H t rho c select := by
  classical
  unfold levelBudget
  gcongr with i hi j hj e
  by_cases h : retainedExcursion a H s rho i j e ∧ select i j e
  · rw [if_pos h,if_pos ⟨(retained_horizon a hH hst i j e).1 h.1,h.2⟩]
  · simp [h]

end RepulsiveChaos.StressRest
