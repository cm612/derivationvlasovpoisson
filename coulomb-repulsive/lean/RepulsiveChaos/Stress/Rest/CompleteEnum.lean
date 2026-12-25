module
public import RepulsiveChaos.Stress.Rest.SignedCoarea

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- Endpoint recovery for a complete excursion: shift its level to zero
and use the already proved deep-excursion recovery theorem. -/
theorem complete_ends_recover (r : ℝ → ℝ) {T q ρ : ℝ} {e : ℝ × ℝ}
    (he : CompleteExcursion r T ρ e) (hq : q ∈ Ioo e.1 e.2) :
    leftExcursionEnd r q ρ = e.1 ∧ rightExcursionEnd r T q ρ = e.2 := by
  have h : DeepExcursion (fun u => r u-ρ) T 0 e := by
    rcases he with ⟨h1,h2,h3,h4,h5,h6⟩
    refine ⟨h1,h2,h3,by simp only [h4,sub_self],by simp only [h5,sub_self],?_,q,hq,?_⟩
    · intro u hu; exact sub_neg.mpr (h6 u hu)
    · simpa using sub_neg.mpr (h6 q hq)
  have hh := excursion_ends_recover (fun u => r u-ρ) h hq
  unfold leftExcursionEnd rightExcursionEnd at hh ⊢
  simpa only [sub_lt_zero] using hh

/-- Countable, measurable enumeration of complete excursions through the first
rational interior witness, without a uniform deep cardinality bound. -/
theorem complete_enum (r : ℝ → ℝ) {T : ℝ} (hr : Continuous r) :
    ∃ pairs : ℕ → ℝ → ℝ × ℝ, ∃ rep : ℕ → ℝ → Prop,
      (∀ n, Measurable (pairs n)) ∧ (∀ n, MeasurableSet {rho | rep n rho}) ∧
      ∀ rho,
      (∀ n, rep n rho → CompleteExcursion r T rho (pairs n rho)) ∧
      (∀ e, CompleteExcursion r T rho e → ∃ n, rep n rho ∧ pairs n rho=e) ∧
      Set.InjOn (fun n => pairs n rho) {n | rep n rho} := by
  classical
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  let pair := fun n rho => (leftExcursionEnd r (q n) rho,rightExcursionEnd r T (q n) rho)
  have hpair : ∀ n, Measurable (pair n) := fun n =>
    (leftExcursionEnd_measurable r (q n)).prodMk (rightExcursionEnd_measurable r T (q n))
  let valid := fun n rho =>
    (q n : ℝ) ∈ Ioo 0 T ∧ (pair n rho).1 < (q n : ℝ) ∧ (q n : ℝ) < (pair n rho).2 ∧
      r (q n) < rho ∧ r (pair n rho).1 = rho ∧ r (pair n rho).2 = rho
  have hvalidM : ∀ n, MeasurableSet {rho | valid n rho} := by
    intro n
    have h1 := (hpair n).fst
    have h2 := (hpair n).snd
    have h3 := hr.measurable.comp h1
    have h4 := hr.measurable.comp h2
    have hm0 : MeasurableSet {rho : ℝ | (q n : ℝ) ∈ Ioo 0 T} := by
      by_cases h : (q n : ℝ) ∈ Ioo 0 T <;> simp [h]
    exact hm0.inter ((measurableSet_lt h1 measurable_const).inter
      ((measurableSet_lt measurable_const h2).inter
        ((measurableSet_lt measurable_const measurable_id).inter
          ((measurableSet_eq_fun h3 measurable_id).inter (measurableSet_eq_fun h4 measurable_id)))))
  have hValid : ∀ n rho, valid n rho → CompleteExcursion r T rho (pair n rho) := by
    intro n rho hv
    obtain ⟨hq0,ha,hb,hbelow,haρ,hbρ⟩ := hv
    have hleft := leftExcursionEnd_bounds r (ρ:=rho) hq0.1.le
    have hright := rightExcursionEnd_bounds r (ρ:=rho) hq0.2.le
    refine ⟨hleft.1,ha.trans hb,hright.2,haρ,hbρ,?_⟩
    intro u hu
    by_cases h : u ≤ (q n:ℝ)
    · exact leftExcursionEnd_below r hq0.1.le hbelow hu.1 h
    · exact rightExcursionEnd_below r hq0.2.le hbelow (le_of_lt (lt_of_not_ge h)) hu.2
  have hComplete : ∀ rho e, CompleteExcursion r T rho e → ∃ n, valid n rho ∧ pair n rho=e := by
    intro rho e he
    obtain ⟨q0,hq1,hq2⟩ := exists_rat_btwn he.2.1
    obtain ⟨n,hn⟩ := hq q0
    have hnS : (q n : ℝ) ∈ Ioo e.1 e.2 := by simpa only [hn] using (show (q0:ℝ) ∈ Ioo e.1 e.2 from ⟨hq1,hq2⟩)
    have hends := complete_ends_recover r he hnS
    have hp : pair n rho=e := Prod.ext hends.1 hends.2
    refine ⟨n,?_ ,hp⟩
    change (q n : ℝ) ∈ Ioo 0 T ∧ (pair n rho).1 < (q n : ℝ) ∧
      (q n : ℝ) < (pair n rho).2 ∧ r (q n) < rho ∧ r (pair n rho).1 = rho ∧ r (pair n rho).2 = rho
    rw [hp]
    exact ⟨⟨he.1.trans_lt hnS.1,hnS.2.trans_le he.2.2.1⟩,hnS.1,hnS.2,
      he.2.2.2.2.2 _ hnS,he.2.2.2.1,he.2.2.2.2.1⟩
  let rep := fun n rho => valid n rho ∧ ∀ m < n, ¬(valid m rho ∧ pair m rho=pair n rho)
  have hrepM : ∀ n, MeasurableSet {rho | rep n rho} := by
    intro n
    have heq : {rho | rep n rho} = {rho | valid n rho} ∩
        ⋂ m : ℕ, {rho | m<n → ¬(valid m rho ∧ pair m rho=pair n rho)} := by
      ext rho; simp [rep]
    rw [heq]
    refine (hvalidM n).inter (MeasurableSet.iInter fun m => ?_)
    by_cases h : m<n
    · simp only [h,true_implies]
      exact ((hvalidM m).inter (measurableSet_eq_fun (hpair m) (hpair n))).compl
    · simp [h]
  refine ⟨pair,rep,hpair,hrepM,fun rho => ⟨fun n hn => hValid n rho hn.1,?_,?_⟩⟩
  · intro e he
    have h := hComplete rho e he
    let n := Nat.find h
    have hn : valid n rho ∧ pair n rho=e := Nat.find_spec h
    refine ⟨n,⟨hn.1,?_⟩,hn.2⟩
    intro m hm hm'
    exact Nat.find_min h hm ⟨hm'.1,hm'.2.trans hn.2⟩
  · intro m hm n hn he
    rcases lt_trichotomy m n with h|h|h
    · exact absurd ⟨hm.1,he⟩ (hn.2 m h)
    · exact h
    · exact absurd ⟨hn.1,he.symm⟩ (hm.2 n h)

/-- At almost every level the complete passages form a finite set. -/
theorem complete_ae_finite (r : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) (hr : ContDiff ℝ 1 r) :
    ∀ᵐ rho : ℝ ∂volume, ∃ P : Finset (ℝ × ℝ), ∀ e, e ∈ P ↔ CompleteExcursion r T rho e := by
  have hcrit : ∀ᵐ rho : ℝ ∂volume, rho ∉ CriticalValues r T := by
    rw [ae_iff]; simpa only [not_not,setOf_mem_eq] using criticalValues_null r T hr
  have h0 : ∀ᵐ rho : ℝ ∂volume, r 0 ≠ rho := by
    rw [ae_iff]; simp only [not_ne_iff]
    have he : {rho : ℝ | r 0 = rho} = {r 0} := by ext x; simp [eq_comm]
    rw [he,measure_singleton]
  have hT' : ∀ᵐ rho : ℝ ∂volume, r T ≠ rho := by
    rw [ae_iff]; simp only [not_ne_iff]
    have he : {rho : ℝ | r T = rho} = {r T} := by ext x; simp [eq_comm]
    rw [he,measure_singleton]
  filter_upwards [hcrit,h0,hT'] with rho hc hleft hright
  obtain ⟨_,P,_,_,hP,_,_,_,_⟩ := crossing_pairs r hT hr hc hleft hright
  exact ⟨P,hP⟩

/-- Borel weights on endpoint pairs can be summed over complete excursions
at almost every level, including shallow excursions. -/
theorem complete_sum_aemeasurable (r : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) (hr : ContDiff ℝ 1 r)
    (w : ℝ × ℝ → ℝ) (hw : Measurable w) :
    AEMeasurable (fun rho => ∑' e : ℝ × ℝ, if CompleteExcursion r T rho e then w e else 0) volume := by
  classical
  obtain ⟨pairs,rep,hp,hm,he⟩ := complete_enum r hr.continuous
  let F := fun n rho => if rep n rho then w (pairs n rho) else 0
  have hF (n : ℕ) : Measurable (F n) := Measurable.ite (hm n) (hw.comp (hp n)) measurable_const
  have hSum : Measurable (fun rho => ∑' n : ℕ,F n rho) := Measurable.tsum hF
  refine hSum.aemeasurable.congr ?_
  filter_upwards [complete_ae_finite r hT hr] with rho hfin
  obtain ⟨P,hP⟩ := hfin
  obtain ⟨h1,h2,h3⟩ := he rho
  have hfinite : Set.Finite {n | rep n rho} :=
    Set.Finite.of_injOn (show Set.MapsTo (fun n => pairs n rho) {n | rep n rho} (↑P : Set (ℝ × ℝ))
      from fun n hn => (hP _).mpr (h1 n hn)) h3 P.finite_toSet
  let S := hfinite.toFinset
  have hS (n : ℕ) : n ∈ S ↔ rep n rho := hfinite.mem_toFinset
  have hImg : S.image (fun n => pairs n rho) = P := by
    ext e
    constructor
    · intro he
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp he
      exact (hP _).mpr (h1 n ((hS n).mp hn))
    · intro he
      obtain ⟨n,hn,hne⟩ := h2 e ((hP e).mp he)
      exact Finset.mem_image.mpr ⟨n,(hS n).mpr hn,hne⟩
  have hinj : Set.InjOn (fun n => pairs n rho) ↑S := by
    intro i hi j hj hh
    exact h3 ((hS i).mp hi) ((hS j).mp hj) hh
  change (∑' n : ℕ,F n rho) = _
  rw [tsum_eq_sum (s:=S) (fun n hn => by simp [F,show ¬rep n rho from fun h => hn ((hS n).mpr h)])]
  rw [tsum_eq_sum (s:=P) (fun e he => by rw [if_neg (fun h => he ((hP e).mpr h))])]
  rw [← hImg,Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [F,if_pos ((hS n).mp hn),if_pos (h1 n ((hS n).mp hn))]

end RepulsiveChaos.StressRest
