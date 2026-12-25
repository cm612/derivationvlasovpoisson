module
public import RepulsiveChaos.Stress.Rest.PairSpecialize
public import RepulsiveChaos.Stress.Rest.RetainedSplit
public import RepulsiveChaos.Stress.Chord.Calculus

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

theorem complete_interiors_disjoint {r : ℝ → ℝ} {T ρ : ℝ} {e f : ℝ × ℝ}
    (he : CompleteExcursion r T ρ e) (hf : CompleteExcursion r T ρ f) (hne : e ≠ f) :
    Disjoint (Ioo e.1 e.2) (Ioo f.1 f.2) := by
  rw [Set.disjoint_left]
  intro t ht ht'
  apply hne
  apply complete_fst_inj he hf
  rcases lt_trichotomy e.1 f.1 with h|h|h
  · have hc := he.2.2.2.2.2 _ ⟨h,ht'.1.trans ht.2⟩
    rw [hf.2.2.2.1] at hc
    exact (lt_irrefl _ hc).elim
  · exact h
  · have hc := hf.2.2.2.2.2 _ ⟨h,ht.1.trans ht'.2⟩
    rw [he.2.2.2.1] at hc
    exact (lt_irrefl _ hc).elim

theorem shallow_band {r : ℝ → ℝ} {T ρ : ℝ} {e : ℝ × ℝ}
    (hρ : ρ ∈ Icc (1/2:ℝ) 1) (he : CompleteExcursion r T ρ e) (hn : ¬DeepExcursion r T ρ e)
    {t : ℝ} (ht : t ∈ Ioo e.1 e.2) : (1/4:ℝ) ≤ r t ∧ r t ≤ 1 := by
  have hh := he.2.2.2.2.2 t ht
  refine ⟨?_,hh.le.trans hρ.2⟩
  by_contra! hc
  apply hn
  refine ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2,t,ht,?_⟩
  linarith [hρ.1]

/-- B6 level integration, reduced to the absolute derivative estimate on
each shallow excursion. Disjoint interiors give a uniform bound at a.e. level;
there is no need for a joint time-level measurable choice. -/
theorem generic_shallow_part_le {r : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hr : ContDiff ℝ 1 r)
    {I D : ℝ → ℝ} (hD : IntegrableOn D (Icc 0 T)) (hD0 : ∀ t, 0 ≤ D t)
    {g : ℝ → ℝ} {C : ℝ} (hg : ∀ ρ, 0 ≤ g ρ ∧ g ρ ≤ C)
    (hinc : ∀ ρ ∈ Icc (1/2:ℝ) 1, ∀ e : ℝ × ℝ, CompleteExcursion r T ρ e →
      ¬DeepExcursion r T ρ e → |I e.2-I e.1| ≤ ∫ t in Ioo e.1 e.2,D t) :
    |∫ ρ in Icc (1/2:ℝ) 1, g ρ * ∑' e : ℝ × ℝ,
      if CompleteExcursion r T ρ e ∧ ¬ DeepExcursion r T ρ e then I e.2-I e.1 else 0| ≤
      C * ∫ t in Icc 0 T,D t := by
  have hC : 0 ≤ C := (hg 0).1.trans (hg 0).2
  have hInt : 0 ≤ ∫ t in Icc 0 T,D t := integral_nonneg hD0
  have hc : ∀ᵐ ρ : ℝ ∂volume, ρ ∉ CriticalValues r T := by
    rw [ae_iff]; simpa only [not_not,setOf_mem_eq] using criticalValues_null r T hr
  have h0 : ∀ᵐ ρ : ℝ ∂volume, r 0 ≠ ρ := by
    rw [ae_iff]; simp only [not_ne_iff]
    have he : {ρ : ℝ | r 0 = ρ} = {r 0} := by ext x; simp [eq_comm]
    rw [he,measure_singleton]
  have hT' : ∀ᵐ ρ : ℝ ∂volume, r T ≠ ρ := by
    rw [ae_iff]; simp only [not_ne_iff]
    have he : {ρ : ℝ | r T = ρ} = {r T} := by ext x; simp [eq_comm]
    rw [he,measure_singleton]
  let μ := volume.restrict (Icc (1/2:ℝ) 1)
  let F := fun ρ => g ρ * ∑' e : ℝ × ℝ, if CompleteExcursion r T ρ e ∧ ¬ DeepExcursion r T ρ e then I e.2-I e.1 else 0
  have hb : ∀ᵐ ρ ∂μ, ‖F ρ‖ ≤ C * ∫ t in Icc 0 T,D t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc,ae_mono Measure.restrict_le_self hc,
      ae_mono Measure.restrict_le_self h0,ae_mono Measure.restrict_le_self hT'] with ρ hρ hcrit hl hh
    obtain ⟨X,P,U,hX,hP,_,_,_,_⟩ := crossing_pairs r hT hr hcrit hl hh
    let S := P.filter (fun e => ¬DeepExcursion r T ρ e)
    have hS (e : ℝ × ℝ) : e ∈ S ↔ CompleteExcursion r T ρ e ∧ ¬ DeepExcursion r T ρ e := by simp [S,hP]
    have hsum : (∑' e : ℝ × ℝ, if CompleteExcursion r T ρ e ∧ ¬DeepExcursion r T ρ e then I e.2-I e.1 else 0) =
      ∑ e ∈ S,(I e.2-I e.1) := by
      rw [tsum_eq_sum (s:=S)]
      · apply Finset.sum_congr rfl; intro e he; rw [if_pos ((hS e).mp he)]
      · intro e he; rw [if_neg (fun h => he ((hS e).mpr h))]
    have hsub (e : ℝ × ℝ) (he : e ∈ S) : Ioo e.1 e.2 ⊆ Icc 0 T := fun t ht =>
      ⟨((hS e).mp he).1.1.trans ht.1.le,ht.2.le.trans ((hS e).mp he).1.2.2.1⟩
    have hpair : Set.Pairwise (↑S : Set (ℝ × ℝ)) (fun e f : ℝ × ℝ => Disjoint (Ioo e.1 e.2) (Ioo f.1 f.2)) := by
      intro e he f hf hne
      exact complete_interiors_disjoint ((hS e).mp he).1 ((hS f).mp hf).1 hne
    have hUnion : (⋃ e ∈ S,Ioo e.1 e.2) ⊆ Icc 0 T := by
      intro t ht
      simp only [mem_iUnion] at ht
      obtain ⟨e,he,ht⟩ := ht
      exact hsub e he ht
    have hsumle : (∑ e ∈ S, |I e.2-I e.1|) ≤ ∫ t in Icc 0 T,D t := by
      calc
        _ ≤ ∑ e ∈ S,∫ t in Ioo e.1 e.2,D t :=
          Finset.sum_le_sum (fun e he => hinc ρ hρ e ((hS e).mp he).1 ((hS e).mp he).2)
        _ = ∫ t in ⋃ e ∈ S,Ioo e.1 e.2,D t :=
          (integral_biUnion_finset S (fun _ _ => measurableSet_Ioo) hpair (fun e he => hD.mono_set (hsub e he))).symm
        _ ≤ _ := setIntegral_mono_set hD (Eventually.of_forall hD0) (Eventually.of_forall hUnion)
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hg ρ).1,hsum]
    exact mul_le_mul (hg ρ).2 ((Finset.abs_sum_le_sum_abs _ _).trans hsumle) (abs_nonneg _) hC
  haveI : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Icc]⟩
  have hv : μ.real univ ≤ 1 := by
    rw [measureReal_def,show μ univ = volume (Icc (1/2:ℝ) 1) by simp [μ],Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have h := norm_integral_le_of_norm_le_const (μ:=μ) hb
  exact (by simpa [Real.norm_eq_abs,F,μ] using h.trans (mul_le_of_le_one_right (mul_nonneg hC hInt) hv))

end RepulsiveChaos.StressRest
