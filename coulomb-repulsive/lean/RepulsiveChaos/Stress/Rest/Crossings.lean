module
public import RepulsiveChaos.Stress.Rest.Radius

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- A complete excursion has unique right endpoint given its left endpoint. -/
theorem complete_fst_inj {r : ℝ → ℝ} {T rho : ℝ} {e f : ℝ × ℝ}
    (he : CompleteExcursion r T rho e) (hf : CompleteExcursion r T rho f)
    (h : e.1 = f.1) : e = f := by
  have hh : e.2 = f.2 := by
    rcases lt_trichotomy e.2 f.2 with hlt|heq|hgt
    · have hi : e.2 ∈ Ioo f.1 f.2 := ⟨h ▸ he.2.1,hlt⟩
      have hc := hf.2.2.2.2.2 _ hi
      rw [he.2.2.2.2.1] at hc
      exact (lt_irrefl _ hc).elim
    · exact heq
    · have hi : f.2 ∈ Ioo e.1 e.2 := ⟨h.symm ▸ hf.2.1,hgt⟩
      have hc := he.2.2.2.2.2 _ hi
      rw [hf.2.2.2.2.1] at hc
      exact (lt_irrefl _ hc).elim
  exact Prod.ext h hh

/-- A complete excursion has unique left endpoint given its right endpoint. -/
theorem complete_snd_inj {r : ℝ → ℝ} {T rho : ℝ} {e f : ℝ × ℝ}
    (he : CompleteExcursion r T rho e) (hf : CompleteExcursion r T rho f)
    (h : e.2 = f.2) : e = f := by
  have hh : e.1 = f.1 := by
    rcases lt_trichotomy e.1 f.1 with hlt|heq|hgt
    · have hi : f.1 ∈ Ioo e.1 e.2 := ⟨hlt,h.symm ▸ hf.2.1⟩
      have hc := he.2.2.2.2.2 _ hi
      rw [hf.2.2.2.1] at hc
      exact (lt_irrefl _ hc).elim
    · exact heq
    · have hi : e.1 ∈ Ioo f.1 f.2 := ⟨hgt,h ▸ he.2.1⟩
      have hc := hf.2.2.2.2.2 _ hi
      rw [he.2.2.2.1] at hc
      exact (lt_irrefl _ hc).elim
  exact Prod.ext hh h

/-- B3. The finite crossing set splits into the two injective endpoint
images and at most two unmatched crossings. -/
theorem crossing_sum_telescope {r : ℝ → ℝ} {T ρ M : ℝ} (hT : 0 ≤ T) (hr : ContDiff ℝ 1 r)
    (hreg : ρ ∉ CriticalValues r T) (h0 : r 0 ≠ ρ) (hTρ : r T ≠ ρ) (I : ℝ → ℝ) (hM : ∀ t ∈ Icc 0 T, |I t| ≤ M) :
    ∃ passages : Finset (ℝ × ℝ), (∀ e, e ∈ passages ↔ CompleteExcursion r T ρ e) ∧
      |(∑' t : ℝ, if regularCrossing r T ρ t then (if 0 < deriv r t then (1 : ℝ) else -1) * I t else 0) -
        ∑ e ∈ passages, (I e.2 - I e.1)| ≤ 2 * M := by
  classical
  obtain ⟨X,P,U,hX,hP,hsgn,hUs,hUc,hU⟩ := crossing_pairs r hT hr hreg h0 hTρ
  let A := P.image Prod.fst
  let B := P.image Prod.snd
  have hA : A ⊆ X := by
    intro u hu
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hu
    exact (hsgn e he).1
  have hB : B ⊆ X := by
    intro u hu
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hu
    exact (hsgn e he).2.1
  have hinjA : Set.InjOn (Prod.fst : ℝ × ℝ → ℝ) ↑P := fun e he f hf hh =>
    complete_fst_inj ((hP e).mp he) ((hP f).mp hf) hh
  have hinjB : Set.InjOn (Prod.snd : ℝ × ℝ → ℝ) ↑P := fun e he f hf hh =>
    complete_snd_inj ((hP e).mp he) ((hP f).mp hf) hh
  have hab : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro u huA huB
    obtain ⟨e,he,heq⟩ := Finset.mem_image.mp huA
    obtain ⟨f,hf,hfq⟩ := Finset.mem_image.mp huB
    have ha := (hsgn e he).2.2.1
    have hb := (hsgn f hf).2.2.2
    change e.1 = u at heq
    change f.2 = u at hfq
    rw [heq] at ha
    rw [hfq] at hb
    linarith
  have habu : Disjoint (A ∪ B) U := by
    rw [Finset.disjoint_left]
    intro u hu huU
    have hnot := (hU u (hUs huU)).mp huU
    rcases Finset.mem_union.mp hu with ha|hb
    · obtain ⟨e,he,heq⟩ := Finset.mem_image.mp ha
      exact (hnot e he).1 heq.symm
    · obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hb
      exact (hnot e he).2 heq.symm
  have hXu : X = A ∪ B ∪ U := by
    ext u
    constructor
    · intro hu
      by_cases hAB : u ∈ A ∪ B
      · exact Finset.mem_union.mpr (Or.inl hAB)
      · apply Finset.mem_union.mpr
        right
        apply (hU u hu).mpr
        intro e he
        refine ⟨?_,?_⟩
        · intro heu
          exact hAB (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨e,he,heu.symm⟩)))
        · intro heu
          exact hAB (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨e,he,heu.symm⟩)))
    · intro hu
      rcases Finset.mem_union.mp hu with hab'|hu'
      · rcases Finset.mem_union.mp hab' with h|h
        · exact hA h
        · exact hB h
      · exact hUs hu'
  let F : ℝ → ℝ := fun u => if regularCrossing r T ρ u then (if 0 < deriv r u then (1:ℝ) else -1)*I u else 0
  have hsum : ∑' u, F u = ∑ u ∈ X,F u := by
    apply tsum_eq_sum
    intro u hu
    have hn : ¬ regularCrossing r T ρ u := fun hh => hu ((hX u).mpr hh)
    simp only [F,if_neg hn]
  have hsA : (∑ u ∈ A,F u) = ∑ e ∈ P, -I e.1 := by
    rw [Finset.sum_image hinjA]
    apply Finset.sum_congr rfl
    intro e he
    have h := hsgn e he
    simp [F,(hX _).mp h.1,not_lt.mpr h.2.2.1.le]
  have hsB : (∑ u ∈ B,F u) = ∑ e ∈ P, I e.2 := by
    rw [Finset.sum_image hinjB]
    apply Finset.sum_congr rfl
    intro e he
    have h := hsgn e he
    simp [F,(hX _).mp h.2.1,h.2.2.2]
  have hsum' : (∑' u,F u) - (∑ e ∈ P, (I e.2-I e.1)) = ∑ u ∈ U,F u := by
    rw [hsum,hXu,Finset.sum_union habu,Finset.sum_union hab,hsA,hsB,Finset.sum_neg_distrib,Finset.sum_sub_distrib]
    ring
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl,hT⟩)
  have hUb (u : ℝ) (hu : u ∈ U) : |F u| ≤ M := by
    have hcross := (hX u).mp (hUs hu)
    have hM' := hM u ⟨hcross.1.1.le,hcross.1.2.le⟩
    unfold F
    rw [if_pos hcross]
    split <;> simp_all
  refine ⟨P,hP,?_⟩
  change |(∑' u,F u) - (∑ e ∈ P,(I e.2-I e.1))| ≤ 2*M
  rw [hsum']
  calc
    _ ≤ ∑ u ∈ U, |F u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ U,M := Finset.sum_le_sum hUb
    _ = (U.card:ℝ)*M := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hUc) hM0

end RepulsiveChaos.StressRest
