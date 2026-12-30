module

public import RieszChaos.ProofsB.ZeroSub.ZsbTransfer
public import RieszChaos.ProofsB.Zero.ZerTVMain
public import RieszChaos.ProofsB.VarSup.ProcessData
public import RieszChaos.Main.FieldPath

/-! # Comparison at both endpoints and measurability of the field path -/
@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace RieszChaos.ProofsB

theorem zsb_field_measurable {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hT : 0 < T) (D : LinearisedData α T f)
    {n : ℕ} (S : ℝ → Config n → Config n) (hS : IsRieszParticleFlow α S)
    {m : ℕ} (φ : Fin m → ProcessTest f T) : Measurable (processFieldPath hT D S hS φ) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  let a (z : Config n) := fun i => processFieldAt D S t ((φ i).toFun t) z
  have heq : (fun z => processFieldPath hT D S hS φ z t) = (collisionSet n)ᶜ.indicator a := by
    funext z
    by_cases h : z ∈ collisionSet n
    · simp [processFieldPath_of_mem_collisionSet hT D S hS φ h, h]
    rw [indicator_of_mem (show z ∈ (collisionSet n)ᶜ from h),
      processFieldPath_eq_of_collisionFree hT D S hS φ
        ((isCollisionFree_iff_not_mem_collisionSet z).mpr h)]
    rfl
  rw [heq]
  apply Measurable.indicator _ (measurableSet_collisionSet n).compl
  apply measurable_pi_iff.mpr
  intro i
  have hm : Continuous ((φ i).toFun t) :=
    (φ i).contDiff.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨t.2,mem_univ _⟩)
  have hb := (D.frame.pushes_measure_backward t
    (mem_profileTimeInterval_of_mem_processTimeInterval t.2)).measurable
  apply Measurable.const_mul
  exact Finset.measurable_sum _ fun j _ => hm.measurable.comp
    (hb.comp ((measurable_pi_apply j).comp (hS.measurable t)))

theorem zsb_tv_change {X : Type*} [MeasurableSpace X] (μ ν μ' ν' : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] (a : ℝ) :
    |tvDistPaper μ ν - a| ≤ |tvDistPaper μ' ν' - a| +
      (tvDistPaper μ' μ + tvDistPaper ν' ν) := by
  have h₁ := tvDistPaper_triangle μ μ' ν
  have h₂ := tvDistPaper_triangle μ' ν' ν
  have h₃ := tvDistPaper_triangle μ' μ ν'
  have h₄ := tvDistPaper_triangle μ ν ν'
  rw [tvDistPaper_comm μ μ'] at h₁
  rw [tvDistPaper_comm ν ν'] at h₄
  exact abs_le.mpr ⟨by linarith [neg_le_abs (tvDistPaper μ' ν' - a)],
    by linarith [le_abs_self (tvDistPaper μ' ν' - a)]⟩

theorem zsb_marginal_change {α : ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) (u v : Phase → ℝ)
    [IsProbabilityMeasure (initialProductLaw u N)] [IsProbabilityMeasure (initialProductLaw v N)]
    (t : ℝ) (k : ℕ) (hk : k ≤ N) :
    tvDistPaper (marginalLaw S u t k hk) (marginalLaw S v t k hk) ≤
      tvDistPaper (initialProductLaw u N) (initialProductLaw v N) := by
  haveI := isProbabilityMeasure_particleLaw (fin := u) inferInstance S t
  haveI := isProbabilityMeasure_particleLaw (fin := v) inferInstance S t
  have hm : Measurable (fun z : Config N => fun i : Fin k => z (Fin.castLE hk i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  exact (zer_tv_map (particleLaw S u t) (particleLaw S v t) hm).trans
    (zer_tv_map _ _ (hS.measurable t))

theorem zsb_uniform_sup {X : ℕ → Type*} (d : (n : ℕ) → X n → ℝ)
    (hn : ∀ n x, 0 ≤ d n x)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, d n x ≤ ε) :
    Tendsto (fun n => sSup (range (d n))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hu (ε / 2) (by positivity)] with n h
  rw [Real.dist_eq, sub_zero]
  by_cases hne : (range (d n)).Nonempty
  · have hb : ∀ y ∈ range (d n), y ≤ ε/2 := by
      rintro _ ⟨x,rfl⟩
      exact h x
    have hl : 0 ≤ sSup (range (d n)) := by
      obtain ⟨_,x,rfl⟩ := hne
      exact (hn n x).trans (le_csSup ⟨ε/2,hb⟩ (mem_range_self x))
    rw [abs_of_nonneg hl]
    exact (csSup_le hne hb).trans_lt (by linarith)
  rw [not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty, abs_zero]
  exact hε

#print axioms zsb_field_measurable
#print axioms zsb_tv_change
#print axioms zsb_marginal_change
#print axioms zsb_uniform_sup

end RieszChaos.ProofsB
