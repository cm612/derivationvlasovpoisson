module
public import ChaosF.Section5.Proofs.LightFarParameters
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Analysis.Normed.Group.Basic

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
open scoped ENNReal

/-- A measurable, whole-grid good event obtained from the separated
tuple test. The cover centers themselves need not be measurable.
Because the tuple test excludes n separated bad points, the center
count has no additive rounding loss. -/
theorem light_far_grid_event_of {Ω Γ V W : Type*}
    [MeasurableSpace Ω] [Fintype Γ]
    [SeminormedAddCommGroup V] [SeminormedAddCommGroup W]
    (P : Measure Ω) (pos : Γ→V) (field : Ω→Γ→W)
    (a p lam ρ B : ℝ) (ha : 0 < a) (hp : 1 ≤ p) (hlam : 0 < lam)
    (hΓ : 6*(Fintype.card Γ:ℝ) ≤ Real.exp (lam/2))
    (hprob : ∀ n : ℕ,n=⌈2*(a+2)*p/lam⌉₊→1≤n →
      let Bad := fun w : Ω=>Finset.univ.filter (fun γ=>B < ‖field w γ‖)
      P {w | ¬∃ M⊆Bad w,M.card<n ∧ ∀ i∈Bad w,∃ j∈M,‖pos i-pos j‖≤ρ}
      ≤ ENNReal.ofReal (6*(6*(Fintype.card Γ:ℝ))^n*Real.exp (-(n*lam)))) :
    ∃ G : Set Ω,MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal (Real.exp (-a*p)) ∧
      ∀ w∈G,∃ M : Finset Γ,(M.card:ℝ) ≤ 2*(a+2)*p/lam ∧
        ∀ i,(∀ j∈M,ρ < ‖pos i-pos j‖)→‖field w i‖≤B := by
  classical
  obtain ⟨n,hnEq,hn,_,hconf⟩ := light_far_confidence a p lam (Fintype.card Γ) ha hp hlam
    (by positivity) hΓ
  let Bad := fun w : Ω=>Finset.univ.filter (fun γ=>B < ‖field w γ‖)
  let F := {w : Ω|¬∃ M⊆Bad w,M.card<n ∧ ∀ i∈Bad w,∃ j∈M,‖pos i-pos j‖≤ρ}
  have hF : P F ≤ ENNReal.ofReal (Real.exp (-a*p)) :=
    (hprob n hnEq hn).trans (ENNReal.ofReal_le_ofReal hconf)
  let G := (toMeasurable P F)ᶜ
  refine ⟨G,(measurableSet_toMeasurable _ _).compl,?_,?_⟩
  · unfold G
    rw [compl_compl,measure_toMeasurable]
    exact hF
  · intro w hw
    have h := fun hf : w∈F=>hw (subset_toMeasurable P F hf)
    obtain ⟨M,_,hcard,hcov⟩ := not_not.mp h
    have hc := light_far_centres a p lam M.card (hnEq ▸ hcard)
    refine ⟨M,hc,?_⟩
    intro i hfar
    by_contra! hbig
    have hiBad : i∈Bad w := mem_filter.mpr ⟨mem_univ _,hbig⟩
    obtain ⟨j,hj,hclose⟩ := hcov i hiBad
    exact not_lt_of_ge hclose (hfar j hj)

end ChaosF.Proofs
