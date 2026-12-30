module

public import RieszChaos.Proofs.VlasovFrame
public import RieszChaos.Proofs.RegKernelFlow
public import RieszChaos.Estimates.SignDefsPart2

@[expose] public section
/-!
# A4: every independent Vlasov characteristic family is a Vlasov frame

If `flow : IndependentVlasovFlow α T f` is an arbitrary two-time characteristic
family of the Riesz Vlasov field on `[0,T+1]`, then it is the Vlasov frame:
the forward and backward characteristics preserve the density measures.

The proof takes a Vlasov frame `Ψ` produced by `exists_vlasovFrame_proof`,
proves uniqueness of the characteristic ODE on each side of the initial time
(Mathlib `ODE_solution_unique_of_mem_Icc_right/left` with the Lipschitz
constant of `vlasovField` from `BaseProfile`), and transfers the
`MeasurePreserving` fields from `Ψ` to `flow.Φ`.
-/

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal
open RieszChaos RieszChaos.ProofsB

namespace RieszChaos.ProofsB

/-- A uniform Lipschitz-on-`univ` bound for the Riesz Vlasov field on the
profile time interval, from the bounded-Lipschitz field hypothesis of a
`BaseProfile`. -/
lemma exists_vlasovField_lipschitzOn_univ {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) :
    ∃ K : NNReal, ∀ t ∈ profileTimeInterval T,
      LipschitzOnWith K (vlasovField α f t) (univ : Set Phase) := by
  obtain ⟨L, hL0, hL⟩ := hbase.field_boundedLipschitz.lipschitz
  let K : NNReal := ⟨max 1 (2 * L), le_max_of_le_left zero_le_one⟩
  refine ⟨K, ?_⟩
  intro t ht
  have hK : (K : ℝ) = max 1 (2 * L) := rfl
  refine (LipschitzWith.of_dist_le_mul (fun z z' => ?_)).lipschitzOnWith
  rw [hK, dist_eq_norm, dist_eq_norm]
  exact RieszChaos.Proofs.rk_vlasovField_lipschitz hL0
    (fun a b => hL t ht a b) z z'

/-- On the forward side, the characteristic ODE has a unique solution from
initial time `0`. -/
lemma characteristic_forward_eq {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f)
    {Φ Ψ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hΨ : IsVlasovCharacteristicFamily α T f Ψ) :
    ∀ t ∈ profileTimeInterval T, Φ t 0 = Ψ t 0 := by
  obtain ⟨K, hK⟩ := exists_vlasovField_lipschitzOn_univ (α := α) (T := T) hbase
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  intro t ht
  funext z
  have hcont : ∀ {γ : ℝ → ℝ → Phase → Phase},
      IsVlasovCharacteristicFamily α T f γ →
      ContinuousOn (fun r : ℝ => γ r 0 z) (profileTimeInterval T) := by
    intro γ hγ
    have hmap : ContinuousOn (fun r : ℝ => ((r, z) : ℝ × Phase)) (profileTimeInterval T) :=
      continuousOn_id.prodMk continuousOn_const
    have hmaps : ∀ r ∈ profileTimeInterval T,
        (r, z) ∈ (profileTimeInterval T) ×ˢ (univ : Set Phase) :=
      fun r hr => ⟨hr, mem_univ _⟩
    exact hγ.contDiffOn.continuousOn.comp hmap hmaps
  have hder : ∀ {γ : ℝ → ℝ → Phase → Phase},
      IsVlasovCharacteristicFamily α T f γ →
      ∀ r ∈ Ico (0 : ℝ) (T + 1),
        HasDerivWithinAt (fun τ : ℝ => γ τ 0 z)
          (vlasovField α f r (γ r 0 z)) (Ici r) r := by
    intro γ hγ r hr
    have hrS : r ∈ profileTimeInterval T := ⟨hr.1, hr.2.le⟩
    have h := hγ.deriv r hrS 0 h0 z
    refine h.mono_of_mem_nhdsWithin ?_
    refine Filter.mem_of_superset (Icc_mem_nhdsGE hr.2) ?_
    intro y hy
    exact ⟨le_trans hr.1 hy.1, hy.2⟩
  have huniq := ODE_solution_unique_of_mem_Icc_right
    (v := fun r => vlasovField α f r)
    (s := fun _ => (univ : Set Phase))
    (K := K) (f := fun r : ℝ => Φ r 0 z) (g := fun r : ℝ => Ψ r 0 z)
    (a := (0 : ℝ)) (b := T + 1)
    (fun r hr => hK r ⟨hr.1, hr.2.le⟩)
    (hcont hΦ |>.mono (by simp [profileTimeInterval]))
    (fun r hr => hder hΦ r hr)
    (fun _ _ => mem_univ _)
    (hcont hΨ |>.mono (by simp [profileTimeInterval]))
    (fun r hr => hder hΨ r hr)
    (fun _ _ => mem_univ _)
    (by simp [hΦ.identity 0 h0 z, hΨ.identity 0 h0 z])
  exact huniq ⟨ht.1, ht.2⟩

/-- On the backward side, the characteristic ODE has a unique solution from
terminal time `t` back to initial time `0`. -/
lemma characteristic_backward_eq {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f)
    {Φ Ψ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hΨ : IsVlasovCharacteristicFamily α T f Ψ) :
    ∀ t ∈ profileTimeInterval T, Φ 0 t = Ψ 0 t := by
  obtain ⟨K, hK⟩ := exists_vlasovField_lipschitzOn_univ (α := α) (T := T) hbase
  intro t ht
  funext z
  rcases eq_or_lt_of_le ht.1 with ht0 | htpos
  · subst ht0
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
    simp [hΦ.identity 0 h0 z, hΨ.identity 0 h0 z]
  have hcont : ∀ {γ : ℝ → ℝ → Phase → Phase},
      IsVlasovCharacteristicFamily α T f γ →
      ContinuousOn (fun r : ℝ => γ r t z) (Icc (0 : ℝ) t) := by
    intro γ hγ r hr
    have hrS : r ∈ profileTimeInterval T := ⟨hr.1, le_trans hr.2 ht.2⟩
    exact (hγ.deriv r hrS t ht z).continuousWithinAt.mono
      (fun y hy => ⟨hy.1, le_trans hy.2 ht.2⟩)
  have hder : ∀ {γ : ℝ → ℝ → Phase → Phase},
      IsVlasovCharacteristicFamily α T f γ →
      ∀ r ∈ Ioc (0 : ℝ) t,
        HasDerivWithinAt (fun τ : ℝ => γ τ t z)
          (vlasovField α f r (γ r t z)) (Iic r) r := by
    intro γ hγ r hr
    have hrS : r ∈ profileTimeInterval T := ⟨hr.1.le, le_trans hr.2 ht.2⟩
    have h := hγ.deriv r hrS t ht z
    refine h.mono_of_mem_nhdsWithin ?_
    refine Filter.mem_of_superset (Icc_mem_nhdsLE hr.1) ?_
    intro y hy
    exact ⟨hy.1, le_trans hy.2 (le_trans hr.2 ht.2)⟩
  have huniq := ODE_solution_unique_of_mem_Icc_left
    (v := fun r => vlasovField α f r)
    (s := fun _ => (univ : Set Phase))
    (K := K) (f := fun r : ℝ => Φ r t z) (g := fun r : ℝ => Ψ r t z)
    (a := (0 : ℝ)) (b := t)
    (fun r hr => hK r ⟨hr.1.le, le_trans hr.2 ht.2⟩)
    (hcont hΦ)
    (fun r hr => hder hΦ r hr)
    (fun _ _ => mem_univ _)
    (hcont hΨ)
    (fun r hr => hder hΨ r hr)
    (fun _ _ => mem_univ _)
    (by simp [hΦ.identity t ht z, hΨ.identity t ht z])
  exact huniq ⟨le_rfl, ht.1⟩

/-- **A4.** An arbitrary independent Vlasov flow is a Vlasov frame: the
characteristic family determines the frame measures. -/
theorem isVlasovFrame_of_characteristic {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    (flow : IndependentVlasovFlow α T f) :
    IsVlasovFrame α T f flow.Φ := by
  obtain ⟨Ψ, hframeΨ⟩ := RieszChaos.Proofs.exists_vlasovFrame_proof hf.toC2 hα
  have hforward := characteristic_forward_eq (α := α) (T := T) hf
    flow.characteristic hframeΨ.characteristics
  have hbackward := characteristic_backward_eq (α := α) (T := T) hf
    flow.characteristic hframeΨ.characteristics
  refine
    { characteristics := flow.characteristic
      pushes_measure := ?_
      pushes_measure_backward := ?_ }
  · intro t ht
    rw [hforward t ht]
    exact hframeΨ.pushes_measure t ht
  · intro t ht
    rw [hbackward t ht]
    exact hframeΨ.pushes_measure_backward t ht

end RieszChaos.ProofsB
