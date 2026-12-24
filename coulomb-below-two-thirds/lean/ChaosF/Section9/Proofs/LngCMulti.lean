module

public import ChaosF.Section9.Proofs.LngCLocalise

/-! Localize the separate contributions to a slab to the tubes they hit. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped BigOperators

/-- A sum of nonnegative functions may cover the impulse pointwise on each slab.
Only terms with a hit in the requested time window enter the upper bound. -/
theorem lngC_multi {a t t₁ t₂ : ℝ} (ha : 0 < a) (h₁ : 0 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ t)
    (f : ℝ → ℝ) (hf : IntegrableOn f (Ioc 0 t)) (hf₀ : ∀ u ∈ Ioc 0 t, 0 ≤ f u)
    (n : Fin (lngC_slabCount t a) → ℕ) (g : ∀ j, Fin (n j) → ℝ → ℝ)
    (Hit : ∀ j, Fin (n j) → ℝ → Prop) (w : ∀ j, Fin (n j) → ℝ)
    (hg : ∀ j e, IntegrableOn (g j e) (Ioc 0 t)) (hn : ∀ j e, ∀ u ∈ Ioc 0 t, 0 ≤ g j e u)
    (hcap : ∀ (j : Fin (lngC_slabCount t a)) e,
      (∫ u in (j.val : ℝ) * a..min t ((j.val : ℝ) * a + a), g j e u) ≤ w j e)
    (hloc : ∀ j : Fin (lngC_slabCount t a),
      ∀ u ∈ Ioc ((j.val : ℝ) * a) (min t ((j.val : ℝ) * a + a)),
        u ∈ Ioc t₁ t₂ → f u ≤ ∑ e, g j e u ∧ ∀ e, 0 < g j e u → Hit j e u) :
    ∫ u in t₁..t₂, f u ≤ ∑ j, ∑ e ∈ Finset.univ.filter (fun e =>
      ∃ u ∈ Icc t₁ t₂, u ∈ Icc ((j.val : ℝ) * a) ((j.val : ℝ) * a + a) ∧ Hit j e u), w j e := by
  refine (lngC_restricted_slab ha h₁ h₁₂ h₂ f hf hf₀).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  let s := Ioc ((j.val : ℝ) * a) (min t ((j.val : ℝ) * a + a))
  let q := s ∩ Ioc t₁ t₂
  have hstart := lngC_slab_start_le ha (h₁.trans (h₁₂.trans h₂)) j
  have hend : (j.val : ℝ) * a ≤ min t ((j.val : ℝ) * a + a) :=
    le_min hstart (le_add_of_nonneg_right ha.le)
  have hs : s ⊆ Ioc 0 t :=
    Ioc_subset_Ioc (mul_nonneg (Nat.cast_nonneg j.val) ha.le) (min_le_left _ _)
  have hsq : q ⊆ Ioc 0 t := inter_subset_left.trans hs
  have hqm : MeasurableSet q := measurableSet_Ioc.inter measurableSet_Ioc
  have hgq (e : Fin (n j)) : IntegrableOn (g j e) q := (hg j e).mono_set hsq
  have hgsum : IntegrableOn (fun u => ∑ e, g j e u) q :=
    integrable_finsetSum _ fun e _ => hgq e
  rw [intervalIntegral.integral_of_le hend, setIntegral_indicator measurableSet_Ioc]
  calc
    (∫ u in q, f u) ≤ ∫ u in q, ∑ e, g j e u :=
      setIntegral_mono_on (hf.mono_set hsq) hgsum hqm (fun u hu => (hloc j u hu.1 hu.2).1)
    _ = ∑ e, ∫ u in q, g j e u := integral_finsetSum _ fun e _ => hgq e
    _ ≤ _ := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun e _ => ?_
      split_ifs with h
      · have hmono : (∫ u in q, g j e u) ≤ ∫ u in s, g j e u :=
          setIntegral_mono_set ((hg j e).mono_set hs)
            (ae_restrict_of_forall_mem measurableSet_Ioc (fun u hu => hn j e u (hs hu)))
            inter_subset_left.eventuallySubset
        exact hmono.trans (by simpa only [intervalIntegral.integral_of_le hend] using hcap j e)
      · apply le_of_eq
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro u hu
        apply le_antisymm _ (hn j e u (hsq hu))
        by_contra! hp
        exact h ⟨u, ⟨hu.2.1.le, hu.2.2⟩,
          ⟨hu.1.1.le, hu.1.2.trans (min_le_right _ _)⟩, (hloc j u hu.1 hu.2).2 e hp⟩

end ChaosF.Proofs
