module

public import ChaosF.Section9.Proofs.LngCSlabs

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped BigOperators

/-- Restrict the integrand to the requested interval before summing the slabs. -/
lemma lngC_restricted_slab {a t t₁ t₂ : ℝ} (ha : 0 < a) (h₁ : 0 ≤ t₁)
    (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ t) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioc 0 t)) (hf₀ : ∀ u ∈ Ioc 0 t, 0 ≤ f u) :
    ∫ u in t₁..t₂, f u ≤ ∑ j : Fin (lngC_slabCount t a),
      ∫ u in (j : ℝ) * a..min t ((j : ℝ) * a + a), (Ioc t₁ t₂).indicator f u := by
  let g := (Ioc t₁ t₂).indicator f
  have hg : IntegrableOn g (Ioc 0 t) := hf.indicator measurableSet_Ioc
  have hg₀ (u : ℝ) (hu : u ∈ Ioc 0 t) : 0 ≤ g u := by
    by_cases hmem : u ∈ Ioc t₁ t₂
    · simpa only [g, indicator_of_mem hmem] using hf₀ u hu
    · simp only [g, indicator_of_notMem hmem, le_refl]
  have hslabs := lngC_slab_integral ha h₁ h₁₂ h₂ g hg hg₀
  have heq : (∫ u in t₁..t₂, g u) = ∫ u in t₁..t₂, f u := by
    simp only [g, intervalIntegral.integral_of_le h₁₂, setIntegral_indicator measurableSet_Ioc,
      inter_self]
  rw [heq] at hslabs
  refine hslabs.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
  intro j _ _
  have hstart := lngC_slab_start_le ha (h₁.trans (h₁₂.trans h₂)) j
  have hend : (j : ℝ) * a ≤ min t ((j : ℝ) * a + a) :=
    le_min hstart (le_add_of_nonneg_right ha.le)
  rw [intervalIntegral.integral_of_le hend]
  exact setIntegral_nonneg measurableSet_Ioc fun u hu =>
    hg₀ u ⟨(mul_nonneg (Nat.cast_nonneg j.val) ha.le).trans_lt hu.1,
      hu.2.trans (min_le_left _ _)⟩

/-- A slab weight contributes only if its hit occurs inside the requested interval. -/
theorem lngC_slab_local {a t t₁ t₂ : ℝ} (ha : 0 < a) (h₁ : 0 ≤ t₁)
    (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ t) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioc 0 t)) (hf₀ : ∀ u ∈ Ioc 0 t, 0 ≤ f u)
    (Hit : Fin (lngC_slabCount t a) → ℝ → Prop) (w : Fin (lngC_slabCount t a) → ℝ)
    (_hw : ∀ j, 0 ≤ w j)
    (hcap : ∀ j : Fin (lngC_slabCount t a), (∫ u in (j : ℝ) * a..min t ((j : ℝ) * a + a), f u) ≤ w j)
    (hhit : ∀ j : Fin (lngC_slabCount t a), ∀ u ∈ Ioc ((j : ℝ) * a) (min t ((j : ℝ) * a + a)), 0 < f u → Hit j u) :
    ∫ u in t₁..t₂, f u ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (lngC_slabCount t a) =>
        ∃ u ∈ Icc t₁ t₂, u ∈ Icc ((j : ℝ) * a) ((j : ℝ) * a + a) ∧ Hit j u), w j := by
  refine (lngC_restricted_slab ha h₁ h₁₂ h₂ f hf hf₀).trans ?_
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  let s := Ioc ((j : ℝ) * a) (min t ((j : ℝ) * a + a))
  have hstart := lngC_slab_start_le ha (h₁.trans (h₁₂.trans h₂)) j
  have hend : (j : ℝ) * a ≤ min t ((j : ℝ) * a + a) :=
    le_min hstart (le_add_of_nonneg_right ha.le)
  have hsub : s ⊆ Ioc 0 t :=
    Ioc_subset_Ioc (mul_nonneg (Nat.cast_nonneg j.val) ha.le) (min_le_left _ _)
  rw [intervalIntegral.integral_of_le hend, setIntegral_indicator measurableSet_Ioc]
  change (∫ u in s ∩ Ioc t₁ t₂, f u) ≤ _
  split_ifs with h
  · have hmono : (∫ u in s ∩ Ioc t₁ t₂, f u) ≤ ∫ u in s, f u :=
      setIntegral_mono_set (hf.mono_set hsub)
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun u hu => hf₀ u (hsub hu)))
        inter_subset_left.eventuallySubset
    exact hmono.trans (by simpa only [intervalIntegral.integral_of_le hend] using hcap j)
  · apply le_of_eq
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    apply le_antisymm _ (hf₀ u (hsub hu.1))
    by_contra! hp
    exact h ⟨u, ⟨hu.2.1.le, hu.2.2⟩,
      ⟨hu.1.1.le, hu.1.2.trans (min_le_right _ _)⟩, hhit j u hu.1 hp⟩

end ChaosF.Proofs
