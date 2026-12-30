module

public import RieszChaos.ProofsB.Lead.HsjCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

theorem hsj_log_integral {T : ℝ} (hT0 : 0 < T) {I : ℝ → ℝ} {CI C : ℝ} (hCI : 0 ≤ CI) (hC : 0 ≤ C)
    (hIc : ContinuousOn I (Set.Icc 0 T)) (hIb : ∀ r ∈ Set.Icc 0 T, |I r| ≤ CI) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℝ, 0 < d → d < 1 → ∀ g : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.Icc 0 T) → (∀ r r', g r r' = g r' r) →
      (∀ r ∈ Set.Icc 0 T, ∀ r' ∈ Set.Icc 0 T, |g r r'| ≤ C / d) →
      (∀ r h, 0 ≤ r → 0 < h → r + h ≤ T → |g r (r+h)| ≤ C / h) →
      (∀ r h, 0 ≤ r → 0 < h → r + h ≤ T →
        |h * g r (r+h) - 2 * Real.pi * I r| ≤ C * (h ^ (1/12 : ℝ) + d / h)) →
      ∀ t u, 0 < t → t ≤ u → u ≤ T →
        |(∫ r in (0:ℝ)..t, ∫ r' in (0:ℝ)..u, g r r') - 4 * Real.log (1/d) * (Real.pi * ∫ r in (0:ℝ)..t, I r)|
          ≤ K * t * (1 + |Real.log t|) := by
  have h12 : 0 ≤ T ^ (1/12 : ℝ) := Real.rpow_nonneg hT0.le _
  refine ⟨2 * (C + C * (12 * T ^ (1/12 : ℝ) + 1)) + 4 * Real.pi * CI + C * (|Real.log T| + 1),
    ?_, ?_⟩
  · have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    have hl : 0 ≤ |Real.log T| + 1 := by linarith [abs_nonneg (Real.log T)]
    nlinarith [mul_nonneg hC h12, mul_nonneg hpi hCI, mul_nonneg hC hl, mul_nonneg hC hpi]
  intro d hd hd1 g hgc hsym hgd hgh hge t u ht htu huT
  -- clamp to [0, T]
  have hπmem : ∀ x : ℝ, max 0 (min x T) ∈ Icc (0:ℝ) T :=
    fun x => ⟨le_max_left _ _, max_le hT0.le (min_le_right _ _)⟩
  have hπid : ∀ x ∈ Icc (0:ℝ) T, max 0 (min x T) = x := fun x hx => by
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have hπc : Continuous (fun x : ℝ => max 0 (min x T)) := by fun_prop
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ → ℝ, ∀ r r', G r r' = g (max 0 (min r T)) (max 0 (min r' T)) :=
    ⟨fun r r' => g (max 0 (min r T)) (max 0 (min r' T)), fun _ _ => rfl⟩
  obtain ⟨I', hI'def⟩ : ∃ J : ℝ → ℝ, ∀ r, J r = I (max 0 (min r T)) :=
    ⟨fun r => I (max 0 (min r T)), fun _ => rfl⟩
  have hGcont : Continuous (Function.uncurry G) := by
    have hfun : Function.uncurry G = fun p : ℝ × ℝ => g (max 0 (min p.1 T)) (max 0 (min p.2 T)) :=
      funext (fun p => hGdef p.1 p.2)
    rw [hfun]
    exact hgc.comp_continuous (f := fun p : ℝ × ℝ => (max 0 (min p.1 T), max 0 (min p.2 T)))
      (by fun_prop) (fun p => ⟨hπmem p.1, hπmem p.2⟩)
  have hI'c : Continuous I' := by
    have hfun : I' = fun r => I (max 0 (min r T)) := funext hI'def
    rw [hfun]
    exact hIc.comp_continuous hπc hπmem
  have hcore := hsj_core (G := G) (I := I') hGcont hI'c
    (fun r r' => by rw [hGdef, hGdef]; exact hsym _ _) hT0 hC hCI
    (fun r hr => by rw [hI'def]; exact hIb _ (hπmem r))
    (fun r hr r' hr' => by rw [hGdef, hπid r hr, hπid r' hr']; exact hgd r hr r' hr')
    (fun r h hr0 hh hrh => by
      have hr : r ∈ Icc (0:ℝ) T := ⟨hr0, by linarith⟩
      have hrh' : r + h ∈ Icc (0:ℝ) T := ⟨by linarith, hrh⟩
      rw [hGdef, hπid r hr, hπid (r + h) hrh']
      exact hgh r h hr0 hh hrh)
    (fun r h hr0 hh hrh => by
      have hr : r ∈ Icc (0:ℝ) T := ⟨hr0, by linarith⟩
      have hrh' : r + h ∈ Icc (0:ℝ) T := ⟨by linarith, hrh⟩
      rw [hGdef, hI'def, hπid r hr, hπid (r + h) hrh']
      exact hge r h hr0 hh hrh)
    hd hd1 ht htu huT
  have hsubu : ∀ x ∈ uIcc (0:ℝ) u, x ∈ Icc (0:ℝ) T := by
    intro x hx
    rw [Set.uIcc_of_le (ht.le.trans htu)] at hx
    exact ⟨hx.1, hx.2.trans huT⟩
  have hsubt : ∀ x ∈ uIcc (0:ℝ) t, x ∈ Icc (0:ℝ) T := by
    intro x hx
    rw [Set.uIcc_of_le ht.le] at hx
    exact ⟨hx.1, hx.2.trans (htu.trans huT)⟩
  have hGeq : ∀ r ∈ Icc (0:ℝ) T, ∀ r' ∈ Icc (0:ℝ) T, G r r' = g r r' := fun r hr r' hr' => by
    rw [hGdef, hπid r hr, hπid r' hr']
  have eG : (∫ r in (0:ℝ)..t, ∫ r' in (0:ℝ)..u, G r r')
      = ∫ r in (0:ℝ)..t, ∫ r' in (0:ℝ)..u, g r r' :=
    intervalIntegral.integral_congr (fun r hr =>
      intervalIntegral.integral_congr (fun r' hr' => hGeq r (hsubt r hr) r' (hsubu r' hr')))
  have eI : (∫ r in (0:ℝ)..t, I' r) = ∫ r in (0:ℝ)..t, I r :=
    intervalIntegral.integral_congr (fun r hr => by
      rw [hI'def, hπid r (hsubt r hr)])
  have H := hcore
  rw [eG, eI] at H
  have hK : (2 * (C + C * (12 * T ^ (1/12 : ℝ) + 1)) + 4 * Real.pi * CI + C * (|Real.log T| + 1))
      * t * (1 + |Real.log t|)
      = (2 * (C + C * (12 * T ^ (1/12 : ℝ) + 1)) + 4 * Real.pi * CI + C * (|Real.log T| + 1))
        * (t * (1 + |Real.log t|)) := by ring
  rw [hK]
  exact H

end RieszChaos.ProofsB
