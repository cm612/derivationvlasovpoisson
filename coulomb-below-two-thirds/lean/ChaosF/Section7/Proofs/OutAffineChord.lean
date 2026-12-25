module

public import ChaosF.Section7.Proofs.OutAffineMax
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # The chord criterion for the corrected upper envelope -/

@[expose] public section

namespace ChaosF.Proofs

open Filter Set
open scoped Topology

/-- An upper envelope with a nonnegative second derivative on a touching branch at
each interior point lies below every affine majorant of its endpoints. -/
theorem out_affine_chord {F : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn F (Icc a b))
    (ht : ∀ x ∈ Ioo a b, ∃ f f' : ℝ → ℝ, ∃ A : ℝ, 0 ≤ A ∧ f x = F x ∧
      (∀ᶠ t in 𝓝 x, f t ≤ F t) ∧ (∀ᶠ t in 𝓝 x, HasDerivAt f (f' t) t) ∧
        HasDerivAt f' A x)
    (l m : ℝ) (ha : F a ≤ l * a + m) (hb : F b ≤ l * b + m) :
    ∀ x ∈ Icc a b, F x ≤ l * x + m := by
  intro x hx
  by_contra! hxF
  have hxi : x ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
    · intro h
      exact hxF.not_ge (h ▸ ha)
    · intro h
      exact hxF.not_ge (h.symm ▸ hb)
  let D := (x - a) * (b - x)
  have hD : 0 < D := mul_pos (sub_pos.mpr hxi.1) (sub_pos.mpr hxi.2)
  let ε := (F x - (l * x + m)) / (2 * D)
  have hε : 0 < ε := div_pos (sub_pos.mpr hxF) (mul_pos (by norm_num) hD)
  have hεD : ε * D = (F x - (l * x + m)) / 2 := by
    dsimp only [ε]
    field_simp [hD.ne']
  let P := fun t => l * t + m + ε * ((t - a) * (b - t))
  let P' := fun t => l + ε * (a + b - 2 * t)
  let H := fun t => F t - P t
  have hP (t : ℝ) : HasDerivAt P (P' t) t := by
    have h := hasDerivAt_id' t
    convert ((h.const_mul l).add_const m).add
      (((h.sub_const a).mul (h.const_sub b)).const_mul ε) using 1 <;> dsimp [P, P'] <;> ring
  have hP' (t : ℝ) : HasDerivAt P' (-2 * ε) t := by
    convert (((hasDerivAt_id' t).const_mul 2).const_sub (a + b)).const_mul ε |>.const_add l
      using 1 <;> ring
  have hH : ContinuousOn H (Icc a b) := hc.sub
    (fun t _ => (hP t).continuousAt.continuousWithinAt)
  have hHx : 0 < H x := by
    change 0 < F x - (l * x + m + ε * D)
    rw [hεD]
    linarith
  have hHa : H a ≤ 0 := by simpa [H, P, sub_nonpos] using ha
  have hHb : H b ≤ 0 := by simpa [H, P, sub_nonpos] using hb
  obtain ⟨y, hy, hymax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hH
  have hHy : 0 < H y := hHx.trans_le (hymax hx)
  have hyi : y ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩
    · intro h
      exact hHy.not_ge (h ▸ hHa)
    · intro h
      exact hHy.not_ge (h.symm ▸ hHb)
  have hloc : IsLocalMax H y := by
    filter_upwards [Ioo_mem_nhds hyi.1 hyi.2] with t ht'
    exact hymax (Ioo_subset_Icc_self ht')
  obtain ⟨f, f', A, hA, he, hle, hd, hdd⟩ := ht y hyi
  have hbranch : ∀ᶠ t in 𝓝 y, f t - P t ≤ H t :=
    hle.mono (fun t ht' => sub_le_sub_right ht' (P t))
  have hderiv : ∀ᶠ t in 𝓝 y, HasDerivAt (fun s => f s - P s) (f' t - P' t) t :=
    hd.mono (fun t ht' => ht'.sub (hP t))
  have hneg := out_affine_contact hloc (show f y - P y = H y by simp [H, he])
    hbranch hderiv (hdd.sub (hP' y))
  linarith

end ChaosF.Proofs
