module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section3.Proofs.RegBasicRef

/-! # Part F, Section 9: physical and reference motion on a long block (L10020–10082) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block ref)
open Set

variable {T pad : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}

private lemma lngB_pad_pos (D : Block N) (hD : S9.Physical D T pad f) (hpad : D.tf < pad) :
    0 < pad :=
  hD.range.1.trans_lt hpad

private lemma lngB_t0_mem (D : Block N) (hD : S9.Physical D T pad f) (hpad : D.tf < pad) :
    D.t₀ ∈ paddedWindow T pad := by
  have hp := lngB_pad_pos D hD hpad
  exact ⟨by linarith [hD.start.1], by linarith [hD.start.2]⟩

lemma lngB_shift_mem (D : Block N) (hD : S9.Physical D T pad f) (hpad : D.tf < pad)
    {x : ℝ} (hx : x ∈ Icc 0 D.tf) : D.t₀ + x ∈ paddedWindow T pad := by
  have hp := lngB_pad_pos D hD hpad
  exact ⟨by linarith [hD.start.1, hx.1], by linarith [hD.start.2, hx.2]⟩

lemma lngB_bar_zero (D : Block N) (hD : S9.Physical D T pad f) (hpad : D.tf < pad) (j : Fin N) :
    D.bar 0 j = D.γ 0 j := by
  unfold Block.bar ref
  rw [add_zero]
  exact hD.flow.self D.t₀ (lngB_t0_mem D hD hpad) _

lemma lngB_bar_deriv (D : Block N) (hD : S9.Physical D T pad f) (hpad : D.tf < pad)
    (j : Fin N) {x : ℝ} (hx : x ∈ Icc 0 D.tf) :
    HasDerivAt (fun u => D.bar u j) ((D.bar x j).2, E f (D.t₀ + x) (D.bar x j).1) x := by
  have h := hD.flow.deriv D.t₀ (lngB_t0_mem D hD hpad) (D.t₀ + x) (lngB_shift_mem D hD hpad hx) (D.γ 0 j)
  have hadd : HasDerivAt (fun u : ℝ => D.t₀ + u) 1 x := by
    simpa using (hasDerivAt_id x).const_add D.t₀
  simpa [Function.comp_def, Block.bar, ref] using h.scomp x hadd

lemma lngB_pos_le (D : Block N) (hD : S9.Physical D T pad f) (hpad : D.tf < pad)
    {u : ℝ} (hu : u ∈ Icc 0 D.tf) (j : Fin N) {A : ℝ}
    (hA : ∀ x ∈ Icc 0 u, ‖(D.γ x j).2 - (D.bar x j).2‖ ≤ A) :
    ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ u * A := by
  have hder : ∀ x ∈ Icc 0 u, HasDerivWithinAt (fun y => (D.γ y j).1 - (D.bar y j).1)
      ((D.γ x j).2 - (D.bar x j).2) (Icc 0 u) x := by
    intro x hx
    have hxT : x ∈ Icc 0 D.tf := ⟨hx.1, hx.2.trans hu.2⟩
    have hp := (hD.system.position j (Finset.mem_univ _) x hxT).mono (Icc_subset_Icc_right hu.2)
    have hb := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x
      (lngB_bar_deriv D hD hpad j hxT)
    exact hp.sub hb.hasDerivWithinAt
  have h0 : (0 : ℝ) ∈ Icc 0 u := ⟨le_rfl, hu.1⟩
  have hu' : u ∈ Icc 0 u := ⟨hu.1, le_rfl⟩
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hA (convex_Icc 0 u) h0 hu'
  rw [lngB_bar_zero D hD hpad j, sub_self, sub_zero, sub_zero, Real.norm_of_nonneg hu.1] at key
  exact (mul_comm A u) ▸ key

lemma lngB_bar_vel_change {Cf cf : ℝ} (D : Block N) (hD : S9.Physical D T pad f) (hpad : D.tf < pad)
    (hC : ChaosData T pad Cf cf f) (j : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf) :
    ‖(D.bar u j).2 - (D.bar 0 j).2‖ ≤ Cf * u := by
  have hder : ∀ x ∈ Icc 0 u, HasDerivWithinAt (fun y => (D.bar y j).2) (E f (D.t₀ + x) (D.bar x j).1)
      (Icc 0 u) x := by
    intro x hx
    exact ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x
      (lngB_bar_deriv D hD hpad j ⟨hx.1, hx.2.trans hu.2⟩)).hasDerivWithinAt
  have hbound : ∀ x ∈ Icc 0 u, ‖E f (D.t₀ + x) (D.bar x j).1‖ ≤ Cf := fun x hx =>
    rg_E_bound hC (lngB_shift_mem D hD hpad ⟨hx.1, hx.2.trans hu.2⟩) _
  have h0 : (0 : ℝ) ∈ Icc 0 u := ⟨le_rfl, hu.1⟩
  have hu' : u ∈ Icc 0 u := ⟨hu.1, le_rfl⟩
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound (convex_Icc 0 u) h0 hu'
  rwa [sub_zero, Real.norm_of_nonneg hu.1] at key

#print axioms lngB_pos_le
#print axioms lngB_bar_vel_change

end ChaosF.Proofs
