module

public import RieszChaos.ProofsB.M3.SpatialScale
public import RieszChaos.ProofsB.M3.SpatialScaleBack
public import RieszChaos.ProofsB.M3.PointSym
public import RieszChaos.ProofsB.M3.Majorant

@[expose] public section

namespace RieszChaos.ProofsB

open Set

/-- Conditional fixed-time spatial and mixed jets of the flowed shell. -/
theorem mthree_spatial_flow_shell_of_jets {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ s ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) 1, ContDiff ℝ 3 (Φ (s + u) s))
    (hJ : ∀ s ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      ∀ z, ‖iteratedFDeriv ℝ k (Φ (s + u) s) z‖ ≤ C)
    (hV : ∀ s ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      ∀ x v, ‖iteratedFDeriv ℝ k (fun w : Pos => (Φ (s + u) s (x, w)).1) v‖ ≤ C * u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r h s u : ℝ, 0 < r → r ≤ h → h ≤ 1 →
      s ∈ Icc (0 : ℝ) T → u ∈ Icc (0 : ℝ) h → ∀ x y : Phase,
      let p := fun z => shellSymmetrisedKernel α χ r f (s + u) (Φ (s + u) s z) (Φ (s + u) s y)
      let g := fun v : Pos => fderiv ℝ (fun a : Pos => p (a, v)) x.1
      ContDiff ℝ 3 p ∧
      ‖p x‖ ≤ r * mthree_spatial_bound α B r Φ s x y u ∧
      ‖g x.2‖ ≤ mthree_spatial_bound α B r Φ s x y u ∧
      ‖fderiv ℝ g x.2‖ ≤ (2 * (h / r)) * mthree_spatial_bound α B r Φ s x y u := by
  obtain ⟨D, hD, hpoint⟩ :=
    mthree_point_shell_jets (E := Phase) hf hχ (show 0 ≤ 13 * C by positivity)
  refine ⟨4 * D, by positivity, ?_⟩
  intro r h s u hr hrh hh hs hu x y
  let l := r + u
  let F := Φ (s + u) s
  have hl : 0 < l := add_pos_of_pos_of_nonneg hr hu.1
  have hrl : r ≤ l := le_add_of_nonneg_right hu.1
  have hlh : l ≤ 2 * h := by dsimp [l]; linarith [hu.2]
  have hu₁ : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hh⟩
  have ht : s + u ∈ profileTimeInterval T := ⟨add_nonneg hs.1 hu.1, add_le_add hs.2 hu₁.2⟩
  let a : Phase → Phase := fun q => F (x + (l • q.1, q.2))
  let b : Phase → Phase := fun _ => F y
  let p : Phase → ℝ := fun z => shellSymmetrisedKernel α χ r f (s + u) (F z) (F y)
  let P : Phase → ℝ := fun q => p (x + (l • q.1, q.2))
  let g (v : Pos) := fderiv ℝ (fun z : Pos => p (z, v)) x.1
  let Y := r ^ (-α) * (if ‖(F x).1 - (F y).1‖ ≤ 2 * r then 1 else 0 : ℝ) + r ^ (3 - α)
  let B := mthree_spatial_bound α (4 * D) r Φ s x y u
  have hY : 0 ≤ Y := by dsimp [Y]; split <;> positivity
  have hx0 : x + (l • (0 : Phase).1, (0 : Phase).2) = x := by
    change x + (l • (0 : Pos), (0 : Pos)) = x
    rw [smul_zero, show ((0 : Pos), (0 : Pos)) = (0 : Phase) from rfl, add_zero]
  have ha0 : a 0 = F x := congrArg F hx0
  obtain ⟨ha, haJ⟩ := mthree_spatial_scale_jets (hF s hs u hu₁) hC hr (hrh.trans hh) hu.1 hu₁.2
    (hJ s hs u hu₁) (hV s hs u hu₁) x
  have hbJ (k : ℕ) (hk : 1 ≤ k) : iteratedFDeriv ℝ k b 0 = 0 :=
    congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Phase) (by omega) (F y)) 0
  have hbX (k : ℕ) (hk : 1 ≤ k) : iteratedFDeriv ℝ k (fun q => (b q).1) 0 = 0 :=
    congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Phase) (by omega) (F y).1) 0
  obtain ⟨hPc, hPJ⟩ := hpoint r l (s + u) hr hl.le ht a b 0 ha contDiff_const
    (fun k hk hk' => (haJ k hk hk').1.trans (by linarith))
    (fun k hk _ => by rw [hbJ k hk, norm_zero]; positivity)
    (fun k hk hk' => (haJ k hk hk').2)
    (fun k hk _ => by rw [hbX k hk, norm_zero]; positivity)
  have hP : ContDiff ℝ 3 P := hPc
  have hPjet (k : ℕ) (hk : k ≤ 3) : ‖iteratedFDeriv ℝ k P 0‖ ≤ D * ((r + l) / r) ^ k * Y := by
    simpa only [ha0, b, Y] using hPJ k hk
  have hp : ContDiff ℝ 3 p := by
    let I := fun q : Phase => mthree_spatial_scale_map l⁻¹ (q - x)
    have hI : ContDiff ℝ 3 I := (mthree_spatial_scale_map l⁻¹).contDiff.comp
      (contDiff_id.sub contDiff_const)
    have hId : p = P ∘ I := by
      funext q
      change p q = p (x + mthree_spatial_scale_map l (mthree_spatial_scale_map l⁻¹ (q - x)))
      have hInv (w : Phase) : mthree_spatial_scale_map l (mthree_spatial_scale_map l⁻¹ w) = w := by
        simp [smul_smul, mul_inv_cancel₀ hl.ne']
      rw [hInv]
      congr 1
      abel
    rw [hId]
    exact hP.comp hI
  have hB : r * B = 4 * D * Y := by
    symm
    simpa only [mthree_major, pow_zero, mul_one, F, Y, B] using
      mthree_major_zero (α := α) (C := 4 * D) hr Φ s x y u
  have hB' : (4 * D * Y) / r = B := by rw [← hB]; exact mul_div_cancel_left₀ _ hr.ne'
  have hfac : (r + l) / r ≤ 2 * l / r := by
    apply div_le_div_of_nonneg_right _ hr.le
    linarith
  obtain ⟨hg, hg'⟩ := mthree_spatial_scale_back hp x hl
  change ContDiff ℝ 3 p ∧ ‖p x‖ ≤ r * B ∧ ‖g x.2‖ ≤ B ∧
    ‖fderiv ℝ g x.2‖ ≤ (2 * (h / r)) * B
  refine ⟨hp, ?_, ?_, ?_⟩
  · have h0 : ‖p x‖ ≤ D * Y := by
      have hp0 : P 0 = p x := congrArg p hx0
      simpa only [norm_iteratedFDeriv_zero, hp0, pow_zero, mul_one] using hPjet 0 (by decide)
    rw [hB]
    exact h0.trans (mul_le_mul_of_nonneg_right (by linarith) hY)
  · refine hg.trans ((div_le_div_of_nonneg_right (hPjet 1 (by decide)) hl.le).trans ?_)
    rw [pow_one]
    calc
      _ ≤ (D * (2 * l / r) * Y) / l := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hD) hY) hl.le
      _ = (2 * D * Y) / r := by field_simp
      _ ≤ (4 * D * Y) / r := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hY) hr.le
      _ = B := hB'
  · refine hg'.trans ((div_le_div_of_nonneg_right (hPjet 2 (by decide)) hl.le).trans ?_)
    calc
      _ ≤ (D * (2 * l / r) ^ 2 * Y) / l := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfac 2) hD) hY) hl.le
      _ = (l / r) * ((4 * D * Y) / r) := by field_simp; ring
      _ = (l / r) * B := by rw [hB']
      _ ≤ _ := by
        have hB0 : 0 ≤ B := by rw [← hB']; positivity
        exact mul_le_mul_of_nonneg_right (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlh hr.le) hB0

end RieszChaos.ProofsB
