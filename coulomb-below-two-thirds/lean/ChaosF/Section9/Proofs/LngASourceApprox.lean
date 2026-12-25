module

public import ChaosF.Section9.Proofs.LngAVisitGrid

/-! # Part F, Section 9: rounding a source list with its mesh bound -/

@[expose] public section

namespace ChaosF.Proofs

open S3 VisitTest Set Classical

private lemma lngA_source_cost_image (g : VisitTest → VisitTest) (Lst : Finset VisitTest)
    (hcost : ∀ τ ∈ Lst, 0 ≤ S9.cost (g τ)) :
    ∑ γ ∈ Lst.image g, S9.cost γ ≤ ∑ τ ∈ Lst, S9.cost (g τ) := by
  induction Lst using Finset.induction_on with
  | empty => simp
  | @insert τ Lst hτ ih =>
    have htail := ih (fun γ hγ => hcost γ (Finset.mem_insert_of_mem hγ))
    rw [Finset.image_insert, Finset.sum_insert hτ]
    by_cases hg : g τ ∈ Lst.image g
    · rw [Finset.insert_eq_of_mem hg]
      linarith [hcost τ (Finset.mem_insert_self _ _)]
    · rw [Finset.sum_insert hg]
      linarith

theorem lngA_source_approx {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {N : ℕ} (hN : 2 ≤ N) (P : S9.Pm) (D : Block N) (hφ : ReferenceFlow T pad f D.φ)
    (ht : D.t₀ ∈ Icc 0 T)
    (hH1 : 3 * sc S9.xT N ≤ 1) (hHpad : 3 * sc S9.xT N < pad)
    (hHg : max 1 Cf * (3 * sc S9.xT N) ≤ 1 / 21)
    (Lst : Finset VisitTest) (hL : ∀ τ ∈ Lst, S9.LOk P D τ)
    (d : ℝ) (hd : ∀ τ ∈ Lst, τ.B / τ.U ≤ d / 2) :
    ∃ σ : Finset VisitTest, σ ⊆ lngA_long_grid D.φ D.t₀ (sc S9.xT N) N P.m ∧
      (∀ γ ∈ σ, γ.B / γ.U ≤ d) ∧ σ.card ≤ Lst.card ∧ ∑ γ ∈ σ, S9.cost γ ≤ 16 * ∑ τ ∈ Lst, S9.cost τ ∧
      ∀ τ ∈ Lst, ∃ γ ∈ σ, ∀ u z, τ.Hit D.φ D.t₀ (P.Lv N) u z →
        γ.Hit D.φ D.t₀ (P.Lv N + 1) u z := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hK : 0 < P.Lv N := Real.rpow_pos_of_pos hN0 _
  have hH0 : 0 ≤ sc S9.xT N := (Real.rpow_pos_of_pos hN0 _).le
  have hround (τ : VisitTest) (hτ : τ ∈ Lst) :
      ∃ γ ∈ lngA_long_grid D.φ D.t₀ (sc S9.xT N) N P.m,
        (∀ u z, τ.Hit D.φ D.t₀ (P.Lv N) u z → γ.Hit D.φ D.t₀ (P.Lv N + 1) u z) ∧
        0 ≤ S9.cost γ ∧ S9.cost γ ≤ 16 * S9.cost τ ∧ γ.B / γ.U ≤ d := by
    have hok := hL τ hτ
    have ht' : lngA_GridOk D.φ D.t₀ (sc S9.xT N) N P.m τ := ⟨hok.path, hok.slab, hok.mesh, hok.poly⟩
    obtain ⟨γ, hγ, hhit, _, hl, _, hb, hu0, hu, _, _, _, _⟩ :=
      lngA_long_grid_approx hf hφ ht hN hK hH1 hHpad hHg hH0 τ ht'
    obtain ⟨htl, htu, _⟩ := lngA_grid_ok_facts hN ht'
    obtain ⟨hgl, hgu, hgb⟩ := lngA_grid_ok_facts hN (lngA_long_grid_mem_ok hγ)
    refine ⟨γ, hγ, hhit, by unfold S9.cost; positivity, ?_, ?_⟩
    swap
    · refine (div_le_div_of_nonneg_left hgb.le htu hu0).trans ?_
      have h := div_le_div_of_nonneg_right hb htu.le
      rw [mul_div_assoc] at h
      linarith only [h,hd τ hτ]
    unfold S9.cost
    calc
      _ ≤ ((2 * τ.len) * (2 * τ.U)) * (2 * τ.B) ^ 2 :=
        mul_le_mul (mul_le_mul hl hu hgu.le (by positivity))
          (pow_le_pow_left₀ hgb.le hb _) (sq_nonneg _) (by positivity)
      _ = _ := by ring
  choose g hg using hround
  let G (τ : VisitTest) := if h : τ ∈ Lst then g τ h else τ
  have hG (τ : VisitTest) (hτ : τ ∈ Lst) := hg τ hτ
  have hG_eq (τ : VisitTest) (hτ : τ ∈ Lst) : G τ = g τ hτ := dif_pos hτ
  refine ⟨Lst.image G, ?_, ?_, Finset.card_image_le, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hγ
    rw [hG_eq τ hτ]
    exact (hG τ hτ).1
  · intro γ hγ
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hγ
    rw [hG_eq τ hτ]
    exact (hG τ hτ).2.2.2.2
  · calc
      _ ≤ ∑ τ ∈ Lst, S9.cost (G τ) :=
        lngA_source_cost_image G Lst (fun τ hτ => (hG_eq τ hτ).symm ▸ (hG τ hτ).2.2.1)
      _ ≤ ∑ τ ∈ Lst, 16 * S9.cost τ :=
        Finset.sum_le_sum (fun τ hτ => (hG_eq τ hτ).symm ▸ (hG τ hτ).2.2.2.1)
      _ = _ := (Finset.mul_sum ..).symm
  · intro τ hτ
    refine ⟨G τ, Finset.mem_image.mpr ⟨τ, hτ, rfl⟩, ?_⟩
    rw [hG_eq τ hτ]
    exact (hG τ hτ).2.1

end ChaosF.Proofs
