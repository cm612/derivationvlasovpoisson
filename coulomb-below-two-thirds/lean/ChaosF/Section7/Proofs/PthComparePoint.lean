module

public import ChaosF.Section7.Proofs.PthCompareTerms
public import ChaosF.Section7.Proofs.PthCompareParts
public import ChaosF.Section7.Proofs.PthCompareSymm
public import ChaosF.Section7.Proofs.PthWorkWeight

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

variable {N : ℕ} {F : Pred} {L : Restart N} {Z : ℝ → Config N} {U : Fin N → ℝ → Pos}
  {κ K c' Λ c : ℝ} {S₀ S : Finset (Fin N)}

private theorem pth_compare_two_rows (S : Finset (Fin N)) (i j : Fin N)
    (D Λ A x y : ℝ) (f g : Fin N → ℝ) (hD : D ≤ Λ)
    (h₁ : x ≤ D * (A * ∑ k ∈ (S.erase i).erase j, f k))
    (h₂ : y ≤ D * (A * ∑ k ∈ (S.erase j).erase i, g k))
    (hp : 0 ≤ A * ∑ k ∈ (S.erase i).erase j, (f k + g k)) :
    x + y ≤ Λ * (A * ∑ k ∈ (S.erase i).erase j, (f k + g k)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hD hp)
  rw [Finset.sum_add_distrib]
  rw [Finset.erase_right_comm (s := S) (a := j) (b := i)] at h₂
  simpa only [mul_add] using add_le_add h₁ h₂

private theorem pth_compare_regular (h : pth_comparison F L Z U κ K c' Λ c S₀ S)
    (b : Bool) (z : ℝ) (i : Fin N) (hi : i ∈ S) (j : Fin N) (hj : j ∈ S)
    (hij : i ≠ j) (hk : Kept F L Z K c' S (fun _ _ => False) i j)
    (hp : 0 ≤ pth_x_prop F L Z S b z i j) (he : 0 ≤ pth_x_err F L Z U S b z i j) :
    L.ℓ * (stepRem F L Z b S i j + pastDiff F L Z S i j) +
      L.ℓ * (stepRem F L Z b S j i + pastDiff F L Z S j i) ≤
      Λ * pth_x_prop F L Z S b z i j ∧
    L.ℓ * sufDiff F L Z U S i j + L.ℓ * sufDiff F L Z U S j i ≤
      Λ * pth_x_err F L Z U S b z i j := by
  have hk' := pth_compare_symm F L Z S K c' i j hk
  obtain ⟨D, d, _, hD, _, hs⟩ := h.step_regular
  obtain ⟨E, e, _, hE, _, hf⟩ := h.suffix_regular
  exact ⟨pth_compare_two_rows S i j D Λ _ _ _ _ _ hD
      (hs i hi j hj hij hk b) (hs j hj i hi hij.symm hk' b) hp,
    pth_compare_two_rows S i j E Λ _ _ _ _ _ hE
      (hf i hi j hj hij hk b) (hf j hj i hi hij.symm hk' b) he⟩

theorem pth_compare_point (h : pth_comparison F L Z U κ K c' Λ c S₀ S)
    (hab : L.I.a ≤ L.I.b) (hT : L.I.b ≤ L.T') (hl : 0 ≤ L.ℓ)
    (hZ : F.E.Solution Z) (b : Bool) (z : ℝ) (i : Fin N) (hi : i ∈ S)
    (j : Fin N) (hj : j ∈ S) (hij : i ≠ j) (hk : Kept F L Z K c' S (fun _ _ => False) i j)
    (hp : 0 ≤ pth_x_prop F L Z S b z i j) (he : 0 ≤ pth_x_err F L Z U S b z i j) :
    pth_work_sup F L Z U i j κ z b ≤ pth_x_cost F L Z U S κ Λ b z i j := by
  obtain ⟨hs, hf⟩ := pth_compare_regular h b z i hi j hj hij hk hp he
  obtain ⟨hsᵢ, hpᵢ, hfᵢ, _, _, _⟩ := pth_compare_parts F L Z U S b i j hab hT
  obtain ⟨hsⱼ, hpⱼ, hfⱼ, _, _, _⟩ := pth_compare_parts F L Z U S b j i hab hT
  obtain ⟨_, _, hD₀, hΛ, _, hpath⟩ := h.path_diff
  obtain ⟨hd₀, hd⟩ := pth_compare_direct F L Z U b κ z i j hab hZ
  have hstep₀ : 0 ≤ pth_x_omit_step F L Z S b z i j := by
    obtain ⟨_, _, _, hs₀, hp₀, _⟩ := pth_compare_parts F L Z U Sᶜ b i j hab hT
    obtain ⟨_, _, _, hs₁, hp₁, _⟩ := pth_compare_parts F L Z U Sᶜ b j i hab hT
    unfold pth_x_omit_step
    positivity
  have hsuf₀ : 0 ≤ pth_x_omit_suf F L Z U S b z i j := by
    obtain ⟨_, _, _, _, _, hf₀⟩ := pth_compare_parts F L Z U Sᶜ b i j hab hT
    obtain ⟨_, _, _, _, _, hf₁⟩ := pth_compare_parts F L Z U Sᶜ b j i hab hT
    unfold pth_x_omit_suf
    positivity
  have hpast : (if b then pastDiff F L Z Finset.univ i j + pastDiff F L Z Finset.univ j i else 0) ≤
      pastDiff F L Z Finset.univ i j + pastDiff F L Z Finset.univ j i := by
    obtain ⟨_, _, _, _, hx, _⟩ := pth_compare_parts F L Z U Finset.univ b i j hab hT
    obtain ⟨_, _, _, _, hy, _⟩ := pth_compare_parts F L Z U Finset.univ b j i hab hT
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true, le_refl]
    exact add_nonneg hx hy
  unfold pth_work_sup
  refine csSup_le ⟨0, mem_insert _ _⟩ ?_
  rintro x (rfl | ⟨t, ⟨ht, hv⟩, rfl⟩)
  · unfold pth_x_cost
    have hΛ₀ : 0 ≤ Λ := hD₀.trans hΛ
    positivity
  · have hbound := (hpath i hi j hj hij hk.2.1 t ht b).trans
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpast) hl)
        (mul_le_mul_of_nonneg_left (hd t ht hv) (by norm_num)))
    rw [hsᵢ, hsⱼ, hpᵢ, hpⱼ, hfᵢ, hfⱼ] at hbound
    unfold pth_x_cost pth_x_omit_suf pth_x_omit_step
    linarith only [hbound, hs, hf]

end ChaosF.Proofs
