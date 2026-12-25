module

public import ChaosF.Section7.Proofs.MkrCaseC
public import ChaosF.Section6.Proofs.PairCap
public import ChaosF.Section6.Proofs.CanonShift
public import ChaosF.Section6.Proofs.InitialMeas
public import ChaosF.Section6.Proofs.XvalMeas

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set S6 Finset Classical ChaosF.Proofs
open scoped ENNReal

/-- The canonical predictor sum with a general profile is measurable in the array. -/
theorem mkr_pi_meas (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) {N : ℕ} (s : ℝ)
    {F : Pred} (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) (m : ℕ)
    (E : ℝ → ℝ) (hE : ∀ t, 0 ≤ E t ∧ E t ≤ 1) (t₁ t₂ : ℝ) (h₁ : s ≤ t₁) (h₂ : t₂ ≤ F.θ) :
    Measurable (fun Z : Config N => F.Pi s Z E (Icc t₁ t₂) (F.canon s Z A m)) := by
  have hFP : F.P.Ok := h.prof.symm ▸ hP
  have hpadpos := h.env.data.pad_pos
  have hwin : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := by
    intro t ht
    exact ⟨by linarith [ht.1,h.ok.start], by linarith [ht.2,h.ok.stop]⟩
  have hmask (i j : Fin N) : MeasurableSet {Z : Config N | i∈F.canon s Z A m ∧ j∈F.canon s Z A m ∧ i<j} := by
    by_cases hh : i<j
    · have he : {Z : Config N | i∈F.canon s Z A m ∧ j∈F.canon s Z A m ∧ i<j} =
          {Z | i∈F.canon s Z A m} ∩ {Z | j∈F.canon s Z A m} := by ext Z; simp [hh]
      rw [he]
      exact (initial_canon_meas s A P Bs T pad Cf cf h hpad m i).inter (initial_canon_meas s A P Bs T pad Cf cf h hpad m j)
    · have he : {Z : Config N | i∈F.canon s Z A m ∧ j∈F.canon s Z A m ∧ i<j} = ∅ := by ext Z; simp [hh]
      rw [he]; exact MeasurableSet.empty
  have he (Z : Config N) : F.Pi s Z E (Icc t₁ t₂) (F.canon s Z A m) =
      ∑ i : Fin N, ∑ j : Fin N, if i∈F.canon s Z A m ∧ j∈F.canon s Z A m ∧ i<j then
        F.mult s Z i j * F.mark s Z E i j * F.work s Z (Icc t₁ t₂) i j else 0 := by
    unfold Pred.Pi
    rw [show F.canon s Z A m = univ.filter (fun i => i∈F.canon s Z A m) by ext i; simp]
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i∈F.canon s Z A m
    · simp only [mem_filter,Finset.mem_univ,true_and,hi,if_true]
      rw [filter_filter,sum_filter]
    · simp [hi]
  simp_rw [he]
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  refine Measurable.ite (hmask i j) ?_ measurable_const
  exact (((xv_mult_meas s i j P Bs T pad Cf cf h hFP).mul
    (marker_measurable F h.env hFP (hwin h.mem) hwin E hE i j)).mul
    (xv_work_meas s i j P Bs T pad Cf cf h hFP t₁ t₂ h₁ h₂))

/-- Deterministic bound for the pairs of the canonical list outside the coarse list `S`. -/
theorem mkr_outside (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ (Zh : Config N) (ξ : Fin N → Pos), (∀ l, ‖ξ l‖ ≤ 1) → ∀ (E : ℝ → ℝ), (∀ t, 0 ≤ E t ∧ E t ≤ 1) →
      ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → ∀ S : Finset (Fin N), S ⊆ F.canon s Zh (A+4) m₁ →
        |F.Pi s (shift Zh ξ) E (Icc t₁ t₂) (F.canon s (shift Zh ξ) A m₁) - F.Pi s (shift Zh ξ) E (Icc t₁ t₂) S|
          ≤ C * ((Sᶜ.card : ℕ) : ℝ) * sStar2 F.E N := by
  obtain ⟨C, hC, N₁, hcap⟩ := pair_cap_proof P hP Bs T pad Cf cf A hA m₁
  obtain ⟨N₂, hsh⟩ := canon_shift_proof P hP Bs T pad Cf cf A hA m₁
  refine ⟨C, hC, max N₁ N₂, fun F N s hN h Zh ξ hξ E hE t₁ t₂ h₁ h₂ h₃ S hS => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) hN
  set S' := F.canon s (shift Zh ξ) A m₁ with hS'
  have hSS' : S ⊆ S' := hS.trans ((hsh F N s hN2 h Zh ξ hξ).2.1)
  have hpair := (hcap F N s hN1 h (shift Zh ξ) E hE t₁ t₂ h₁ h₂ h₃ (S' \ S)).2
  have hdiff : S' \ (S' \ S) = S := Finset.sdiff_sdiff_eq_self hSS'
  rw [hdiff] at hpair
  have hQ : (S' \ S).card ≤ Sᶜ.card :=
    Finset.card_le_card (fun x hx => by
      simp only [Finset.mem_sdiff] at hx
      simp only [Finset.mem_compl]
      exact hx.2)
  have hcard : ((S' \ S).card : ℝ) ≤ ((Sᶜ.card : ℕ) : ℝ) := by exact_mod_cast hQ
  have hx : 0 ≤ sStar2 F.E N := by unfold sStar2 charge Env.ε coreRadius; positivity
  have hC' : 0 ≤ C := hC.le
  calc _ ≤ C * ((S' \ S).card : ℝ) * sStar2 F.E N := hpair
    _ ≤ C * ((Sᶜ.card : ℕ) : ℝ) * sStar2 F.E N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hC') hx

end ChaosF.S7
