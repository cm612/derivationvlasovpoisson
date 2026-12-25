module

public import ChaosF.Section6.Proofs.NotCandidate

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs

/-- The reference-path offset comparison extends to the wider
source ball used in the inverse-function argument. -/
theorem signed_incr_wide_shift_bound {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ  →  ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (Zh : Config N) (ξ : Fin N  →  Pos)
    (B : ℝ) (hB : 0 ≤ B) (hξ : ∀ l, ‖ξ l‖ ≤ B) (i j : Fin N) :
    ∀ t  ∈  Icc F.α F.θ, ‖F.rel s (shift Zh ξ) i j t-F.rel s Zh i j t‖ ≤ 4*(B*scRf N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  intro t ht
  have htime : |t-s| ≤ scTau N := abs_le.mpr ⟨by linarith [ht.1,h.mem.2,h.ok.length],by linarith [ht.2,h.mem.1,h.ok.length]⟩
  have ht' : t ∈ Icc 0 T := ⟨h.ok.start.trans ht.1,by rw [←h.time]; exact ht.2.trans h.ok.stop⟩
  have hs' : s ∈ Icc 0 T := ⟨h.ok.start.trans h.mem.1,by rw [←h.time]; exact h.mem.2.trans h.ok.stop⟩
  have h1 (k : Fin N) : ‖(shift Zh ξ) k-Zh k‖ ≤ B*scRf N := by
    rw [Prod.norm_def]
    simp only [shift,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_of_nonneg hR.le]
    exact max_le ((mul_le_mul_of_nonneg_left (hξ k) hR.le).trans_eq (mul_comm _ _)) (mul_nonneg hB hR.le)
  have h2 (k : Fin N) : ‖F.path s (shift Zh ξ) k t-F.path s Zh k t‖ ≤ 2*(B*scRf N) := by
    have hh := nc_phase_propagation T pad Cf cf F.E h.env h.time s t hs' ht' ((shift Zh ξ) k) (Zh k)
    refine hh.trans ?_
    have he := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime (by positivity : 0 ≤ max 1 Cf))).trans hexp
    exact (mul_le_mul (h1 k) he (by positivity) (mul_nonneg hB hR.le)).trans_eq (by ring)
  unfold Pred.rel
  rw [show F.path s (shift Zh ξ) i t - F.path s (shift Zh ξ) j t -
      (F.path s Zh i t - F.path s Zh j t) =
      (F.path s (shift Zh ξ) i t - F.path s Zh i t) -
      (F.path s (shift Zh ξ) j t - F.path s Zh j t) by abel]
  exact (norm_sub_le _ _).trans (by linarith [h2 i,h2 j])

end ChaosF.S7
