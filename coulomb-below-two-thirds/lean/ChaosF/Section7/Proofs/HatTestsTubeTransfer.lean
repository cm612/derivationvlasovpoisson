module

public import ChaosF.Section7.Proofs.HatTestsVisitGeometry

/-! # The ordinary receiver tube restricts the corresponding hatted mark -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7

/-- Only the receiver mark is moved here; the prescribed reference
path and the physical encounter time are unchanged. -/
theorem hat_tests_hits_coarsen {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hR : 0 ≤ scRf N) (Zh : Config N) (ξ : Fin N → Pos) (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    (w : Phase) (r u a b : ℝ) (ha : F.α ≤ a) (hb : b ≤ F.θ) (i : Fin N) :
    Hits F L false (shift Zh ξ) w r u a b i →
      Hits F L false Zh w (r+2*scRf N) (u+2*scRf N) a b i := by
  rintro ⟨t,ht,hd,hv⟩
  let s := L.I.a
  let Z := shift Zh ξ
  have htime : t ∈ Icc F.α F.θ := ⟨ha.trans ht.1,ht.2.trans hb⟩
  have hwin {v : ℝ} (hv : v ∈ Icc F.α F.θ) : v ∈ Icc 0 T := by
    rw [← h.time]
    exact ⟨h.ok.start.trans hv.1,hv.2.trans h.ok.stop⟩
  have hlen : |t-s| ≤ scTau N := by
    have hs := h.mem
    rw [abs_le]
    constructor <;> linarith [htime.1,htime.2,hs.1,hs.2,h.ok.length]
  have hE : Real.exp (max 1 Cf*|t-s|) ≤ 2 :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlen (by positivity))).trans hexp
  have hinit : ‖Zh i-Z i‖ ≤ scRf N := by
    have he : Zh i-Z i = (scRf N • ξ i,0) := by unfold Z shift; ext <;> simp <;> abel
    rw [he,Prod.norm_def,norm_smul,Real.norm_of_nonneg hR,norm_zero,max_eq_left (by positivity)]
    exact mul_le_of_le_one_right hR (hξ i)
  have H := nc_phase_propagation T pad Cf cf F.E h.env h.time s t (hwin h.mem) (hwin htime) (Zh i) (Z i)
  have hmove : ‖F.E.φ t s (Zh i)-F.E.φ t s (Z i)‖ ≤ 2*scRf N :=
    H.trans ((mul_le_mul hinit hE (Real.exp_nonneg _) hR).trans_eq (by ring))
  have hpos := (norm_fst_le _).trans hmove
  have hvel := (norm_snd_le _).trans hmove
  change ‖(F.E.φ t s (Zh i)).1-(F.E.φ t s (Z i)).1‖ ≤ _ at hpos
  change ‖(F.E.φ t s (Zh i)).2-(F.E.φ t s (Z i)).2‖ ≤ _ at hvel
  refine ⟨t,ht,?_ ,?_⟩
  · change ‖(F.E.φ t s (Zh i)).1-(F.E.φ t s w).1‖ ≤ _
    change ‖(F.E.φ t s (Z i)).1-(F.E.φ t s w).1‖ ≤ _ at hd
    have H' := norm_add_le ((F.E.φ t s (Zh i)).1-(F.E.φ t s (Z i)).1)
      ((F.E.φ t s (Z i)).1-(F.E.φ t s w).1)
    rw [sub_add_sub_cancel] at H'
    exact H'.trans (by linarith)
  · change ‖(F.E.φ t s (Zh i)).2-(F.E.φ t s w).2‖ ≤ _
    change ‖(F.E.φ t s (Z i)).2-(F.E.φ t s w).2‖ ≤ _ at hv
    have H' := norm_add_le ((F.E.φ t s (Zh i)).2-(F.E.φ t s (Z i)).2)
      ((F.E.φ t s (Z i)).2-(F.E.φ t s w).2)
    rw [sub_add_sub_cancel] at H'
    exact H'.trans (by linarith)

end ChaosF.Proofs
