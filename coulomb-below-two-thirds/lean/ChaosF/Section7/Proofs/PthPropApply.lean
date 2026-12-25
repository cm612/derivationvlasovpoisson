module

public import ChaosF.Section7.Proofs.PthPropExclude
public import ChaosF.Section7.Proofs.PthPropEstimate
public import ChaosF.Section7.Proofs.PthCompareSymm

/-! # Propagating the deviation at fixed path parameters -/

@[expose] public section

namespace ChaosF.Proofs

open Classical S6 S7 Set

variable {N : ℕ} {F : Pred} {L : Restart N} {Z : ℝ → Config N} {U : Fin N → ℝ → Pos}
  {κ K c' Λ c : ℝ} {S₀ S : Finset (Fin N)} {χ : ℝ → ℝ}

theorem pth_prop_apply {Λ₀ Λ₁ C D A a d c₀ : ℝ} {m₁ : ℕ}
    (hN : 2 ≤ N) (ht : L.I.InTime F.E.T) (hp : F.P.Ok) (hK : 1 ≤ K)
    (hc : 0 ≤ C) (hcΛ : C ≤ Λ) (hr : 1 ≤ D) (hΛ : Λ₁ ≤ D)
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (ho : pth_together (pth_prop_endpoint χ) (pth_prop_middle χ) F L Z U κ K c' A a S₀ S)
    (h2 : 2 ≤ (N:ℝ)^d) (hd : 2*d ≤ a)
    (habs : 26*C*D*tiny L (min (1/100) (min c a)) ≤ tiny L d)
    (href : ∀ b, let X := Z (L.I.from' b)
      DevBound F L b X C S₀ (pth_prop_sl F L Z S₀) ∧
      ∀ i ∈ S, ∀ e : ℝ, 0 ≤ e → dvv F L Z i ≤ C *
        (extA F L χ b X i + e + matT F L b X L.I.d S₀ (dvv F L Z) i +
        ∑ l ∈ S₀.erase i, bn F L b X S₀ i l + pth_prop_miss F L Z χ S₀ i)) :
    SmallUpTo F L Z U κ K c' (2*A) d S (pth_x_prop F L Z S) := by
  have hl := h.ok.level
  obtain ⟨hh,hℓ,_,_⟩ := pth_regular_flow_scales hN L hl
  obtain ⟨Q,hQ,hcheap,hterms⟩ :=
    pth_prop_exclude hp h.ok hN hh.le (hh.le.trans hℓ) h2 hd ho
  let R := Kept F L Z K c' S Q
  have hR (i j) (hr : R i j) : R j i := by
    have hji := pth_compare_symm F L Z S K c' i j ⟨id,hr.2⟩
    exact ⟨fun hq => hr.1 (hQ j i hq),hji.2⟩
  refine ⟨Q,hQ,hcheap,?_⟩
  intro b z hz
  have hdir (i j) (hr : R i j) :=
    (le_mul_of_one_le_left (show 0 ≤ scRdir N by unfold scRdir scRf powScale; positivity) hK).trans
      (hr.2.2.direct b)
  obtain ⟨hs,hi⟩ := href b
  have hdev : DevBound F L b (Z (L.I.from' b)) Λ S₀ (pth_prop_sl F L Z S₀) := by
    refine ⟨hs.nonneg,hs.square.trans (mul_le_mul_of_nonneg_right hcΛ hh.le),?_⟩
    intro i hi₀
    have hB := pth_prop_bn_nonneg F L b (Z (L.I.from' b)) S₀ ht hh hN i
    refine (hs.edges i hi₀).trans (mul_le_mul_of_nonneg_right hcΛ
      (add_nonneg (mul_nonneg hh.le (add_nonneg hh.le ?_)) (Finset.sum_nonneg fun j _ => hB j)))
    unfold a0 scD likelihoodScale charge
    positivity
  have hda : min (1/100:ℝ) (min c a) ≤ a := (min_le_right _ _).trans (min_le_right _ _)
  have hdc : min (1/100:ℝ) (min c a) ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨hsi,hth⟩ := hterms b z hz
  have hm := pth_tiny_mono (L := L) hN hh.le hda
  refine (pth_prop_estimate hN ht hl hc hr hΛ hdc (min_le_left _ _) b z hz
    (h.tests b) hdev ?_ R hR hdir (hsi.trans hm) (hth.trans hm)).trans habs
  intro i hi₀
  simpa only [add_zero] using hi i hi₀ 0 le_rfl

end ChaosF.Proofs
