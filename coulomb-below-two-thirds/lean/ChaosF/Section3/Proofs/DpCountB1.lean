module

public import ChaosF.Section3.Proofs.DpHit
public import ChaosF.Section3.Proofs.DpHelp
public import ChaosF.Section3.Proofs.RegSeparation
public import ChaosF.Section3.Proofs.RegHyp
public import ChaosF.Section3.Proofs.RegBasic
public import ChaosF.Section3.Proofs.RegCrossField

/-! # Part F, Section 3: a partner is hit by the restarted test of its recipient (prefix `dpb1_`)

`dpb1_hit`: for a recipient `j` and a partner `i` at a time `w` of the cell `[s, s + h')`, the test
`u ↦ ref φ (t₀+s) u (γ s j)` on `[0, h']`, of width `B` and speed `U4`, is hit by the mark `γ s i` at the
relative time `u = w - s`. The restart bounds of `rr_restart` (given as the hypothesis `hrr`) for `i` and `j`
at horizon `w`, the cocycle `ref (t₀+s) (b-a) (ref t₀ a z) = ref t₀ b z` (`dpb1_ref_comp`) and the relative
velocity bound `dpb1_vel` (the chain of `dpla_hit`) feed the lemma `dph_hit`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- Three-term triangle inequality (copy of `dpla_tri`). -/
lemma dpb1_tri (x y z : Pos) : ‖x - y‖ ≤ ‖z‖ + ‖(x - y) - z‖ := by
  calc ‖x - y‖ = ‖z + ((x - y) - z)‖ := by congr 1; abel
    _ ≤ ‖z‖ + ‖(x - y) - z‖ := norm_add_le _ _

/-- The cocycle of the reference paths: restarting the reference path of `z` at time `a` and running for `b - a`
gives the reference path of `z` at time `b`. -/
lemma dpb1_ref_comp (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) {a b : ℝ}
    (ha : a ∈ Icc 0 D.tf) (hb : b ∈ Icc 0 D.tf) (z : Phase) :
    ref D.φ (D.t₀ + a) (b - a) (ref D.φ D.t₀ a z) = ref D.φ D.t₀ b z := by
  have h0 : D.t₀ ∈ paddedWindow T pad := rg_t0_mem D hD hpad
  have ha' : D.t₀ + a ∈ paddedWindow T pad := rg_shift_mem D hD hpad ha
  have hb' : D.t₀ + b ∈ paddedWindow T pad := rg_shift_mem D hD hpad hb
  unfold ref
  have e : D.t₀ + a + (b - a) = D.t₀ + b := by ring
  rw [e]
  exact hD.flow.comp (D.t₀ + b) hb' (D.t₀ + a) ha' D.t₀ h0 z

/-- The relative velocity at time `τ` of a partner and a recipient (the chain of `dpla_hit`). -/
lemma dpb1_vel (hC : ChaosData T pad Cf cf f) (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    (H : Entries N) (hyp : rb_Hyp D H D.tf) (i j : Fin N) (τ W : ℝ) (hτ0 : 0 ≤ τ) (hτtf : τ ≤ D.tf)
    (hie : τ ≤ H.entry D i) (hje : τ ≤ H.entry D j) (hik : D.kind i ≠ Cls.secondary)
    (hjk : D.kind j ≠ Cls.secondary) (hvel : ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ W) :
    ‖(D.γ τ j).2 - (D.γ τ i).2‖ ≤ W + 2 * (Cf * τ) + 3 * (D.δ₀ i + H.Amax D τ i)
      + 3 * (D.δ₀ j + H.Amax D τ j) := by
  have hτD : τ ∈ Icc 0 D.tf := ⟨hτ0, hτtf⟩
  have hvj := hyp τ hτD j hje hjk
  have hvi := hyp τ hτD i hie hik
  have hrv := rs_relvel_close D hD hpad hC hτD i j
  have c1 := dph_norm_chain (a := (D.γ τ j).2) (b := (D.bar τ j).2) (d := (D.bar τ i).2) (c := (D.γ τ i).2)
  have c2 := dpb1_tri (D.bar τ i).2 (D.bar τ j).2 ((D.γ 0 i).2 - (D.γ 0 j).2)
  have hBji : ‖(D.bar τ j).2 - (D.bar τ i).2‖ ≤ W + 2 * (Cf * τ) := by
    rw [norm_sub_rev]
    linarith [c2, hrv, hvel]
  have hGi : ‖(D.bar τ i).2 - (D.γ τ i).2‖ ≤ 3 * (D.δ₀ i + H.Amax D τ i) := by
    rw [norm_sub_rev]; exact hvi
  linarith [c1, hBji, hGi, hvj]

/-- **Hit of a partner by the restarted test of its recipient** (`dpb1_hit`). The restart bounds `hrr` are
`rr_restart` at horizon `w`; `Q` bounds the error scales `H.eHat` of the two labels at time `w`, and
`3 (δ₀ + Amax) ≤ Q`; `G` bounds `2 Cf w`. -/
lemma dpb1_hit (hC : ChaosData T pad Cf cf f) (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    (H : Entries N) (hyp : rb_Hyp D H D.tf)
    (hrr : ∀ k : Fin N, k ∉ D.O → ‖D.γ 0 k‖ ≤ N → ∀ t : ℝ, rb_Hyp D H t → t ≤ D.tf → t ≤ H.entry D k →
      ∀ s ∈ Icc 0 t, ∃ z : Phase, ref D.φ D.t₀ s z = D.γ s k ∧ ∀ u ∈ Icc s t,
        ‖(D.γ u k).2 - (ref D.φ D.t₀ u z).2‖ ≤ 3 * H.eHat D t k ∧
        ‖(D.γ u k).1 - (ref D.φ D.t₀ u z).1‖ ≤ 3 * H.eHat D t k * (u - s))
    (i j : Fin N) (s w h' B K U4 W G Q b1 Tb : ℝ)
    (hiO : i ∉ D.O) (hjO : j ∉ D.O) (hi0 : ‖D.γ 0 i‖ ≤ N) (hj0 : ‖D.γ 0 j‖ ≤ N)
    (hik : D.kind i ≠ Cls.secondary) (hjk : D.kind j ≠ Cls.secondary)
    (hie : w ≤ H.entry D i) (hje : w ≤ H.entry D j) (hwtf : w ≤ D.tf) (hwTb : w ≤ Tb)
    (hs0 : 0 ≤ s) (hsw : s ≤ w) (hwh : w < s + h')
    (hclose : D.r w i j ≤ b1) (hvel : ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ W)
    (hEi : H.eHat D w i ≤ Q) (hEj : H.eHat D w j ≤ Q)
    (hDi : 3 * (D.δ₀ i + H.Amax D w i) ≤ Q) (hDj : 3 * (D.δ₀ j + H.Amax D w j) ≤ Q)
    (hQ : 0 ≤ Q) (hGw : 2 * (Cf * w) ≤ G)
    (hB : 3 * Q * h' + b1 + 3 * Q * h' ≤ B) (hK : 3 * Q + (W + G + 2 * Q) + 3 * Q ≤ K * U4) :
    ∃ u : ℝ, (dphTest D.φ (D.t₀ + s) (D.γ s j) 0 h' B U4).Hit D.φ (D.t₀ + s) K u (D.γ s i) := by
  have hwI : w ∈ Icc 0 D.tf := ⟨hs0.trans hsw, hwtf⟩
  have hsI : s ∈ Icc 0 D.tf := ⟨hs0, hsw.trans hwtf⟩
  have hyw : rb_Hyp D H w := rb_Hyp_mono hyp hwtf
  obtain ⟨zi, hzi, hzib⟩ := hrr i hiO hi0 w hyw hwtf hie s ⟨hs0, hsw⟩
  obtain ⟨zj, hzj, hzjb⟩ := hrr j hjO hj0 w hyw hwtf hje s ⟨hs0, hsw⟩
  obtain ⟨hbi2, hbi1⟩ := hzib w ⟨hsw, le_rfl⟩
  obtain ⟨hbj2, hbj1⟩ := hzjb w ⟨hsw, le_rfl⟩
  have hu0 : 0 ≤ w - s := by linarith
  have hwsh : w - s ≤ h' := by linarith
  have hcoi : ref D.φ (D.t₀ + s) (w - s) (D.γ s i) = ref D.φ D.t₀ w zi := by
    rw [← hzi]; exact dpb1_ref_comp D hD hpad hsI hwI zi
  have hcoj : ref D.φ (D.t₀ + s) (w - s) (D.γ s j) = ref D.φ D.t₀ w zj := by
    rw [← hzj]; exact dpb1_ref_comp D hD hpad hsI hwI zj
  have hpos : ∀ e : ℝ, e ≤ Q → 3 * e * (w - s) ≤ 3 * Q * h' := fun e he => by
    nlinarith [mul_le_mul he hwsh hu0 hQ]
  have hvelb : ∀ e : ℝ, e ≤ Q → 3 * e ≤ 3 * Q := fun e he => by linarith
  have hvv := dpb1_vel hC D hD hpad H hyp i j w W (hs0.trans hsw) hwtf hie hje hik hjk hvel
  refine ⟨w - s, dph_hit D.φ (D.t₀ + s) K (D.γ s j) (D.γ s i) (D.γ w j) (D.γ w i) (w - s) 0 h' B U4
    (3 * Q * h') (3 * Q) (3 * Q * h') (3 * Q) b1 (W + G + 2 * Q) ⟨by linarith, by linarith⟩ ?_ ?_ ?_ ?_
    (by exact hclose) ?_ hB hK⟩
  · rw [hcoj]; exact hbj1.trans (hpos _ hEj)
  · rw [hcoj]; exact hbj2.trans (hvelb _ hEj)
  · rw [hcoi]; exact hbi1.trans (hpos _ hEi)
  · rw [hcoi]; exact hbi2.trans (hvelb _ hEi)
  · rw [norm_sub_rev]; linarith [hvv, hGw, hDi, hDj]

end ChaosF.Proofs

end
