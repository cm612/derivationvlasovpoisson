module

public import ChaosF.Section3.Proofs.DpHit
public import ChaosF.Section3.Proofs.DpHelp
public import ChaosF.Section3.Proofs.RegSeparation
public import ChaosF.Section3.Proofs.RegHyp
public import ChaosF.Section3.Proofs.RegBasic

/-! # Part F, Section 3: the hits of the restarted partner tests (prefix `dpla_`)

`dpla_hit`: a test of a partner `i`, restarted at the start `la` of its cell from its actual mark (the reference
path `ref la zf = γ la i`), is hit at the partner time `τ` by the recipient `j` through its ORIGINAL reference
`ref τ (γ 0 j) = bar τ j`. The position and velocity of `i` at `τ` are the restart bounds of `rr_restart`
(horizon `τ`), the position and velocity of `j` are the bounds `rh_shift` and `rb_Hyp`, and the relative velocity
at `τ` is `rs_relvel_close`. `dpla_ref_inj` shows that the restart mark does not depend on the horizon: `ref` is
injective in the mark on the window (flow `comp` and `self`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- `ref` is injective in the mark (on the window): the flow is invertible (`dpla_ref_inj`). -/
lemma dpla_ref_inj (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) {s : ℝ} (hs : s ∈ Icc 0 D.tf)
    {z z' : Phase} (h : ref D.φ D.t₀ s z = ref D.φ D.t₀ s z') : z = z' := by
  have h0 : D.t₀ ∈ paddedWindow T pad := rg_t0_mem D hD hpad
  have hs' : D.t₀ + s ∈ paddedWindow T pad := rg_shift_mem D hD hpad hs
  have key : ∀ p : Phase, D.φ D.t₀ (D.t₀ + s) (ref D.φ D.t₀ s p) = p := by
    intro p
    unfold ref
    rw [hD.flow.comp D.t₀ h0 (D.t₀ + s) hs' D.t₀ h0 p, hD.flow.self D.t₀ h0 p]
  have h2 := congrArg (D.φ D.t₀ (D.t₀ + s)) h
  rw [key z, key z'] at h2
  exact h2

/-- Three-term triangle inequality with a middle term `z`. -/
lemma dpla_tri (x y z : Pos) : ‖x - y‖ ≤ ‖z‖ + ‖(x - y) - z‖ := by
  calc ‖x - y‖ = ‖z + ((x - y) - z)‖ := by congr 1; abel
    _ ≤ ‖z‖ + ‖(x - y) - z‖ := norm_add_le _ _

/-- **The restarted partner test is hit by the recipient** (`dpla_hit`). -/
theorem dpla_hit (hC : ChaosData T pad Cf cf f) (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    (hN : 2 ≤ N) (H : Entries N) (hH : H.IsHistory D) (hyp : rb_Hyp D H D.tf)
    (i j : Fin N) (τ la a y U' Kc W : ℝ) (zf : Phase)
    (hτ0 : 0 ≤ τ) (hτtf : τ ≤ D.tf) (hla : la ≤ τ) (hτa : τ ≤ la + a)
    (hdisp : H.Displaced D τ i) (hje : τ ≤ H.entry D j) (hjk : D.kind j ≠ Cls.secondary)
    (hcl : D.r τ i j ≤ sc eb N)
    (hvel : ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ W)
    (hzf1 : ‖(D.γ τ i).1 - (ref D.φ D.t₀ τ zf).1‖ ≤ 3 * H.eHat D τ i * a)
    (hzf2 : ‖(D.γ τ i).2 - (ref D.φ D.t₀ τ zf).2‖ ≤ 3 * H.eHat D τ i)
    (hB : 3 * H.eHat D τ i * a + sc eb N + 6 * sc eH N * (D.δ₀ j + H.Amax D τ j) ≤ y)
    (hK : 3 * H.eHat D τ i + (W + 2 * (Cf * τ) + 3 * (D.δ₀ i + H.Amax D τ i) + 3 * (D.δ₀ j + H.Amax D τ j))
      + 3 * (D.δ₀ j + H.Amax D τ j) ≤ Kc * U') :
    (dphTest D.φ D.t₀ zf la a y U').Hit D.φ D.t₀ Kc τ (D.γ 0 j) := by
  have hτD : τ ∈ Icc 0 D.tf := ⟨hτ0, hτtf⟩
  have hie : τ ≤ H.entry D i := dps_le_entry D H τ hτtf i hdisp.2.1
  have hik : D.kind i ≠ Cls.secondary := hdisp.1
  have hpos_j := rh_shift D hD hpad hN H hH hyp le_rfl hτD hje hjk
  have hvj := hyp τ hτD j hje hjk
  have hvi := hyp τ hτD i hie hik
  have hrv := rs_relvel_close D hD hpad hC hτD i j
  have hcl' : ‖(D.γ τ i).1 - (D.γ τ j).1‖ ≤ sc eb N := hcl
  have hr : ‖(D.γ τ j).1 - (D.γ τ i).1‖ ≤ sc eb N := by rw [norm_sub_rev]; exact hcl'
  -- velocity of `j` against `i` at time `τ`
  have c1 := dph_norm_chain (a := (D.γ τ j).2) (b := (D.bar τ j).2) (d := (D.bar τ i).2) (c := (D.γ τ i).2)
  have c2 := dpla_tri (D.bar τ i).2 (D.bar τ j).2 ((D.γ 0 i).2 - (D.γ 0 j).2)
  have hv : ‖(D.γ τ j).2 - (D.γ τ i).2‖ ≤ W + 2 * (Cf * τ) + 3 * (D.δ₀ i + H.Amax D τ i)
      + 3 * (D.δ₀ j + H.Amax D τ j) := by
    have hBji : ‖(D.bar τ j).2 - (D.bar τ i).2‖ ≤ W + 2 * (Cf * τ) := by
      rw [norm_sub_rev]
      linarith [c2, hrv, hvel]
    have hGi : ‖(D.bar τ i).2 - (D.γ τ i).2‖ ≤ 3 * (D.δ₀ i + H.Amax D τ i) := by
      rw [norm_sub_rev]; exact hvi
    linarith [c1, hBji, hGi, hvj]
  refine dph_hit D.φ D.t₀ Kc zf (D.γ 0 j) (D.γ τ i) (D.γ τ j) τ la a y U' (3 * H.eHat D τ i * a)
    (3 * H.eHat D τ i) (6 * sc eH N * (D.δ₀ j + H.Amax D τ j)) (3 * (D.δ₀ j + H.Amax D τ j))
    (sc eb N) (W + 2 * (Cf * τ) + 3 * (D.δ₀ i + H.Amax D τ i) + 3 * (D.δ₀ j + H.Amax D τ j))
    ⟨hla, hτa⟩ hzf1 hzf2 hpos_j hvj hr hv hB hK

end ChaosF.Proofs

end
