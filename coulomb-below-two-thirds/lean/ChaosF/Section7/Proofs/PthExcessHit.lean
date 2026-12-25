module

public import ChaosF.Section7.Proofs.PthExcessSupport
public import ChaosF.Section7.Proofs.PthOmitTransport
public import ChaosF.Section7.Proofs.PthLargeFlow

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7

/-- A close marker on either reference gives a positional hit on the charged reference. -/
theorem pth_excess_hit {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ₀ : ℝ) (hN : 2 ≤ N)
    (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N) (ho : L.Ok F Λ₀)
    (hz : F.E.Solution Z) (e : ℝ) (_he : 0 ≤ e)
    (hs : (1 + Real.exp (max 1 Cf)) * e ≤ 1 / 8) (b : Bool) :
    ∃ u : ℝ, 5 * scRf N / scTau N ≤ u ∧
      ∀ i k, scTau N * dvv F L Z i ≤ e * scRf N →
        ∀ a t, t ∈ Icc F.α F.θ → pth_excess_close F L Z a i k t →
          Hits F L b (Z (L.I.from' b)) (pth_omit_launch F L Z b a k)
            (5 * scRf N) u F.α F.θ i := by
  let v := fun (a : Bool) (i : Fin N) => ‖(Z (L.I.from' a) i).2‖
  let M := ∑ a : Bool, ∑ i : Fin N, v a i
  let B := M + Cf * scTau N
  have hlaunch (a : Bool) (i : Fin N) : v a i ≤ M :=
    (Finset.single_le_sum (f := v a) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun r : Bool => ∑ j : Fin N, v r j)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ a))
  have htime : F.α + (F.θ - F.α) = F.θ := by ring
  have hwin : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := by
    intro t ht
    have h := hF b
    exact ⟨by linarith [ht.1, h.ok.start, h.env.data.pad_pos],
      by linarith [ht.2, h.ok.stop, h.env.data.pad_pos]⟩
  have hvel (a : Bool) (i : Fin N) (t : ℝ) (ht : t ∈ Icc F.α F.θ) :
      ‖(F.path (L.I.from' a) (Z (L.I.from' a)) i t).2‖ ≤ B := by
    have h := hF a
    have hd := coarse_abs_velocity_drift h.env.data h.env.flow
      (s := L.I.from' a) (α := F.α) (τ := F.θ - F.α)
      (by simpa only [htime] using h.mem) (by simpa only [htime] using hwin)
      (Z (L.I.from' a) i) t (by simpa only [htime] using ht)
    let x := (F.path (L.I.from' a) (Z (L.I.from' a)) i t).2
    have htri : ‖x‖ ≤ ‖x - (Z (L.I.from' a) i).2‖ + v a i := by
      simpa only [v, sub_add_cancel] using norm_add_le (x - (Z (L.I.from' a) i).2) (Z (L.I.from' a) i).2
    have hbound := mul_le_mul_of_nonneg_left h.ok.length h.env.data.C_pos.le
    exact htri.trans ((add_le_add (hd.trans hbound) (hlaunch a i)).trans_eq (add_comm _ _))
  let u := max (5 * scRf N / scTau N) (2 * B)
  refine ⟨u, le_max_left _ _, ?_⟩
  intro i k hi a t ht hclose
  let x (r : Bool) := F.path (L.I.from' r) (Z (L.I.from' r)) i t
  let y := F.path (L.I.from' a) (Z (L.I.from' a)) k t
  have hR : 0 < scRf N := powScale_pos _ (by omega)
  let G := 1 + Real.exp (max 1 Cf)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hsmall : G * (scTau N * dvv F L Z i) ≤ scRf N / 8 := by
    calc
      _ ≤ G * (e * scRf N) := mul_le_mul_of_nonneg_left hi hG
      _ = (G * e) * scRf N := by ring
      _ ≤ (1 / 8 : ℝ) * scRf N := mul_le_mul_of_nonneg_right hs hR.le
      _ = _ := by ring
  have hbfa : ‖(x true).1 - (x false).1‖ ≤ scRf N / 8 :=
    (pth_large_flow_one F L Z P Bs T pad Cf cf Λ₀ hN (hF false) ho hz i t ht).trans hsmall
  have hpos : ‖(x b).1 - (x a).1‖ ≤ scRf N / 8 := by
    have hn := (norm_nonneg _).trans hbfa
    cases b <;> cases a
    · simpa only [sub_self, norm_zero] using hn
    · rwa [norm_sub_rev]
    · exact hbfa
    · simpa only [sub_self, norm_zero] using hn
  have hcomp := (pth_omit_transport F L Z P Bs T pad Cf cf Λ₀ hN hF ho b a k).1 t ht
  refine ⟨t, ht, ?_⟩
  rw [hcomp]
  change ‖(x b).1 - y.1‖ ≤ 5 * scRf N ∧ ‖(x b).2 - y.2‖ ≤ u
  constructor
  · have hc : ‖(x a).1 - y.1‖ ≤ 4 * scRf N := hclose
    have htri : ‖(x b).1 - y.1‖ ≤ ‖(x b).1 - (x a).1‖ + ‖(x a).1 - y.1‖ := by
      simpa only [dist_eq_norm] using dist_triangle (x b).1 (x a).1 y.1
    exact htri.trans (by linarith only [hpos, hc, hR])
  · exact (norm_sub_le _ _).trans
      ((add_le_add (hvel b i t ht) (hvel a k t ht)).trans
        ((by ring : B + B = 2 * B).le.trans (le_max_right _ _)))

end ChaosF.Proofs
