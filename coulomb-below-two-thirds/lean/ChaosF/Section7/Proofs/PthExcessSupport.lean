module

public import ChaosF.Section7.Proofs.PthExcessLocal
public import ChaosF.Section7.Proofs.PthExcessTransfer
public import ChaosF.Section7.Proofs.PthExcessTerms

/-! # Support of changes in a marker factor -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)

def pth_excess_close (a : Bool) (i k : Fin N) (t : ℝ) :=
  ‖(F.rel (L.I.from' a) (Z (L.I.from' a)) i k t).1‖ ≤ 4 * scRf N

theorem pth_excess_lipschitz (hN : 2 ≤ N) (hp : F.P.Ok) {Λ : ℝ} (ho : L.Ok F Λ)
    {C : ℝ} (hω : LipschitzWith (Real.toNNReal C) F.P.ωm) (i k : Fin N) (D : ℝ)
    (hd : 0 ≤ D)
    (hx : ∀ t ∈ Icc F.α F.θ, L.Em t ≠ 0 → ∀ a, pth_excess_close F L Z a i k t →
      ‖(F.rel L.I.a (Z L.I.a) i k t).1 - (F.rel L.I.b (Z L.I.b) i k t).1‖ ≤ scRf N * D) :
    pth_excess_delta F L Z i k ≤ C * D := by
  have hr : 0 < scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  refine le_trans (pth_excess_marker_local hr L.Em ho.em_mem F.P hp hω _ _
    (fun t => (F.rel L.I.a (Z L.I.a) i k t).1) (fun t => (F.rel L.I.b (Z L.I.b) i k t).1)
    (scRf N * D) (by positivity) ?_) (le_of_eq (by field_simp))
  intro t ht he h
  exact h.elim (hx t ht he false) (hx t ht he true)

theorem pth_excess_witness (hN : 2 ≤ N) (hp : F.P.Ok) {Λ : ℝ} (ho : L.Ok F Λ)
    (i k : Fin N) (hd : 0 < pth_excess_delta F L Z i k) :
    ∃ t ∈ Icc F.α F.θ, L.Em t ≠ 0 ∧ ∃ a, pth_excess_close F L Z a i k t := by
  obtain ⟨C,_,hω⟩ := pth_excess_lip F.P hp
  by_contra h
  have h' := pth_excess_lipschitz F L Z hN hp ho hω i k 0 le_rfl
    (fun t ht he a ha => (h ⟨t,ht,he,a,ha⟩).elim)
  rw [mul_zero] at h'
  exact hd.not_ge h'

theorem pth_excess_marked (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ₀ : ℝ) (hN : 2 ≤ N)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hp : F.P.Ok) (ho : L.Ok F Λ₀) (hz : F.E.Solution Z)
    (S : Finset (Fin N)) (K e : ℝ) (he : 0 ≤ e)
    (hs : (1 + Real.exp (max 1 Cf)) * e ≤ 1/8)
    (i j : Fin N) (hr : RegPair F L Z K e S i j) (k : Fin N)
    (hk : k ∈ (S.erase i).erase j)
    (hd : 0 < pth_excess_delta F L Z i k) (b : Bool) :
    Marked' F L b (Z (L.I.from' b)) i k := by
  obtain ⟨t,ht,hem,a,ha⟩ := pth_excess_witness F L Z hN hp ho i k hd
  have hsup := mt (ho.em_zero t) hem
  push Not at hsup
  exact ⟨t,ht,hsup.1,hsup.2,
    (pth_excess_transfer F L Z P Bs T pad Cf cf Λ₀ hN h ho hz S K e he hs i j hr k hk a b t ht ha).1⟩

theorem pth_excess_crude (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ₀ : ℝ) (hN : 2 ≤ N)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hp : F.P.Ok) (ho : L.Ok F Λ₀) (hz : F.E.Solution Z)
    (S : Finset (Fin N)) (K e : ℝ) (he : 0 ≤ e)
    (hs : (1 + Real.exp (max 1 Cf)) * e ≤ 1/8)
    (i j : Fin N) (hr : RegPair F L Z K e S i j) (k : Fin N)
    (hk : k ∈ (S.erase i).erase j)
    (hh' : 0 < L.h') {C : ℝ} (hω : LipschitzWith (Real.toNNReal C) F.P.ωm) :
    pth_excess_delta F L Z i k ≤ C * (3 * (L.h' / scTau N)) := by
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  refine pth_excess_lipschitz F L Z hN hp ho hω i k _ (by positivity) ?_
  intro t ht hem a ha
  have hd := (pth_excess_transfer F L Z P Bs T pad Cf cf Λ₀ hN h ho hz S K e he hs
    i j hr k hk a a t ht ha).2
  refine (pth_excess_short F L Z P Bs T pad Cf cf Λ₀ hN h ho hz i k t ht hem).trans ?_
  let G := 1 + Real.exp (max 1 Cf)
  have hG : 0 ≤ G := by unfold G; positivity
  rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hτ]
  change G * e ≤ _ at hs
  change 4 * L.h' * (G * _) * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg hh'.le hG),
    mul_le_mul_of_nonneg_left hs (mul_nonneg hh'.le hR.le)]

end ChaosF.Proofs
