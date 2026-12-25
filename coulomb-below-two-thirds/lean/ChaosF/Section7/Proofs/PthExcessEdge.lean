module

public import ChaosF.Section7.Proofs.PthExcessGap
public import ChaosF.Section7.Proofs.PthExcessDirect
public import ChaosF.Section7.Proofs.PthExcessForce
public import ChaosF.Section7.Proofs.PthExcessTerms
public import ChaosF.Section7.Proofs.PthExcessRange

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)} {U : Fin N → ℝ → Pos}

theorem pth_excess_edge_bound (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (hn : 2 ≤ N) (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (hχ : RadialCutoff χ) (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (ht : L.I.InTime F.E.T) (hh' : 0 < L.h') (hh₁ : L.I.h ≤ L.h')
    (hs : L.h' ≤ 1 / 20) (hcf : Cf * (4 * L.h') ≤ 1 / 16)
    (hsize : 5 + 2 * (logScale N ^ 2 + Cf) ≤ (N:ℝ))
    (hc : (N : ℝ)^(-c₀) ≤ 1/8)
    (b : Bool) (i k : Fin N) (hi : i ∈ S) (hk : k ∈ S) (hik : i ≠ k)
    (t : ℝ) (ht' : t ∈ Icc F.α F.θ) (hem : L.Em t ≠ 0) :
    let X := Z (L.I.from' b)
    let x u := (F.rel (L.I.from' b) X i k u).1
    ‖x t‖ ≤ 5 * scRf N → (∀ u ∈ Icc L.I.a L.I.b, scRf N ≤ ‖x u‖) →
    pth_excess_edge F L Z χ b i k t ≤
      2000000 * logScale N * (scRf N * pth_excess_pair L X i k) := by
  intro X x hx hsep
  have hr : 0 < scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hv : 0 < pth_excess_v L X i k := (div_pos hr hh').trans_le (le_max_left _ _)
  have he : scRf N * pth_excess_pair L X i k = charge N / pth_excess_v L X i k ^ 2 := by
    unfold pth_excess_pair
    field_simp
  rw [he]
  refine pth_excess_direct F L Z χ (hF b).env hn ht h.sol hχ b i k t _ hv hsep ?_ ?_ ?_
  · intro u hu
    exact (h.list.relative b i ((h.tests b).sub hi) k ((h.tests b).sub hk) hik u hu).trans
      (mul_le_mul_of_nonneg_right (hc.trans (by norm_num)) ((norm_nonneg _).trans (le_max_right _ _)))
  · intro u hu
    exact pth_excess_range F L Z P Bs T pad Cf cf Λ₀ hn b (hF b) h.ok hsize i k t ht'
      ((h.tests b).visits.speed i hi) ((h.tests b).visits.speed k hk) hx u
      ⟨h.ok.start.trans hu.1,hu.2.trans (h.ok.suffix.trans h.ok.stop)⟩
  · exact pth_excess_gap F L Z P Bs T pad Cf cf Λ₀ hn b (hF b) h.ok hh₁ hh' hs hcf i k t ht' hem hx

end ChaosF.Proofs
