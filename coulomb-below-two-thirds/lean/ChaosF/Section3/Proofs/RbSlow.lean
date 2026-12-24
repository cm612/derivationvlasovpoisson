module

public import ChaosF.Section3.Proofs.RbInit

/-! # Part F, Section 3: the slow primary impulses of `reach_bound` (prefix `rch_`)

`rch_mixed_slow`: at a level `g ≥ c`, the primary impulse received at speeds at most `U_{c,2}(g)` from the
current particles, with the stop of the plan, is bounded by the constant `M` of the statements.  It is the
restricted clause of `rch_MixedStmt` at the level `g`; the position error is that of `rch_pos_bound` at the
level `c`, which is at most the admissible error at the level `g` since `B_c ≤ B_g`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology
open Entries VisitTest

/-- **The slow primary impulses at the level `g`** (restricted clause of `mixed_impulse`). -/
theorem rch_mixed_slow (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (hpadpos : 0 < pad)
    (hM : rch_MixedStmt ζ hζ T pad Cf cf m₀ m₁) (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ∀ g : ℝ, IsLevel N g → cStar ≤ g → ∀ stop : Fin N → ℝ,
        (∀ j, 0 ≤ stop j ∧ stop j ≤ H.entry D j ∧ stop j ≤ t) →
        (∀ j, D.kind j = .primary → ∀ u ∈ Icc 0 (stop j),
          u ≤ rch_cr D H t (sc (eD cStar) N) j ∨
            (u ≤ rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - g) * eP) N ∧
              H.Amax D u j ≤ sc (eD g) N)) →
        (∀ j, D.kind j = .primary → ∀ u ∈ Icc 0 (stop j), H.Amax D u j ≤ sc (eD g) N) →
        ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .primary),
            ∫ u in (0 : ℝ)..(stop j),
              ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j ∧
                ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ Uc N false g), D.F u i j ≤
          C * logScale N ^ m * D.k * sc (ed0 + 2 * cStar * eP) N := by
  obtain ⟨Cm, hCm, mm, N0m, hm⟩ := hM K CR (rch_delta / 2) hK hCR (by unfold rch_delta; norm_num)
  obtain ⟨Npad, hNpad⟩ := mk_pad pad hpadpos
  obtain ⟨Nabs, hNabs⟩ := mkf_absorb 15 (rch_delta / 2) (by unfold rch_delta; norm_num)
  obtain ⟨Cr, cr', hCr, hcr', mr, N0r, hreg⟩ := hK m₀ m₁ CR (by linarith)
  refine ⟨Cm, hCm, mm, max N0m (max N0r (max Npad Nabs)),
    fun f N hN hN2 D hζD hR H hH n t hP g hg hcg stop hstop hcl _hA => ?_⟩
  have hA1 : N0m ≤ N := by omega
  have hA2 : N0r ≤ N := by omega
  have hA3 : Npad ≤ N := by omega
  have hA4 : Nabs ≤ N := by omega
  have hD := hR.physical
  have hpad : D.tf < pad := lt_of_le_of_lt hD.range.2 (hNpad N hA3 hN2)
  have hRB := hreg f hR.data N hA2 hN2 D hD hR.m₀_eq hR.k_low hR.k_up hR.ref hR.force H hH
  have ht : 0 ≤ t := hP.1.2.1
  have htf : t ≤ D.tf := hP.1.2.2.1
  have hbig := hNabs N hA4
  have hkpos : 0 ≤ D.k :=
    le_trans (by unfold likelihoodScale; exact Real.rpow_nonneg (Nat.cast_nonneg _) _) hR.k_low
  have hL : 0 ≤ logScale N := rw_logScale_nonneg (by omega)
  obtain ⟨-, -, hmixall⟩ := hm f N hA1 hN2 D hζD hR H hH n t hP
  -- the position error at the level `g`: `B_c ≤ B_g` since `c ≤ g` and `eP ≥ 0`
  have hBcg : sc (eB cStar) N ≤ sc (eB g) N := by
    refine rch_sc_mono N (by omega) ?_
    unfold eB
    have heP : 0 ≤ eP := by unfold eP eta; norm_num
    linarith [mul_le_mul_of_nonneg_right hcg heP]
  have hpb : ∀ j, D.kind j = .primary → ∀ u ∈ Icc 0 (min t (stop j)),
      ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ (N : ℝ) ^ (-(rch_delta / 2)) * sc (eB g) N := by
    intro j hj u hu
    rw [min_eq_right (hstop j).2.2] at hu
    have h1 := rch_pos_bound D hD hpad hN2 H hH hRB t ht htf j hj (stop j) (hstop j).1 (hstop j).2.2
      (hstop j).2.1 g hcg (hcl j hj) hbig u hu
    have hpos : (0 : ℝ) ≤ (N : ℝ) ^ (-(rch_delta / 2)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    exact h1.trans (mul_le_mul_of_nonneg_left hBcg hpos)
  have hmix := (hmixall g stop hg hcg (fun j => ⟨(hstop j).1, (hstop j).2.1⟩) hpb).2
  have hsum : ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .primary),
      ∫ u in (0 : ℝ)..(stop j),
        ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j ∧
          ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ Uc N false g), D.F u i j =
      H.mixed D .primary stop (fun u i j => ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ Uc N false g) t := by
    unfold Entries.mixed
    apply Finset.sum_congr rfl
    intro j _
    rw [min_eq_right (hstop j).2.2]
  have hkey := rch_key_al N hN2 D.β hD.beta
  have hX : D.k * sc eH N * (charge N / D.ε) * sc (2 * cStar * eP) N / sc eh0 N ≤
      D.k * sc (ed0 + 2 * cStar * eP) N := by
    have e : D.k * sc eH N * (charge N / D.ε) * sc (2 * cStar * eP) N / sc eh0 N =
        D.k * (sc eH N * (charge N / D.ε) * sc (2 * cStar * eP) N / sc eh0 N) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hkey hkpos
  rw [hsum]
  refine le_trans hmix ?_
  calc _ ≤ Cm * logScale N ^ mm * (D.k * sc (ed0 + 2 * cStar * eP) N) :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg hCm.le (pow_nonneg hL mm))
    _ = Cm * logScale N ^ mm * D.k * sc (ed0 + 2 * cStar * eP) N := by ring

end ChaosF.Proofs
