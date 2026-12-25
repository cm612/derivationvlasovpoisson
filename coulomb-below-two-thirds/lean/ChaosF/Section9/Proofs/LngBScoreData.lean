module

public import ChaosF.Section9.Proofs.LngBScoreSet
public import ChaosF.Section9.Proofs.LngBInhOcc

/-! # Uniform work data for the terminal set on the long interval -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc Block Entries)
open S9 Set

theorem lngB_score_input (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf Ce : ℝ)
    (hCe : 0 < Ce) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ f (D : Block N),
        D.ζ = ζ → Ready P D T pad Cf cf f → ∀ H : Entries N, IsHistory D H →
        ((before D H H.len).card:ℝ) ≤ D.k →
        extB D H D.tf + extU D H H.len D.tf ≤ Ce * (D.k * sc xT N) →
        Work.Data D.ζ (lngB_inh_par D) (1/10000) C 3 (before D H H.len)
          (fun _ => 0) D.γ D.tf := by
  obtain ⟨m,κ,hκ,h⟩ := lngB_inh_occ ζ hζ T pad Cf cf
  refine ⟨m,κ,hκ,?_⟩
  intro P hP
  obtain ⟨C,hC,No,ho⟩ := h P hP
  obtain ⟨Nd,hd⟩ := lngB_inh_data P hP.pos.2.1
  have hc := hCe.trans_le (le_max_right C Ce)
  refine ⟨max C Ce,hc,max No Nd,?_⟩
  intro N hn hN f D he hR H hh hk hext
  have ht := hR.physical.range.1
  have hcur : Current D H H.len D.tf :=
    ⟨le_rfl,ht,le_rfl,fun i hi => (hh.range i hi).2,fun h' => (lt_irrefl _ h').elim⟩
  have hf (u : ℝ) (i j : Fin N) : 0 ≤ D.F u i j := by
    unfold Block.F Sparse.pairF charge
    positivity
  have hb : 0 ≤ extB D H D.tf :=
    intervalIntegral.integral_nonneg_of_forall ht fun u =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hf u i j
  have hu : 0 ≤ extU D H H.len D.tf :=
    intervalIntegral.integral_nonneg_of_forall ht fun u =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hf u i j
  have hcost : 0 ≤ D.k * sc xT N :=
    mul_nonneg ((Nat.cast_nonneg _).trans hk) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hsum := hext.trans (mul_le_mul_of_nonneg_right (le_max_right C Ce) hcost)
  exact lngB_score_data (hd N (by omega) hN D hR H hh H.len D.tf hcur hk (max C Ce) hc
    (le_trans (le_add_of_nonneg_left hb) hsum) (le_trans (le_add_of_nonneg_right hu) hsum)
    (ho f N (by omega) hN D he hR H hh H.len D.tf hcur hk _ (le_max_left ..)))

end ChaosF.Proofs
