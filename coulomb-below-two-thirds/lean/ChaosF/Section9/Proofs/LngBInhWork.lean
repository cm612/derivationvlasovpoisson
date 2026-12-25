module

public import ChaosF.Section9.Proofs.LngBInhData
public import ChaosF.Section9.Proofs.LngBInhOcc
public import ChaosF.Section9.Proofs.LngBLongExterior
public import ChaosF.Section3.WorkUnif

/-! # Work estimates on the fixed set of a long prefix -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set

lemma lngB_inh_big {P : Pm} {m m' : ℕ} {κ κ' : ℝ} (hb : P.Big m κ ∅)
    (hm : m' ≤ m) (hk : κ ≤ κ') : P.Big m' κ' ∅ :=
  ⟨hm.trans hb.m, ⟨hb.κ.1,hb.κ.2.trans hk⟩, hb.𝒵, hb.pos⟩

theorem lngB_inh_work_data (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ)
    (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N ≥ N₀, 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
          Work.Data D.ζ (lngB_inh_par D) (1/10000) C₀ 3 (before D H n) (entry D H) D.γ t ∧
          extU D H n t ≤ C₀ * (D.k * sc xT N) := by
  obtain ⟨mo,κo,hκo,ho⟩ := lngB_inh_occ ζ hζ T pad Cf cf
  obtain ⟨me,κe,hκe,he⟩ := lngB_long_exterior ζ hζ T pad Cf cf r hr
  refine ⟨max mo me,min κo κe,lt_min hκo hκe,?_⟩
  intro P hP Cs hCs
  obtain ⟨Co,hCo,No,hO⟩ := ho P (lngB_inh_big hP (le_max_left ..) (min_le_left ..))
  obtain ⟨Ce,hCe,hE⟩ := he P (lngB_inh_big hP (le_max_right ..) (min_le_right ..))
  obtain ⟨Ne,hExt⟩ := hE Cs hCs
  obtain ⟨Nd,hd⟩ := lngB_inh_data P hP.pos.2.1
  let C₀ := max Co (2 * Cs + Ce)
  have hC : 0 < C₀ := hCo.trans_le (le_max_left ..)
  refine ⟨C₀,hC,max Nd (max No Ne),?_⟩
  intro E hζE hT N hn hN R Z te g D hov hR H hh n t hpre
  have hζD : D.ζ = ζ := by rw [hov.eq]; exact hζE
  have hcur := hpre.1
  have hk := hpre.2.1
  have hb := hpre.2.2
  have hcmp := (hExt E hζE hT N (by omega) hN R Z te g D hov hR H hh n t hpre).2
  have hcost : 0 ≤ D.k * sc xT N :=
    mul_nonneg ((Nat.cast_nonneg _).trans hk) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hU : extU D H n t ≤ C₀ * (D.k * sc xT N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right Co (2 * Cs + Ce)) hcost)
    linarith
  have hB := hb.trans (mul_le_mul_of_nonneg_right
    (show Cs ≤ C₀ from le_trans (by linarith : Cs ≤ 2 * Cs + Ce) (le_max_right ..)) hcost)
  exact ⟨hd N (by omega) hN D hR H hh n t hcur hk C₀ hC hU hB
    (hO E.f N (by omega) hN D hζD hR H hh n t hcur hk C₀ (le_max_left ..)), hU⟩

end ChaosF.Proofs
