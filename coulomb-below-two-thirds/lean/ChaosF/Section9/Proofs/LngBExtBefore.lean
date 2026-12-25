module

public import ChaosF.Section9.Proofs.LngBExtPre
public import ChaosF.Section9.Proofs.LngBExtThree
public import ChaosF.Section9.Proofs.LngBExtWindow
public import ChaosF.Section9.Proofs.LngBExtFarWindow

/-! # Part F, Section 9: exterior impulse on the fixed prefix (L10168–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory

theorem lngB_ext_before (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) (P : Pm)
    (hp : 0 < P.C) (hr' : 1 ≤ P.CR) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      ∀ (E : Env) (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f → Cutoff E.ζ →
        (N : ℝ) ^ (-10 : ℝ) ≤ blockLen E.T N → blockLen E.T N ≤ sc xT N →
        ∀ (H : Entries N), IsHistory D H →
        ∀ (n : ℕ) (t : ℝ), Current D H n t → ((before D H n).card : ℝ) ≤ D.k →
        (∀ u ∈ Icc 0 t, ∀ j ∉ before D H n,
          ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 3 * sc xT N * S9.guard D j) →
        extU D H n t ≤ extB D H t + (4 + 10 * r.CR) * (D.k * sc xT N) := by
  obtain ⟨N₀, hwindow⟩ := lngB_ext_window P hp hr'
  refine ⟨N₀, ?_⟩
  intro N hN' hN E R Z te g D hov hR hζ hsmall hblock H hh n t ht hk hd
  have hD := hR.physical
  have hcut : Cutoff D.ζ := by rw [hov.eq]; exact hζ
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hscale : sc xD N ≤ sc xT N :=
    Real.rpow_le_rpow_of_exponent_le hn (by norm_num [xD, xT, eta])
  have hCR : 0 ≤ r.CR := zero_le_one.trans hr.1
  let M := (4 + 10 * r.CR) * sc xT N
  have hM : 0 ≤ M := by unfold M sc; positivity
  have hrow (i : Fin N) :
      (∫ u in (0 : ℝ)..min t (entry D H i),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ grp D i), D.F u i j) ≤ M := by
    let s := min t (entry D H i)
    have hst : s ∈ Icc 0 t :=
      ⟨le_min ht.2.1 (lngA_entry_nonneg D hD.range.1 H hh.range i), min_le_left _ _⟩
    have hs : s ∈ Icc 0 D.tf := Icc_subset_Icc_right ht.2.2.1 hst
    have hnear := lngB_ext_three hN D hD H hh i hs (min_le_right t (entry D H i))
    have hann := hwindow N hN' hN D hR hcut H n t ht hk hd i s hst
    have hfar := lngB_ext_far_window pad Cf cf r hr hN E hζ R Z te g D hov hsmall i s hs
    have htime : s ≤ 2 * sc xT N := hs.2.trans hD.range.2
    have htail : 2 * r.CR * (s + 2 * blockLen E.T N) ≤ 2 * r.CR * (4 * sc xT N) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    change (∫ u in (0 : ℝ)..s, ∑ j ∈ Finset.univ.filter (fun j => j ∉ grp D i), D.F u i j) ≤ M
    refine hnear.trans ((add_le_add (add_le_add hscale (hann.trans htime)) (hfar.trans htail)).trans ?_)
    dsimp only [M]
    nlinarith [mul_nonneg hCR (show 0 ≤ sc xT N from Real.rpow_nonneg (Nat.cast_nonneg N) _)]
  refine (lngB_ext_pre hN D hD H hh ht).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ _i ∈ before D H n, M := Finset.sum_le_sum fun i _ => hrow i
    _ = ((before D H n).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D.k * M := mul_le_mul_of_nonneg_right hk hM
    _ = _ := by dsimp only [M]; ring

#print axioms lngB_ext_before

end ChaosF.Proofs
