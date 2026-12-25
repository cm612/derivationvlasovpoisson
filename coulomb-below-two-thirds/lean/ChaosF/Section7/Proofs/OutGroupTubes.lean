module

public import ChaosF.Section7.Proofs.OutGroupAllow
public import ChaosF.Section7.Proofs.OutGroupTime
public import ChaosF.Section7.Proofs.OutGroupPhysical
public import ChaosF.Section7.Proofs.OutGroupTotal
public import ChaosF.Section7.Proofs.OutAllowanceTime

/-! # A cover for groups outside the final entry set -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S7 Set

theorem out_group_tubes (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl c₀ : ℝ) (hc₀ : 0 < c₀) (ml : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ (jo : ℕ) (J : Finset (Fin N)) (I : Step N), IsLong R E Z te J jo I → Inherited E Z I (outU R E Z te jo) c₀ (Cl * logScale N ^ ml) →
        ∃ 𝒮 : Finset Seg, ∑ σ ∈ 𝒮, (1 + ‖σ.v‖) ≤ C * logScale N ^ m * I.P ∧ ∀ i ∈ J \ outU R E Z te jo, ∀ u ∈ Icc I.a I.b, ∃ σ ∈ 𝒮, σ.Near (C * I.d) u (Z u i).1 := by
  by_cases hgood : 0 < T ∧ 0 < Cf ∧ 0 < pad
  swap
  · exact ⟨1,one_pos,0,0,0,fun E hE hET =>
      (hgood ⟨hET ▸ hE.data.T_pos,hE.data.C_pos,hE.data.pad_pos⟩).elim⟩
  obtain ⟨hT,hCf,hpad⟩ := hgood
  obtain ⟨m,C,c,hC,hc,hcover⟩ := out_group_block r.m₀
  obtain ⟨N₁,hpart⟩ := partition_lengths_proof T hT
  obtain ⟨N₂,hsc⟩ := out_group_scales hc
  obtain ⟨N₃,hv0⟩ := out_group_radius Cf hCf
  obtain ⟨N₄,hsmall⟩ := cap_small_power (-eH) (pad/4) (by norm_num [eH,eta]) (by positivity)
  let n := (r.m₀ : ℝ)
  let A := |Cl| + 3*n*r.C*r.CR + |Cl| *n*(2*r.CR+2*r.C)
  let B := C * 6^m * (1+C) * (n*(6+2*Cf))
  have hR : 0 ≤ r.CR := zero_le_one.trans hr.1
  have hreg := hr.2.2.1
  have hA : 0 ≤ A := by unfold A n; positivity
  have hB : 0 ≤ B := by unfold B n; positivity
  refine ⟨C+A*B, by positivity, ml+r.m+(m+2), 0, N₁+N₂+N₃+N₄, ?_⟩
  intro E he hET N hn hN
  subst T
  have hn' : 0 < N := by omega
  have hnr : (0:ℝ) < N := by positivity
  obtain ⟨_,_,_,hbl,ho,hi,_⟩ := hpart N (by omega)
  have hb : 0 < blockLen E.T N := (half_pos (powScale_pos _ hn')).trans_le hbl.1
  have ho' : 0 < outerLen E.T N := (half_pos (powScale_pos _ hn')).trans_le ho.1
  have hi' : 0 < innerLen E.T N := (half_pos (powScale_pos _ hn')).trans_le hi.1
  refine ⟨∅,fun _ => ∅,by simp,by simp,?_⟩
  intro te hte Z hZ _ R hv jo J I hI hinh
  have ht : te ≤ E.T := by obtain ⟨_,rfl⟩ := hte; exact min_le_left _ _
  have htime := out_allowance_time R E Z te ht ho' ho.2 hi' J jo I hI
  let l := ⌊startOf (outerLen E.T N) jo / blockLen E.T N⌋₊
  let D := R.block E Z te l
  let H := R.H l
  obtain ⟨hl,ha',hb',hJ,hd',hh'⟩ := out_group_time R E Z te hb ho' hi' J jo I hI
  obtain ⟨hrd,hhis,_,_,hregs⟩ := hv l hl
  have hp : D.tf < pad := by
    have hs := hsmall N (by omega)
    rw [neg_neg] at hs
    have hs' : sc eH N ≤ pad/4 := hs
    exact hrd.physical.range.2.trans_lt (by linarith only [hs', hpad])
  obtain ⟨hsmall',hdh,htiny,hH,hh2,hU,hS,hbox⟩ := hsc N (by omega) hN E.β he.beta I.h hh'
  obtain ⟨hv₀,hV,hM,hdeep⟩ := hv0 N (by omega) hN
  have hd : 0 < scd1 N := powScale_pos _ hn'
  have hh := hd.trans_le hdh
  let J' := J \ outU R E Z te jo
  have hphys := out_group_physical hN R E Z te hv l hl I.a I.b (scd1 N) hbox hp ha' hb'
    (hdeep D.tf hrd.physical.range.2)
  have hj : ∀ j ∈ J', j ∉ R.U E Z te l := fun _ hj => (Finset.mem_sdiff.mp hj).2
  obtain ⟨S,hcost,hcov⟩ := hcover hN E Z he.cut hZ D H rfl rfl (fun _ => rfl)
    hrd.physical hhis hregs hrd.force hreg.le hR (scd1 N) I.h ((N:ℝ)^6) I.a I.b hd hh
    htime.order htime.length hsmall' hM ha' hb' J'
    (fun j h => (hphys j (hj j h)).1) (fun j h => (hphys j (hj j h)).2.1)
    _ hv₀ (fun j h => (hphys j (hj j h)).2.2)
  refine ⟨S, hcost.trans ?_, ?_⟩
  · have hL := pe_one_le_L hN
    have hP := out_group_allow hN R E Z te J jo I hI
    have hP0 : 0 ≤ likelihoodScale N := Real.rpow_nonneg hnr.le _
    have hip := hP0.trans hP
    have hk : R.k ≤ r.CR*I.P := hrd.k_up.trans (mul_le_mul_of_nonneg_left hP hR)
    have hk₀ : 0 ≤ R.k := hP0.trans hrd.k_low
    have hcard : (J'.card:ℝ) ≤ |Cl| *logScale N^ml*I.P := by
      have hsub : J' ⊆ I.J := by rw [hJ]; exact Finset.sdiff_subset
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (hinh.card.trans (by gcongr; exact le_abs_self _))
    have hX := out_group_total hN R E Z te hr hv l hl
    have hc₁ := out_group_cost_num hh hd (A := charge N / coreRadius E.β N)
      (by unfold charge coreRadius; positivity) (Real.rpow_pos_of_pos hnr _) (Real.rpow_pos_of_pos hnr _)
      hk₀ (Nat.cast_nonneg J'.card) (Nat.cast_nonneg r.m₀) hreg.le hR
      (pow_nonneg (zero_le_one.trans hL) r.m) hX htiny hH hh2 hU hS
    have hc₂ := out_group_cost_poly hk hip (Nat.cast_nonneg r.m₀) hreg.le hR
      (abs_nonneg Cl) hL r.m ml hcard
    have hc₃ := out_group_multiplier hN r.m₀ m hd hdh hC hCf hv₀ hV
    have hlog : 0 ≤ Real.log ((N:ℝ)^6) := Real.log_nonneg (by linarith only [hM])
    refine (mul_le_mul (hc₁.trans hc₂) hc₃ (by positivity)
      (show 0 ≤ A * logScale N ^ (ml+r.m) * I.P by positivity)).trans ?_
    change A * logScale N ^ (ml+r.m) * I.P * (B * logScale N ^ (m+2)) ≤ _
    rw [show A * logScale N ^ (ml+r.m) * I.P * (B * logScale N ^ (m+2)) =
      A*B*logScale N^(ml+r.m+(m+2))*I.P by rw [pow_add]; ring]
    gcongr
    exact le_add_of_nonneg_left hC.le
  · intro i hi' u hu
    obtain ⟨σ,hσ,hnear⟩ := hcov i hi' u hu
    refine ⟨σ,hσ,hnear.1,hnear.2.trans ?_⟩
    rw [hd']
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hA hB)) hd.le

end ChaosF.Proofs
