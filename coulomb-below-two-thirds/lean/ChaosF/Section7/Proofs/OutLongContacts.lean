module

public import ChaosF.Section7.Proofs.OutContactDet
public import ChaosF.Section7.Proofs.OutContactGrid
public import ChaosF.Section7.Proofs.OutContactVelocity
public import ChaosF.Section7.Proofs.OutLongOn
public import ChaosF.Section7.Proofs.OutLongInputs
public import ChaosF.Section7.Proofs.OutAllowance
public import ChaosF.Section4.Proofs.ContactSpeedGrid

/-! # Contact lists on all longer steps -/

@[expose] public section
namespace ChaosF.Proofs
open Set S7 Classical

def out_Input_group_tubes : Prop :=
  ∀ (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl c₀ : ℝ) (hc₀ : 0 < c₀) (ml : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ (jo : ℕ) (J : Finset (Fin N)) (I : Step N), IsLong R E Z te J jo I → Inherited E Z I (outU R E Z te jo) c₀ (Cl * logScale N ^ ml) →
        ∃ 𝒮 : Finset Seg, ∑ σ ∈ 𝒮, (1 + ‖σ.v‖) ≤ C * logScale N ^ m * I.P ∧ ∀ i ∈ J \ outU R E Z te jo, ∀ u ∈ Icc I.a I.b, ∃ σ ∈ 𝒮, σ.Near (C * I.d) u (Z u i).1

private theorem out_contact_cf (Cf : ℝ) (hCf : 0<Cf) :
    ∃ n : ℕ, ∀ N ≥ n, 2 ≤ N → ∀ h : ℝ, h=sch1 N ∨ h=scHm N → Cf*h^2 ≤ scd1 N := by
  obtain ⟨n,h⟩ := cap_small_power (48897*eta) (1/Cf) (by norm_num [eta]) (by positivity)
  refine ⟨n,?_⟩
  intro N hn hN t ht
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpos := zero_lt_one.trans_le hn1
  have htle : t^2 ≤ sch1 N^2 := by
    rcases ht with rfl | rfl
    · exact le_rfl
    · exact pow_le_pow_left₀ (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])) _
  have hs : sch1 N^2 = (N:ℝ)^(-(48897*eta))*scd1 N := by
    unfold sch1 scd1 powScale
    rw [← Real.rpow_mul_natCast hpos.le,← Real.rpow_add hpos]
    congr 1
    norm_num [eta]
  refine (mul_le_mul_of_nonneg_left htle hCf.le).trans ?_
  rw [hs,← mul_assoc,mul_comm Cf]
  exact mul_le_of_le_one_left (by unfold scd1 powScale; positivity) ((le_div_iff₀ hCf).mp (h N hn))

theorem out_long_contacts (hgroup : out_Input_group_tubes) : out_Input_long_contacts := by
  intro T pad Cf cf a ha r hr Cl c hc ml
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,0,0,fun E hE => (hCf hE.data.C_pos).elim⟩
  obtain ⟨G,hG,j,t₁,n₁,hg⟩ := hgroup T pad Cf cf (a+2) (by linarith) r hr Cl c hc ml
  obtain ⟨D,hD,k,t₂,n₂,hallow⟩ := out_long_allowance_of ws_signed_all T pad Cf cf (a+2) (by linarith) r hr
  obtain ⟨F,hF,n₃,hfast⟩ := contact_speed_grid_tests T pad Cf cf (a+2) (by linarith)
  let R := 50+G
  let A := 1+|Cl|+G+F
  have hR : 50 ≤ R := by unfold R; linarith
  have hA : 1 ≤ A := by unfold A; linarith [abs_nonneg Cl]
  obtain ⟨B,hB,m,l,t₄,n₄,hm,hgrid⟩ := out_contact_grid T pad Cf cf (a+2) R A (by linarith) hR hA (ml+j)
  obtain ⟨n₅,hsc⟩ := out_contact_scales R hR
  obtain ⟨n₆,hcf⟩ := out_contact_cf Cf hCf
  obtain ⟨n₇,hc'⟩ := cap_small_power c (1/8) hc (by norm_num)
  obtain ⟨n₈,hv⟩ := out_contact_velocity T pad Cf cf
  obtain ⟨K,hK,hdet⟩ := out_contact_det l
  have hB₁ := hA.trans hB
  refine ⟨K*B^6, by positivity,m*6+4,l,max (max t₁ t₂ + 1) (max 12 t₄ + 1) + 1,
    n₁+n₂+n₃+n₄+n₅+n₆+n₇+n₈+16,?_⟩
  intro E hE he N hn hN
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp1 : 1 ≤ likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  have hleft := tested_and_proof hN (a:=a+1) (a':=a+2) (by linarith)
    (hg E hE he N (by omega) hN) (hallow E hE he N (by omega) hN) hp1
  have hright := tested_and_proof hN (a:=a+1) (a':=a+2) (by linarith)
    (hfast E hE he N (by omega) hN) (hgrid E hE he N (by omega) hN) hp1
  obtain ⟨𝒯,G₀,hcard,hgood,hQ⟩ := tested_and_proof hN (a:=a) le_rfl hleft hright hp1
  refine ⟨𝒯,G₀,hcard,hgood,?_⟩
  intro te hte Z hZ hpass run hrun jo J I hI
  obtain ⟨⟨hco,hal⟩,hspeed,hdata⟩ := hQ te hte Z hZ hpass
  obtain ⟨ht,hp,hup⟩ := hal run hrun jo J I hI
  intro hi
  obtain ⟨𝒮,hcost,hcov⟩ := hco run hrun jo J I hI hi
  have hlong : (I.h = sch1 N ∨ I.h = scHm N) ∧ I.d = scd1 N ∧ I.J = J ∧ I.b ≤ te := by
    cases hI with
    | outer _ => exact ⟨Or.inl rfl,rfl,rfl,min_le_right _ _⟩
    | aux _ _ _ => exact ⟨Or.inr rfl,rfl,rfl,(min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨hscale,hd,hJ,hstop⟩ := hlong
  have hs : I.Scales := Or.inr (hscale.imp (fun h => ⟨h,hd⟩) (fun h => ⟨h,hd⟩))
  obtain ⟨hh,hh1,hd₀,_,hdD⟩ := miss_step_scales I hN hs
  have hp' := (out_long_base hN I.h hscale).trans hp
  have hP := (zero_le_one.trans hp1).trans hp'
  have hL := mid_logScale_one_le N hN
  have hL0 := zero_le_one.trans hL
  have hB₀ := zero_le_one.trans hB₁
  have hCl : Cl*logScale N^ml ≤ B*logScale N^m := mul_le_mul
    ((show Cl ≤ A by unfold A; linarith [le_abs_self Cl]).trans hB)
    (pow_le_pow_right₀ hL (by omega)) (by positivity) hB₀
  have hGB : G*logScale N^j ≤ B*logScale N^m := mul_le_mul
    ((show G ≤ A by unfold A; linarith [abs_nonneg Cl]).trans hB)
    (pow_le_pow_right₀ hL (by omega)) (by positivity) hB₀
  have hf : ∀ u ∈ Icc I.a I.b, ∑ i ∈ Finset.univ.filter
      (fun i => logScale N^2/2 ≤ ‖(Z u i).2‖), (1+‖(Z u i).2‖) ≤ B*logScale N^m*likelihoodScale N := by
    intro u hu
    refine (hspeed u ⟨ht.start.trans hu.1,hu.2.trans hstop⟩).trans (mul_le_mul_of_nonneg_right
      ?_ (zero_le_one.trans hp1))
    exact ((show F ≤ A by unfold A; linarith [abs_nonneg Cl]).trans hB).trans
      (le_mul_of_one_le_right hB₀ (one_le_pow₀ hL))
  obtain ⟨_,hrd,_,_,hsc'⟩ := hsc N (by omega) hN I.h hscale
  have hcf' := hcf N (by omega) hN I.h hscale
  rw [← hd] at hrd hsc' hcf'
  have hD1 : scD N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hcover : ∀ i ∈ I.J \ outU run E Z te jo, ∀ u ∈ Icc I.a I.b,
      ∃ σ ∈ 𝒮, σ.Near (R*I.d) u (Z u i).1 := by
    rw [hJ]
    intro i hi u hu
    obtain ⟨σ,hσ,ht',hnear⟩ := hcov i hi u hu
    exact ⟨σ,hσ,ht',hnear.trans (mul_le_mul_of_nonneg_right (by unfold R; linarith) hd₀.le)⟩
  obtain ⟨S,hS⟩ := hdet N (by omega) I E Z _ pad Cf cf c R _ hE hZ (he.symm ▸ ht) hh hh1 hd₀
    hR hrd hsc' hdD hD1 hcf' (one_le_mul_of_one_le_of_one_le hB₁ (one_le_pow₀ hL))
    hp' hc (hc' N (by omega)) (out_long_inherited_mono hN E Z I _ le_rfl hCl hP hd₀.le hi)
    (hdata run jo J I hI ht) hf (hv E hE he N (by omega) hN run Z te r hrun jo J I hI ht)
    𝒮 (hcost.trans (mul_le_mul_of_nonneg_right hGB hP)) hcover
  refine ⟨S,?_⟩
  rwa [show K*B^6*logScale N^(m*6+4) = K*(B*logScale N^m)^6*logScale N^4 by
    rw [pow_add,pow_mul]; ring]

end ChaosF.Proofs
