module
public import ChaosF.Section4.Proofs.ContactStepRates
public import ChaosF.Section4.Proofs.BlockCountScales

@[expose] public section
namespace ChaosF.Proofs
open Set Classical S4
set_option backward.isDefEq.respectTransparency false

theorem contact_block_basic_scales (N : ℕ) (hN : 1≤N) :
    0<scw N ∧ scw N≤scW N ∧ scW N≤1 ∧ 0<hc' N ∧ 0<rc' N ∧ hc' N*scw N≤rc' N := by
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hn0 : (0:ℝ)<N := zero_lt_one.trans_le hn
  have hw : 0<scw N := by unfold scw powScale; positivity
  have hW : scw N≤scW N := by unfold scw scW powScale; exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hW1 : scW N≤1 := by unfold scW powScale; exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])
  have hh : 0<hc' N := by unfold hc' powScale scD; positivity
  exact ⟨hw,hW,hW1,hh,(mul_pos hh hw).trans_le (le_max_right _ _),le_max_right _ _⟩

theorem contact_block_test_rates (N : ℕ) (hN : 1≤N) (B Cθ : ℝ) (hB : 1≤B) (hCθ : 0≤Cθ) :
    let a := hc' N/B
    let r := rc' N
    let A := 6/B
    let L := a/r
    let K := A+6*L
    let X := (36*L+6*A)*r⁻¹
    let D := Cθ/a*K^2+72*r⁻¹*L+12*r⁻¹*A
    (0≤A ∧ A≤6) ∧ (0≤K ∧ K≤12/(B*scw N)) ∧
      (0≤X ∧ X≤72/(hc' N*scw N^2)) ∧
      (0≤D ∧ D≤144*(1+Cθ)/(hc' N*scw N^2)) := by
  intro a r A L K X D
  obtain ⟨hw,hwW,hW,hh,hr,hhr⟩ := contact_block_basic_scales N hN
  have hw1 : scw N≤1 := hwW.trans hW
  have hB0 : 0<B := zero_lt_one.trans_le hB
  have ha : 0<a := div_pos hh hB0
  have hA0 : 0≤A := by unfold A; positivity
  have hL0 : 0≤L := by unfold L; positivity
  have hA : A≤6 := by unfold A; exact div_le_self (by norm_num) hB
  have hA' : A≤6/(B*scw N) := by unfold A; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_of_le_one_right hB0.le hw1)
  have hL : L≤1/(B*scw N) := by
    unfold L a
    calc
      _ ≤ (hc' N/B)/(hc' N*scw N) := div_le_div_of_nonneg_left (by positivity) (by positivity) hhr
      _ = _ := by field_simp
  have hK0 : 0≤K := by unfold K; positivity
  have hK : K≤12/(B*scw N) := by
    unfold K
    exact (add_le_add hA' (mul_le_mul_of_nonneg_left hL (by norm_num))).trans_eq (by ring)
  have hK' : K≤12/scw N :=
    hK.trans (div_le_div_of_nonneg_left (by norm_num) hw (le_mul_of_one_le_left hw.le hB))
  have hL' : L≤1/scw N := hL.trans (div_le_div_of_nonneg_left (by norm_num) hw (le_mul_of_one_le_left hw.le hB))
  have hA'' : A≤6/scw N := hA'.trans (div_le_div_of_nonneg_left (by norm_num) hw (le_mul_of_one_le_left hw.le hB))
  have hr' : r⁻¹≤(hc' N*scw N)⁻¹ := (inv_le_inv₀ hr (mul_pos hh hw)).mpr hhr
  have hX : X≤72/(hc' N*scw N^2) := by
    unfold X
    calc
      _ ≤ (36*(1/scw N)+6*(6/scw N))*(hc' N*scw N)⁻¹ :=
        mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hL' (by norm_num)) (mul_le_mul_of_nonneg_left hA'' (by norm_num)))
          hr' (by positivity) (by positivity)
      _ = _ := by field_simp; ring
  have hD0 : 72*r⁻¹*L+12*r⁻¹*A≤144/(hc' N*scw N^2) := by
    calc
      _ ≤ 72*(hc' N*scw N)⁻¹*(1/scw N)+12*(hc' N*scw N)⁻¹*(6/scw N) := by
        exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hr' (by norm_num)) hL' hL0 (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left hr' (by norm_num)) hA'' hA0 (by positivity))
      _ = _ := by field_simp; ring
  have hDθ : Cθ/a*K^2≤144*Cθ/(hc' N*scw N^2) := by
    calc
      _ ≤ Cθ/a*(12/(B*scw N))^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK0 hK 2) (by positivity)
      _ = (144*Cθ/(hc' N*scw N^2))/B := by unfold a; field_simp; ring
      _ ≤ _ := div_le_self (by positivity) hB
  exact ⟨⟨hA0,hA⟩,⟨hK0,hK⟩,⟨by unfold X; positivity,hX⟩,
    ⟨by unfold D; positivity,by unfold D; linarith [hD0,hDθ,show 144*(1+Cθ)/(hc' N*scw N^2)=144/(hc' N*scw N^2)+144*Cθ/(hc' N*scw N^2) by ring]⟩⟩
end ChaosF.Proofs
