module
public import ChaosF.Section4.Proofs.ContactStepArithmetic
public import ChaosF.Section4.Proofs.ContactErrorBound
public import ChaosF.Section4.Proofs.ContactJumpPrice

@[expose] public section
namespace ChaosF.Proofs
open Set Classical MeasureTheory
set_option backward.isDefEq.respectTransparency false

theorem contact_step_test_rates (N : ℕ) (hN : 1≤N) (B : ℝ) (hB : 1≤B) :
    let a := hc (scH N) N/B
    let r := contactRPlus N
    let A := 6/B
    let L := a/r
    let K := A+6*L
    let X := (36*L+6*A)*r⁻¹
    let D := 72*r⁻¹*L+12*r⁻¹*A
    (0≤K ∧ K≤12/scW N) ∧
    (0≤X ∧ X≤72/(hc (scH N) N*scW N^2)) ∧
    (0≤D ∧ D≤144/(hc (scH N) N*scW N^2)) := by
  intro a r A L K X D
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hB' : 0<B := zero_lt_one.trans_le hB
  have hW : 0<scW N := by unfold scW powScale; positivity
  have hW1 : scW N≤1 := by unfold scW powScale; exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])
  have hhc : 0<hc (scH N) N := by unfold hc scH scD scW powScale; positivity
  have hr : r=hc (scH N) N*scW N := (contact_step_scales N hN).2.1
  have hr0 : 0<r := by rw [hr]; positivity
  have hL : L=1/(B*scW N) := by unfold L a; rw [hr]; field_simp
  have hL' : L≤1/scW N := by
    rw [hL]
    exact div_le_div_of_nonneg_left (by norm_num) hW (le_mul_of_one_le_left hW.le hB)
  have hA : A≤6/scW N := by
    unfold A
    exact div_le_div_of_nonneg_left (by norm_num) hW (hW1.trans hB)
  have hA0 : 0≤A := by unfold A; positivity
  have hL0 : 0≤L := by unfold L a; positivity
  refine ⟨⟨by dsimp [K]; positivity,?_⟩,⟨by dsimp [X]; positivity,?_⟩,⟨by dsimp [D]; positivity,?_⟩⟩
  · dsimp only [K]
    calc
      _ ≤ 6/scW N+6*(1/scW N) := add_le_add hA (mul_le_mul_of_nonneg_left hL' (by norm_num))
      _ = _ := by ring
  · dsimp only [X]
    calc
      _ ≤ (36*(1/scW N)+6*(6/scW N))*r⁻¹ :=
        mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hL' (by norm_num)) (mul_le_mul_of_nonneg_left hA (by norm_num))) (inv_nonneg.mpr hr0.le)
      _ = _ := by rw [hr]; field_simp; ring
  · dsimp only [D]
    calc
      _ ≤ 72*r⁻¹*(1/scW N)+12*r⁻¹*(6/scW N) :=
        add_le_add (mul_le_mul_of_nonneg_left hL' (by positivity))
          (mul_le_mul_of_nonneg_left hA (by positivity))
      _ = _ := by rw [hr]; field_simp; ring

theorem contact_price_sum_bound {N : ℕ} (P : Work.Pars) (hε : 0<P.ε)
    (U : Finset (Fin N)) (hcard : (U.card:ℝ)≤P.k) (γ : ℝ→Config N) (u : ℝ) :
    contactPriceSum P.ε U γ u ≤ P.k^2*Work.s P N^2 := by
  have hk : 0≤P.k := (Nat.cast_nonneg _).trans hcard
  have hs : 0≤Work.s P N^2 := sq_nonneg _
  unfold contactPriceSum
  calc
    _ ≤ ∑ i∈U,∑ l∈U.filter (fun l=>i<l),Work.s P N^2 := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro l hl
      rw [←contact_price_eq P hε]
      exact mul_le_of_le_one_right hs (contact_price_mu_le_one P.ε hε _ (norm_nonneg _))
    _ ≤ ∑ _i∈U,∑ _l∈U,Work.s P N^2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _=>hs)
    _ = ((U.card:ℝ)^2)*Work.s P N^2 := by simp [nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard _) hs

theorem contact_price_integral_bound {N : ℕ} (P : Work.Pars) (hε : 0<P.ε)
    (U : Finset (Fin N)) (hcard : (U.card:ℝ)≤P.k) (γ : ℝ→Config N) (tf : ℝ) (htf : 0≤tf)
    (hi : IntervalIntegrable (contactPriceSum P.ε U γ) volume 0 tf) :
    (∫ u in (0:ℝ)..tf,contactPriceSum P.ε U γ u)≤P.k^2*Work.s P N^2*tf := by
  calc
    _ ≤ ∫ u in (0:ℝ)..tf,P.k^2*Work.s P N^2 :=
      intervalIntegral.integral_mono_on htf hi intervalIntegrable_const
        (fun u hu=>contact_price_sum_bound P hε U hcard γ u)
    _ = _ := by simp [intervalIntegral.integral_const,smul_eq_mul]; ring

end ChaosF.Proofs
