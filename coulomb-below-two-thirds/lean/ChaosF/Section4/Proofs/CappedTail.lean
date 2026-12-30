module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.CappedMean
public import RepulsiveChaos.Likelihood.Stop

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem capped_phase_tail (T pad Cf cf a : ℝ) (hCf : 0<Cf) (hcf : 0<cf) (ha : 0<a) :
    ∃ N₀ : ℕ, ∀ f, BaseData T pad Cf cf f → ∀ N≥N₀, 2≤N →
      ∀ t∈Set.Icc 0 T, SampleGood (a+1) 1 (productLaw f t N) {Z : Config N | ∀ i, ‖Z i‖≤(N:ℝ)^3} := by
  obtain ⟨K,hK,hK'⟩ := dns_stop_product_tail T pad Cf cf hCf hcf
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge (2/cf*(a+K+2))
  refine ⟨N₀,?_⟩
  intro f hf N hN hN2 t ht
  have hn : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn' : (0:ℝ)<N := by linarith
  have hpre : 2/cf*(a+K+2)≤(N:ℝ) := hN₀.trans (by exact_mod_cast hN)
  have h1 : a+K+2≤cf/2*(N:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hpre (by positivity : 0≤cf/2)
    have he : cf/2*(2/cf*(a+K+2))=a+K+2 := by field_simp
    rwa [he] at h
  have hp : likelihoodScale N≤(N:ℝ) := by
    unfold likelihoodScale
    nth_rw 2 [←Real.rpow_one (N:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  let H := {Z : Config N | ∀ i, ‖Z i‖≤(N:ℝ)^3}
  have hHm : MeasurableSet H := by
    have he : H=⋂ i : Fin N, {Z : Config N | ‖Z i‖≤(N:ℝ)^3} := by ext Z; simp [H]
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).norm measurable_const
  have he : Hᶜ={Z : Config N | ∃ i,(N:ℝ)^3<‖Z i‖} := by ext Z; simp [H,not_le]
  refine ⟨hHm,?_⟩
  rw [he,one_mul]
  refine (hK' f hf.toDensData t ht N ((N:ℝ)^3)).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ Real.exp ((N:ℝ)*K)*Real.exp (-(cf/2)*(N:ℝ)^3) := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ((N:ℝ)*K)]) (Real.exp_pos _).le
    _ = Real.exp ((N:ℝ)*K-(cf/2)*(N:ℝ)^3) := by rw [←Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hh : (N:ℝ)^2≤(N:ℝ)^3 := by nlinarith [mul_nonneg (sq_nonneg (N:ℝ)) (show 0≤(N:ℝ)-1 by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right h1 hn'.le,mul_le_mul_of_nonneg_left hh (by positivity : 0≤cf/2),
        mul_le_mul_of_nonneg_left hp (show 0≤a+1 by linarith)])
end ChaosF.Proofs
