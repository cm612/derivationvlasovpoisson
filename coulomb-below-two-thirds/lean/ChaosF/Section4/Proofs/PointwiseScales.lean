module
public import ChaosF.Section4.Proofs.PairInnerScales
public import RepulsiveChaos.Step.Rest.Scales

@[expose] public section
namespace ChaosF.Proofs
open Set Filter
open scoped Topology

/-- All elementary scales for the interior proof, with the
regErr and relative coefficient paid uniformly by strict powers. -/
theorem pointwise_aOne_bound (N : ℕ) (hN : 2≤N) : S4.aOne N≤5*(N:ℝ)^(-1/4:ℝ) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hqeq : (N:ℝ)⁻¹=(N:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg hn.le,Real.rpow_one]
  let x := (N:ℝ)^(-1/4:ℝ)
  have hh : scH N≤x := by unfold scH powScale x; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have ha : scD N*likelihoodScale N^(1/3:ℝ)≤x := by
    unfold scD likelihoodScale x
    rw [←Real.rpow_mul hn.le,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hq : charge N/scd N^2≤x := by
    unfold charge scd powScale x
    rw [hqeq,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have ha0 : a0 (scd N) N≤2*x := by unfold a0; linarith
  have hB₁ : scH N*(charge N/scd N^3)*scH N≤x := by
    unfold scH scd powScale charge x
    rw [hqeq]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_sub hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hB₂ : scH N*(charge N/scd N^3)*scds N≤x := by
    unfold scH scd scds powScale charge x
    rw [hqeq]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_sub hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  change S4.aOne N≤5*x
  unfold S4.aOne
  rw [mul_add]
  linarith

/-- Uniform smallness of the contact displacement, the relative
witness and the exterior displacement pair input. -/
theorem pointwise_smallness (Cl A : ℝ) (ml k : ℕ) (hCl : 0≤Cl) (hA : 0≤A) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N → ∀ β : ℝ,BetaRange β →
      let ε := coreRadius β N
      let h := scH N
      let d := scd N
      let L := logScale N
      0<ε ∧ ε≤d/16 ∧ 0<h ∧ 0<d ∧
      Step.regErr (Cl*L^ml) N≤d/8 ∧ Cl*L^ml*powScale (-20700) N≤1/2 ∧
      h^2*(A*L^k*S4.aOne N)≤powScale (-30) N*ε := by
  obtain ⟨N₁,h₁⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (1:ℝ) (329441*eta) (1/16) 0 (by norm_num [eta]) (by norm_num))
  obtain ⟨N₂,h₂⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (2*Cl) (20761*eta) (1/8) ml (by norm_num [eta]) (by norm_num))
  obtain ⟨N₃,h₃⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small Cl (20700*eta) (1/2) ml (by norm_num [eta]) (by norm_num))
  obtain ⟨N₄,h₄⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (5*A) (32730*eta) 1 k (by norm_num [eta]) one_pos)
  refine ⟨max N₁ (max N₂ (max N₃ N₄)),?_⟩
  intro N hN h2 β hβ ε h d L
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<h := Real.rpow_pos_of_pos hn _
  have hd : 0<d := Real.rpow_pos_of_pos hn _
  have hε : 0<ε := Real.rpow_pos_of_pos hn _
  have hL : 0≤L := by unfold L logScale RepulsiveChaos.logScale; apply Real.log_nonneg; nlinarith
  have hε' : ε≤(N:ℝ)^(-7/10:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hβ.1])
  have hεlo : (N:ℝ)^(-739/1000:ℝ)≤ε := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hβ.2])
  have hds : h≤scds N := by unfold h scH scds powScale; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  refine ⟨hε,?_,hh,hd,?_,?_,?_⟩
  · have he : (N:ℝ)^(-7/10:ℝ)=(N:ℝ)^(-(329441*eta))*d := by unfold d scd powScale; rw [←Real.rpow_add hn]; congr 1; norm_num [eta]
    have hb : (N:ℝ)^(-(329441*eta))≤1/16 := by simpa only [pow_zero,mul_one,one_mul] using h₁ N (by omega)
    rw [he] at hε'
    exact hε'.trans ((mul_le_mul_of_nonneg_right hb hd.le).trans_eq (by ring))
  · have he : h*scds N=(N:ℝ)^(-(20761*eta))*d := by unfold h d scH scd scds powScale; rw [←Real.rpow_add hn,←Real.rpow_add hn]; congr 1; norm_num [eta]
    have hb : (2*Cl)*L^ml*(N:ℝ)^(-(20761*eta))≤1/8 := h₂ N (by omega)
    unfold Step.regErr
    change Cl*L^ml*(h*(h+scds N))≤d/8
    calc
      _ ≤ Cl*L^ml*(h*(2*scds N)) := by gcongr; linarith
      _ = ((2*Cl)*L^ml)*(h*scds N) := by ring
      _ = ((2*Cl)*L^ml*(N:ℝ)^(-(20761*eta)))*d := by rw [he]; ring
      _ ≤ _ := by exact (mul_le_mul_of_nonneg_right hb hd.le).trans_eq (by ring)
  · have hb := h₃ N (by omega)
    simpa only [L,logScale,powScale,Int.cast_neg,Int.cast_ofNat,neg_mul] using hb
  · have hb : (5*A)*L^k*(N:ℝ)^(-(32730*eta))≤1 := h₄ N (by omega)
    have he : h^2*(N:ℝ)^(-1/4:ℝ)=(N:ℝ)^(-(32730*eta))*((powScale (-30) N)*((N:ℝ)^(-739/1000:ℝ))) := by
      unfold h scH powScale
      simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
      congr 1; norm_num [eta]
    calc
      _ ≤ h^2*(A*L^k*(5*(N:ℝ)^(-1/4:ℝ))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pointwise_aOne_bound N h2) (by positivity)) (sq_nonneg _)
      _ = (5*A)*L^k*(h^2*(N:ℝ)^(-1/4:ℝ)) := by ring
      _ = ((5*A)*L^k*(N:ℝ)^(-(32730*eta)))*(powScale (-30) N*((N:ℝ)^(-739/1000:ℝ))) := by rw [he]; ring
      _ ≤ 1*(powScale (-30) N*((N:ℝ)^(-739/1000:ℝ))) := mul_le_mul_of_nonneg_right hb (by unfold powScale; positivity)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hεlo (by unfold powScale; positivity)

end ChaosF.Proofs
