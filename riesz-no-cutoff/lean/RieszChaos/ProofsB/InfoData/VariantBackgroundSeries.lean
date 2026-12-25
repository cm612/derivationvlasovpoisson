module
public import RieszChaos.ProofsB.InfoData.PerturbInterface
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset
open scoped ContDiff

/-- Pointwise derivative cost of a block: summing coefficients against
disjoint bump bounds costs no additional active dimension. -/
theorem w1_variant_background_block_bound {M ell : ℕ}
    (h : Fin ell → Phase → ℝ) (hr : ∀ i,ContDiff ℝ M (h i))
    (η : ParameterSpace ell) (a : ℝ) (ha : 0≤a)
    (hη : ∀ i,|η i|≤a) (r : ℕ) (hM : r≤M) (z : Phase) :
    ‖iteratedFDeriv ℝ r (fun z=>∑ i,η i*h i z) z‖≤a*(∑ i,‖iteratedFDeriv ℝ r (h i) z‖) := by
  have hh (i : Fin ell) : ContDiffAt ℝ r (h i) z := ((hr i).of_le (by exact_mod_cast hM)).contDiffAt
  rw [iteratedFDeriv_fun_sum_apply (fun i _=>contDiffAt_const.mul (hh i))]
  calc
    _≤∑ i,‖iteratedFDeriv ℝ r (fun z=>η i*h i z) z‖ := norm_sum_le _ _
    _=∑ i,|η i| *‖iteratedFDeriv ℝ r (h i) z‖ := by
      apply sum_congr rfl
      intro i _
      rw [show (fun z=>η i*h i z)=(fun z=>η i • h i z) by rfl,
        iteratedFDeriv_const_smul_apply' (hh i),norm_smul,Real.norm_eq_abs]
    _≤∑ i,a*‖iteratedFDeriv ℝ r (h i) z‖ := sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (hη i) (norm_nonneg _)
    _=_ := (mul_sum _ _ _).symm

/-- Every frozen background of the same countable block series is
an admissible W1PerturbInput. This is uniform over the active block
and all frozen values, including the doubled active box. -/
theorem w1_variant_background_series (M : ℕ) (hM : 6≤M)
    (m ell : ℕ → ℕ) (a C : ℕ → ℝ)
    (h : ∀ j,Fin (ell j) → Phase → ℝ)
    (hm : ∀ j,2≤m j) (ha : ∀ j,0<a j)
    (hsmall : ∀ j,a j≤(m j:ℝ)^(-(M+25:ℝ)))
    (hC : ∀ r,0≤C r)
    (hr : ∀ j i,ContDiff ℝ (M+10:ℕ) (h j i))
    (hb : ∀ j r,r≤M+10→∀ z,∑ i,‖iteratedFDeriv ℝ r (h j i) z‖≤C r*(m j:ℝ)^(3+r))
    (hsum : ∀ r≤M+10,Summable (fun j=>a j*(C r*(m j:ℝ)^(3+r)))) :
    ∃ C' : ℕ→ℝ,(∀ r,0≤C' r) ∧
    ∀ j : ℕ,∀ p : ∀ k : {k : ℕ // k≠j},ParameterSpace (ell k.1),
      (∀ k i,|p k i|≤a k.1)→
      W1PerturbInput M (m j) (ell j) (a j) C'
        (fun z=>∑' k : {k : ℕ // k≠j},∑ i,p k i*h k.1 i z) (h j) := by
  let v (r j : ℕ) := a j*(C r*(m j:ℝ)^(3+r))
  have hv (r j : ℕ) : 0≤v r j := by unfold v; exact mul_nonneg (ha j).le (mul_nonneg (hC r) (by positivity))
  let C' (r : ℕ) := C r+∑' j,v r j
  have hC' (r : ℕ) : 0≤C' r := add_nonneg (hC r) (tsum_nonneg (fun j=>hv r j))
  refine ⟨C',hC',?_⟩
  intro j p hp
  let I := {k : ℕ // k≠j}
  let G (k : I) (z : Phase) := ∑ i,p k i*h k.1 i z
  have hG (k : I) : ContDiff ℝ (M+10:ℕ) (G k) :=
    ContDiff.sum (fun i _=>contDiff_const.mul (hr k.1 i))
  have hvsub (r : ℕ) (hr' : (r:ℕ∞)≤(M+10:ℕ)) : Summable (fun k : I=>v r k.1) :=
    (hsum r (by exact_mod_cast hr')).subtype _
  have hGb (r : ℕ) (k : I) (z : Phase) (hr' : (r:ℕ∞)≤(M+10:ℕ)) : ‖iteratedFDeriv ℝ r (G k) z‖≤v r k.1 :=
    (w1_variant_background_block_bound (h k.1) (hr k.1) (p k) (a k.1) (ha k.1).le (hp k)
      r (by exact_mod_cast hr') z).trans (mul_le_mul_of_nonneg_left (hb k.1 r (by exact_mod_cast hr') z) (ha k.1).le)
  have hB := contDiff_tsum hG hvsub hGb
  have hBB (r : ℕ) (hr' : r≤M+10) (z : Phase) :
      ‖iteratedFDeriv ℝ r (fun z=>∑' k : I,G k z) z‖≤C' r := by
    have hr'' : (r:ℕ∞)≤(M+10:ℕ) := by exact_mod_cast hr'
    rw [iteratedFDeriv_tsum_apply hG hvsub hGb hr'' z]
    have hsum' : Summable (fun k : I=>‖iteratedFDeriv ℝ r (G k) z‖) :=
      .of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>hGb r k z hr'') (hvsub r hr'')
    calc
      _≤∑' k : I,‖iteratedFDeriv ℝ r (G k) z‖ := norm_tsum_le_tsum_norm hsum'
      _≤∑' k : I,v r k.1 := hsum'.tsum_le_tsum (fun k=>hGb r k z hr'') (hvsub r hr'')
      _≤∑' k : ℕ,v r k := by
        exact (hsum r hr').tsum_subtype_le (v r) {k : ℕ | k ≠ j} (fun k=>hv r k)
      _≤C' r := by unfold C'; linarith [hC r]
  refine ⟨hM,hm j,ha j,hsmall j,hC',hB,hr j,hBB,?_⟩
  intro r hr' z
  refine (hb j r hr' z).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold C'
  exact le_add_of_nonneg_right (tsum_nonneg (fun k=>hv r k))

end RieszChaos.ProofsB
