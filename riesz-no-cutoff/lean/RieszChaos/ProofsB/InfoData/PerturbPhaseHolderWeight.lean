module
public import RieszChaos.ProofsB.InfoData.PerturbJet
public import RieszChaos.ProofsB.InfoData.PerturbWeightedTransport

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset
open scoped ContDiff

/-- Reciprocal of the exact paper X_r weight. -/
noncomputable def w1PhaseWeight (z : Phase) : ℝ := (japaneseBracket z^10)⁻¹

theorem w1_phase_weight_slow : SlowW w1PhaseWeight := by
  refine ⟨fun z=>inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos z).le _),3^10,?_⟩
  intro z z' hz
  have hd : ‖japaneseBracket z-japaneseBracket z'‖≤2*‖z-z'‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _=>w1_jb_smooth.differentiable (by simp) x)
      (fun x _=>w1_jb_fderiv_bound x) (mem_univ _) (mem_univ _)
  rw [Real.norm_eq_abs] at hd
  have h1 : 1 ≤ japaneseBracket z' := (le_max_left _ _).trans (w1_jb_norm_comparison z').1
  have h : japaneseBracket z≤3*japaneseBracket z' := by linarith [le_abs_self (japaneseBracket z-japaneseBracket z')]
  have hPow := pow_le_pow_left₀ (japaneseBracket_pos z).le h 10
  unfold w1PhaseWeight
  rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀
    (pow_pos (japaneseBracket_pos z') _) (pow_pos (japaneseBracket_pos z) _),one_mul]
  simpa only [mul_pow] using hPow

theorem w1_phase_weight_flow {T A : ℝ} {φ : ℝ→ℝ→Phase→Phase}
    (hA : 0 ≤ A) (hcmp : ∀ t ∈ fixedTimeInterval T,∀ z,
      japaneseBracket z≤A*japaneseBracket (φ 0 t z)) :
    ∀ t : Icc 0 T,∀ z,w1PhaseWeight (φ 0 t z)≤A^10*w1PhaseWeight z := by
  intro t z
  have h := pow_le_pow_left₀ (japaneseBracket_pos z).le (hcmp t t.property z) 10
  unfold w1PhaseWeight
  rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀
    (pow_pos (japaneseBracket_pos (φ 0 t z)) _) (pow_pos (japaneseBracket_pos z) _),one_mul]
  simpa only [mul_pow] using h

/-- The precise initial datum has weighted Hölder jets through
every available order below M+10, uniformly in the pointwise weight. -/
theorem w1_initial_weighted_holder {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : W1PerturbInput M m ell a C B h)
    (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell)
    (L : ℝ) (r : ℕ) (hr : r+1≤M+10) :
    JetH w1PhaseWeight (1/2:ℝ) r ℝ (fun (_ : Unit) => w1PerturbDatum L B h η) ∧
    ∃ K : ℝ, 0≤K ∧ ∀ z,‖w1PerturbDatum L B h η z‖≤K*w1PhaseWeight z := by
  classical
  have hdec (i : Fin (r+2)) := w1_perturb_initial_rapid_decay M C L i
    (by omega : (i:ℕ)≤M+10) 10
  choose R hR hbd using hdec
  let K := ∑ i : Fin (r+2),R i
  have hK : 0≤K := sum_nonneg fun i _=>hR i
  have hder (j : ℕ) (hj : j≤r+1) (z : Phase) :
      ‖iteratedFDeriv ℝ j (w1PerturbDatum L B h η) z‖≤K*w1PhaseWeight z := by
    let i : Fin (r+2) := ⟨j,by omega⟩
    have hm := hbd i m ell a B h H η hη z
    have hRi : R i ≤ K := single_le_sum (fun i _=>hR i) (mem_univ i)
    unfold w1PhaseWeight
    rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (japaneseBracket_pos z) _),mul_comm]
    exact hm.trans hRi
  have hcd : ContDiff ℝ ((r+1:ℕ):ℕ∞) (w1PerturbDatum L B h η) :=
    (w1_perturb_contDiff H η L).of_le (by exact_mod_cast hr)
  refine ⟨jet_of_contDiff_succ w1_phase_weight_slow (by norm_num) (by norm_num) r hcd ⟨K,hder⟩,
    K,hK,fun z=>?_⟩
  simpa only [norm_iteratedFDeriv_zero] using hder 0 (by omega) z

end RieszChaos.ProofsB
