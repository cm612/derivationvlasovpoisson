module
public import RieszChaos.ProofsB.InfoData.PerturbRelativeLogAll
public import RieszChaos.ProofsB.InfoData.PerturbInitialParam

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset
open scoped ContDiff

/-- Actual parameter derivatives of the normalized initial datum,
on the doubled box, with a dimension-free constant independent of
L, m, ell, and the frozen blocks. -/
theorem w1_perturb_initial_param_opnorm {M : ℕ} (C : ℕ → ℝ) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℝ) (m ell : ℕ) (a : ℝ)
      (B : Phase → ℝ) (h : Fin ell → Phase → ℝ),
      W1PerturbInput M m ell a C B h →
      ∀ z : Phase, ContDiffOn ℝ n (fun η=>Real.log (w1PerturbDatum L B h η z)) (doubledParameterBox a ell) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ n → ∀ η ∈ doubledParameterBox a ell,
          ‖iteratedFDerivWithin ℝ j (fun ξ=>Real.log (w1PerturbDatum L B h ξ z)) (doubledParameterBox a ell) η‖≤K*(m:ℝ)^(3*j) := by
  let D := 1+|C 0|
  let K := D+w1RelativeLogConstantN n*D^n
  have hD : 1 ≤ D := by unfold D; linarith [abs_nonneg (C 0)]
  have hK : 0 < K := by
    unfold K
    have := w1RelativeLogConstantN_pos n
    positivity
  refine ⟨K,hK,?_⟩
  intro L m ell a B h H
  let s := doubledParameterBox a ell
  let Z := w1Partition L B h
  let R := C 0*(m:ℝ)^3
  have hu : UniqueDiffOn ℝ s := w1_doubled_uniqueDiff H.a_pos ell
  have hR : 0 ≤ R := mul_nonneg (H.const_nonneg 0) (by positivity)
  obtain ⟨p,hp,hrel⟩ := w1_partition_taylor_all H L
  have hsub : s ⊆ w1OpenParamBox a ell := w1Doubled_subset_open H.a_pos ell
  have hp' := (hp.of_le (show (n:ℕ∞ω)≤↑(⊤:ℕ∞) by simp)).mono hsub
  have hZ : ContDiffOn ℝ n Z s := hp'.contDiffOn
  have hz (x : ParameterSpace ell) (hx : x ∈ s) : 0 < Z x := (hrel x (hsub hx)).1
  have hr (i : ℕ) (_hi : 1 ≤ i) (hj : i ≤ n) (x : ParameterSpace ell) (hx : x ∈ s) :
      ‖iteratedFDerivWithin ℝ i Z s x‖ ≤ R^i*Z x := by
    rw [←hp'.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hj) hu hx]
    exact (hrel x (hsub hx)).2 i
  obtain ⟨hlog,hlogb⟩ := w1_relative_partition_log_N n s Z R hu hZ hz hR hr
  let F (z : Phase) (x : ParameterSpace ell) :=
    -japaneseBracket z+Real.sin (L*(velocity z) 0)+B z+w1ParamLinear h z x
  have hF (z : Phase) : ContDiff ℝ n (F z) :=
    contDiff_const.add (w1ParamLinear h z).contDiff
  have he (z : Phase) : EqOn (fun x=>Real.log (w1PerturbDatum L B h x z))
      (fun x=>F z x-Real.log (Z x)) s := by
    intro x hx
    unfold w1PerturbDatum
    change Real.log (w1PerturbWeight L B h x z / Z x)=_
    unfold w1PerturbWeight
    rw [Real.log_div (Real.exp_ne_zero _) (hz x hx).ne']
    unfold F
    simp only [Real.log_exp,w1ParamLinear_apply]
  intro z
  refine ⟨((hF z).contDiffOn.sub hlog).congr (fun x hx=>(he z hx)),?_⟩
  intro j hj hj3 x hx
  have hja : (j:ℕ∞ω) ≤ n := by exact_mod_cast hj3
  have hjDer : ‖iteratedFDerivWithin ℝ j (F z) s x‖ ≤ R := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu ((hF z).of_le hja).contDiffAt hx]
    exact (w1_affine_jet_norm _ _ _ _ hj).trans (w1ParamLinear_norm H z)
  have hb : ‖iteratedFDerivWithin ℝ j (fun y=>Real.log (w1PerturbDatum L B h y z)) s x‖
      ≤ R+w1RelativeLogConstantN n*R^j := by
    rw [iteratedFDerivWithin_congr (he z) hx j]
    change ‖iteratedFDerivWithin ℝ j (F z - fun x => Real.log (Z x)) s x‖ ≤ _
    rw [iteratedFDerivWithin_sub_apply (((hF z).of_le hja).contDiffWithinAt)
        ((hlog.of_le hja) x hx) hu hx]
    exact (norm_sub_le _ _).trans (add_le_add hjDer (hlogb j hj hj3 x hx))
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from by linarith [H.m_ge])
  have hc : C 0 ≤ D := by unfold D; linarith [le_abs_self (C 0)]
  have hR' : R ≤ D*(m:ℝ)^3 := mul_le_mul_of_nonneg_right hc (by positivity)
  have hp3 : (m:ℝ)^3 ≤ (m:ℝ)^(3*j) := pow_le_pow_right₀ hm (by omega)
  have hpj : (m:ℝ)^(3*j) ≤ (m:ℝ)^(3*j) := le_rfl
  have hDj : D^j ≤ D^n := pow_le_pow_right₀ hD hj3
  have hb' : R+w1RelativeLogConstantN n*R^j ≤ K*(m:ℝ)^(3*j) := by
    calc
      _ ≤ D*(m:ℝ)^3+w1RelativeLogConstantN n*(D*(m:ℝ)^3)^j := add_le_add hR'
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hR' _) (w1RelativeLogConstantN_pos n).le)
      _ ≤ D*(m:ℝ)^(3*j)+w1RelativeLogConstantN n*(D^n*(m:ℝ)^(3*j)) := by
        rw [mul_pow,←pow_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hp3 (by linarith))
          (mul_le_mul_of_nonneg_left
            (mul_le_mul hDj hpj (by positivity) (by positivity)) (w1RelativeLogConstantN_pos n).le)
      _ = _ := by unfold K; ring
  exact hb.trans hb'


end RieszChaos.ProofsB
