module
public import RieszChaos.ProofsB.InfoData.PerturbBracketJets
public import RieszChaos.ProofsB.InfoData.PerturbBumpCovector
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset
open scoped ContDiff

/-- Sine and cosine have scalar derivative bounds at every order. -/
theorem w1_trig_iterated_bound (n : ℕ) :
    (∀ x,‖iteratedFDeriv ℝ n Real.sin x‖≤1) ∧
    (∀ x,‖iteratedFDeriv ℝ n Real.cos x‖≤1) := by
  simp_rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  induction n with
  | zero => exact ⟨fun x=>by simpa using Real.abs_sin_le_one x,fun x=>by simpa using Real.abs_cos_le_one x⟩
  | succ n ih =>
    refine ⟨fun x=>?_,fun x=>?_⟩
    · rw [iteratedDeriv_succ',Real.deriv_sin]
      exact ih.2 x
    · rw [iteratedDeriv_succ',show deriv Real.cos = -Real.sin from Real.deriv_cos',iteratedDeriv_neg,abs_neg]
      exact ih.1 x

/-- Uniform all positive phase jets of the affine exponent at an
admissible parameter. Unlike a bare polynomial-growth bound, this
can be composed with parameter variations without a tail-dependent
factor. -/
theorem w1_perturb_potential_positive_jets (M n : ℕ) (C : ℕ→ℝ) (L : ℝ)
    (hn : n ≤ M+10) :
    ∃ A : ℝ,0<A ∧ ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h→∀ η∈doubledParameterBox a ell,
      ∀ r : ℕ, 1 ≤ r → r ≤ n →∀ z,‖iteratedFDeriv ℝ r (w1PerturbPotential L B h η) z‖≤A := by
  obtain ⟨J,hJ,hjb⟩ := w1_bracket_positive_jets n
  let Q : Phase→L[ℝ] ℝ := L • (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)).comp (ContinuousLinearMap.snd ℝ Pos Pos)
  let D := max 1 ‖Q‖
  let S := ∑ j∈range (n+1),|C j|
  let A := J+D^n+3*S
  have hD : 1≤D := le_max_left _ _
  have hS : 0≤S := sum_nonneg fun _ _=>abs_nonneg _
  refine ⟨A,by unfold A; positivity,?_⟩
  intro m ell a B h H η hη r hr hrn z
  have hrM := hrn.trans hn
  have hsin : ‖iteratedFDeriv ℝ r (fun z : Phase=>Real.sin (L*(velocity z) 0)) z‖≤D^n := by
    change ‖iteratedFDeriv ℝ r (Real.sin ∘ Q) z‖≤D^n
    have hsinC : ContDiff ℝ r Real.sin := Real.contDiff_sin
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right Q hsinC z le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [prod_const,card_univ,Fintype.card_fin]
    exact (mul_le_mul ((w1_trig_iterated_bound r).1 _) (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) r)
      (by positivity) (by norm_num)).trans (by rw [one_mul]; exact pow_le_pow_right₀ hD hrn)
  have hCr : C r≤S := (le_abs_self _).trans
    (single_le_sum (f:=fun i=>|C i|) (fun i _=>abs_nonneg _) (mem_range.mpr (by omega)))
  have hB : ContDiffAt ℝ r B z := (H.background_reg.of_le (by exact_mod_cast hrM)).contDiffAt
  have hh (i : Fin ell) : ContDiffAt ℝ r (h i) z :=
    ((H.bump_reg i).of_le (by exact_mod_cast hrM)).contDiffAt
  have hS' : ContDiffAt ℝ r (fun z : Phase=>∑ i,η i*h i z) z :=
    (ContDiff.sum (fun i _=>(contDiff_const.mul (H.bump_reg i)))) |>.of_le (by exact_mod_cast hrM) |>.contDiffAt
  have hsb : ‖iteratedFDeriv ℝ r (fun z : Phase=>∑ i,η i*h i z) z‖≤2*C r := by
    rw [iteratedFDeriv_fun_sum_apply (fun i _=>contDiffAt_const.mul (hh i))]
    calc
      _ ≤ ∑ i,‖iteratedFDeriv ℝ r (fun z=>η i*h i z) z‖ := norm_sum_le _ _
      _ = ∑ i,|η i| * ‖iteratedFDeriv ℝ r (h i) z‖ := by
        apply sum_congr rfl
        intro i _
        rw [show (fun z=>η i*h i z)=(fun z=>η i • h i z) by rfl,
          iteratedFDeriv_const_smul_apply' (hh i),norm_smul,Real.norm_eq_abs]
      _ ≤ ∑ i,2*a*‖iteratedFDeriv ℝ r (h i) z‖ := sum_le_sum fun i _=>
        mul_le_mul_of_nonneg_right (hη i) (norm_nonneg _)
      _ = 2*a*(∑ i,‖iteratedFDeriv ℝ r (h i) z‖) := (mul_sum _ _ _).symm
      _ ≤ 2*a*(C r*(m:ℝ)^(3+r)) :=
        mul_le_mul_of_nonneg_left (H.bumps_bound r hrM z) (by linarith [H.a_pos])
      _ = 2*C r*(a*(m:ℝ)^(3+r)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (by norm_num) (H.const_nonneg r))
        (w1_perturb_amplitude H r hrM)
  have hjc : ContDiffAt ℝ r japaneseBracket z := (w1_jb_smooth.of_le (by simp)).contDiffAt
  have hsc : ContDiffAt ℝ r (fun z : Phase=>Real.sin (L*(velocity z) 0)) z := 
    (Real.contDiff_sin.comp Q.contDiff).contDiffAt
  unfold w1PerturbPotential
  rw [fun_iteratedFDeriv_add_apply ((hjc.neg.add hsc).add hB) hS',
    fun_iteratedFDeriv_add_apply (hjc.neg.add hsc) hB,
    fun_iteratedFDeriv_add_apply hjc.neg hsc]
  change ‖iteratedFDeriv ℝ r (-japaneseBracket) z+_+_+_‖≤A
  rw [iteratedFDeriv_neg_apply]
  have h1 := norm_add_le (-iteratedFDeriv ℝ r japaneseBracket z)
    (iteratedFDeriv ℝ r (fun z : Phase=>Real.sin (L*(velocity z) 0)) z)
  rw [norm_neg] at h1
  have h2 := norm_add_le (-iteratedFDeriv ℝ r japaneseBracket z+
    iteratedFDeriv ℝ r (fun z : Phase=>Real.sin (L*(velocity z) 0)) z) (iteratedFDeriv ℝ r B z)
  exact (norm_add_le _ _).trans (by unfold A; linarith [hjb r hr hrn z,h1,h2,hsin,H.background_bound r hrM z,hsb])

end RieszChaos.ProofsB
