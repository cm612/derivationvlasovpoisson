module
public import RieszChaos.ProofsB.InfoData.PerturbExistenceReduction
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset
open scoped ContDiff

/-- Direct weighted Faà di Bruno estimate: a flow with bounded
positive-order derivatives and comparable phase brackets transports
every polynomially weighted initial derivative, with no loss in order. -/
theorem w1_weighted_transport {M : ℕ} {T : ℝ} {g : Phase → ℝ}
    {ψ : ℝ → Phase → Phase}
    (hg : ContDiff ℝ (M:ℕ∞) g)
    (hgdec : ∀ j ≤ M, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z,
      japaneseBracket z^k*‖iteratedFDeriv ℝ j g z‖ ≤ C)
    (hψ : ∀ t ∈ fixedTimeInterval T, ContDiff ℝ (M:ℕ∞) (ψ t))
    {D A : ℝ} (hD : 1 ≤ D) (hA : 0 ≤ A)
    (hDb : ∀ t ∈ fixedTimeInterval T, ∀ z, ∀ i : ℕ, 1 ≤ i → i ≤ M →
      ‖iteratedFDeriv ℝ i (ψ t) z‖ ≤ D^i)
    (hcmp : ∀ t ∈ fixedTimeInterval T,∀ z,
      japaneseBracket z ≤ A*japaneseBracket (ψ t z)) :
    (∀ t ∈ fixedTimeInterval T, ContDiff ℝ (M:ℕ∞) (g ∘ ψ t)) ∧
    ∀ j ≤ M,∀ k : ℕ,∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ fixedTimeInterval T,∀ z,
      japaneseBracket z^k*‖iteratedFDeriv ℝ j (g ∘ ψ t) z‖ ≤ C := by
  refine ⟨fun t ht=>hg.comp (hψ t ht),?_⟩
  intro j hj k
  classical
  have hdec (i : Fin (M+1)) := hgdec i (by omega : (i:ℕ) ≤ M) k
  choose R hR hd using hdec
  let C := ∑ i : Fin (M+1),R i
  have hC : 0 ≤ C := sum_nonneg fun i _=>hR i
  have hb (i : ℕ) (hi : i ≤ M) (z : Phase) :
      ‖iteratedFDeriv ℝ i g z‖ ≤ C/(japaneseBracket z)^k := by
    let I : Fin (M+1) := ⟨i,by omega⟩
    have h := hd I z
    have hIR : R I ≤ C := single_le_sum (fun i _=>hR i) (mem_univ I)
    apply (le_div_iff₀ (pow_pos (japaneseBracket_pos z) k)).2
    rw [mul_comm]
    exact h.trans hIR
  refine ⟨A^k*((j.factorial:ℝ)*C*D^j),by positivity,?_⟩
  intro t ht z
  have hcomp := norm_iteratedFDeriv_comp_le hg (hψ t ht) (by exact_mod_cast hj) z
    (C:=C/(japaneseBracket (ψ t z))^k) (D:=D)
    (fun i hi=>hb i (hi.trans hj) _)
    (fun i hi1 hi=>hDb t ht z i hi1 (hi.trans hj))
  have hW : japaneseBracket z^k ≤ A^k*(japaneseBracket (ψ t z))^k := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (japaneseBracket_pos z).le (hcmp t ht z) _
  calc
    _ ≤ japaneseBracket z^k*((j.factorial:ℝ)*(C/(japaneseBracket (ψ t z))^k)*D^j) :=
      mul_le_mul_of_nonneg_left hcomp (pow_nonneg (japaneseBracket_pos z).le k)
    _ ≤ A^k*(japaneseBracket (ψ t z))^k*((j.factorial:ℝ)*(C/(japaneseBracket (ψ t z))^k)*D^j) :=
      mul_le_mul_of_nonneg_right hW (mul_nonneg (mul_nonneg (by positivity)
        (div_nonneg hC (pow_nonneg (japaneseBracket_pos (ψ t z)).le k))) (pow_nonneg (by linarith) j))
    _ = _ := by field_simp [(japaneseBracket_pos (ψ t z)).ne']

/-- Phase-bracket equivalence with the product norm for transport. -/
theorem w1_jb_norm_comparison (z : Phase) :
    max 1 ‖z‖ ≤ japaneseBracket z ∧ japaneseBracket z ≤ 1+2*‖z‖ := by
  have hc := w1_jb_component_le z
  have h0 : 1 ≤ japaneseBracket z := by
    unfold japaneseBracket
    apply (Real.le_sqrt (by norm_num) (by linarith [phaseNormSq_nonneg z])).2
    linarith [phaseNormSq_nonneg z]
  refine ⟨max_le h0 (by rw [Prod.norm_def]; exact max_le hc.1 hc.2),?_⟩
  have h1 : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h2 : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  unfold japaneseBracket phaseNormSq
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity,?_⟩
  nlinarith [norm_nonneg z,sq_nonneg ‖z‖,mul_nonneg (sub_nonneg.mpr h1) (add_nonneg (norm_nonneg z) (norm_nonneg z.1)),
    mul_nonneg (sub_nonneg.mpr h2) (add_nonneg (norm_nonneg z) (norm_nonneg z.2))]

/-- If the forward characteristic grows at most affinely, its inverse
has the bracket comparison needed by the weighted estimate. -/
theorem w1_inverse_weight_comparison {T A : ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hA : 0 ≤ A)
    (hinv : ∀ t ∈ fixedTimeInterval T, ∀ z,φ t 0 (φ 0 t z)=z)
    (hg : ∀ t ∈ fixedTimeInterval T,∀ y,‖φ t 0 y‖≤A*(1+‖y‖)) :
    ∀ t ∈ fixedTimeInterval T,∀ z,
      japaneseBracket z≤(1+4*A)*japaneseBracket (φ 0 t z) := by
  intro t ht z
  let y := φ 0 t z
  have hy1 := (w1_jb_norm_comparison y).1
  have hb : 1 + ‖y‖ ≤ 2*japaneseBracket y := by
    linarith [le_max_left (1:ℝ) ‖y‖,le_max_right (1:ℝ) ‖y‖]
  have hz := hg t ht y
  change ‖φ t 0 (φ 0 t z)‖ ≤ A*(1+‖y‖) at hz
  rw [hinv t ht z] at hz
  calc
    _ ≤ 1+2*‖z‖ := (w1_jb_norm_comparison z).2
    _ ≤ japaneseBracket y+2*(A*(1+‖y‖)) := by linarith [le_max_left (1:ℝ) ‖y‖]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hb hA]

/-- The bracket comparison follows directly from Gronwall for the
forward flow, using compactness of its trajectory through zero. -/
theorem w1_flow_weight_comparison {T : ℝ} (_hT : 0 ≤ T)
    {F : ℝ → Phase → Phase} {K : NNReal} {φ : ℝ → ℝ → Phase → Phase}
    (hFc : Continuous (Function.uncurry F))
    (hF : ∀ t,LipschitzWith K (F t)) (hφ : CoulombCutoff.IsTimeDepFlow F φ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ fixedTimeInterval T,∀ z,
      japaneseBracket z ≤ A*japaneseBracket (φ 0 t z) := by
  have hc : Continuous (fun t=>φ t 0 0) :=
    continuous_iff_continuousAt.mpr fun t=>(hφ.deriv 0 0 t).continuousAt
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_bound_of_continuousOn hc.continuousOn
  let A := |B|+Real.exp (K*T)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨1+4*A,by positivity,w1_inverse_weight_comparison hA ?_ ?_⟩
  · intro t ht z
    rw [←CoulombCutoff.timedepFlow_comp hFc hF hφ t 0 t z,hφ.self]
  · intro t ht y
    have hd := CoulombCutoff.timedep_dist_le hF (hφ.deriv 0 y) (hφ.deriv 0 0) 0 t
    rw [hφ.self,hφ.self,dist_eq_norm,dist_eq_norm,sub_zero,sub_zero,abs_of_nonneg ht.1] at hd
    have hde : ‖φ t 0 y-φ t 0 0‖ ≤ ‖y‖*Real.exp (K*T) :=
      hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht.2 K.2)) (norm_nonneg _))
    have hb : ‖φ t 0 0‖ ≤ |B| := (hB t ht).trans (le_abs_self B)
    calc
      _ ≤ ‖φ t 0 y-φ t 0 0‖+‖φ t 0 0‖ := by
        have h := norm_add_le (φ t 0 y-φ t 0 0) (φ t 0 0)
        rwa [sub_add_cancel] at h
      _ ≤ ‖y‖*Real.exp (K*T)+|B| := add_le_add hde hb
      _ ≤ _ := by unfold A; nlinarith [mul_nonneg (norm_nonneg y) (abs_nonneg B),Real.exp_pos ((K:ℝ)*T)]

end RieszChaos.ProofsB
