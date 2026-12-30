module
public import RieszChaos.ProofsB.InfoData.PerturbPartitionAll
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset
open scoped ContDiff

noncomputable def w1RelativeLogConstantN (n : ℕ) : ℝ :=
  (n.factorial:ℝ)*(1+∑ j∈range (n+1),‖iteratedFDerivWithin ℝ j Real.log (Ioi 0) 1‖)

theorem w1RelativeLogConstantN_pos (n : ℕ) : 0 < w1RelativeLogConstantN n := by
  unfold w1RelativeLogConstantN
  have hf : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  positivity

/-- Relative derivative bounds of a positive partition imply log
derivative bounds without using a lower bound on the partition.
Normalize by its value at the point being differentiated, so
the scalar log derivatives are evaluated exactly at 1. -/
theorem w1_relative_partition_log_N (n : ℕ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ (s : Set V) (Z : V→ℝ) (R : ℝ),
      UniqueDiffOn ℝ s → ContDiffOn ℝ n Z s → (∀ x ∈ s, 0 < Z x) → 0 ≤ R →
      (∀ (i : ℕ), 1 ≤ i → i ≤ n → ∀ x ∈ s,
        ‖iteratedFDerivWithin ℝ i Z s x‖≤R^i*Z x)→
      ContDiffOn ℝ n (fun x=>Real.log (Z x)) s ∧
      ∀ (i : ℕ), 1 ≤ i → i ≤ n → ∀ x ∈ s,
        ‖iteratedFDerivWithin ℝ i (fun x=>Real.log (Z x)) s x‖≤w1RelativeLogConstantN n*R^i := by
  let B := 1+∑ j∈range (n+1),‖iteratedFDerivWithin ℝ j Real.log (Ioi 0) 1‖
  have hB : 0<B := by unfold B; positivity
  intro s Z R hu hZ hz hR hrel
  have hl : ContDiffOn ℝ n Real.log (Ioi 0) := contDiffOn_id.log (fun x hx=>ne_of_gt hx)
  have hU : UniqueDiffOn ℝ (Ioi (0:ℝ)) := isOpen_Ioi.uniqueDiffOn
  refine ⟨hZ.log (fun x hx=>(hz x hx).ne'),?_⟩
  intro i hi₁ hi₃ x hx
  let F : V→ℝ := (Z x)⁻¹ • Z
  have hxpos := hz x hx
  have hfpos (y : V) (hy : y∈s) : 0<F y := by
    change 0<(Z x)⁻¹*Z y
    exact mul_pos (inv_pos.mpr hxpos) (hz y hy)
  have hFx : F x=1 := by
    change (Z x)⁻¹*Z x=1
    exact inv_mul_cancel₀ hxpos.ne'
  have hF : ContDiffOn ℝ n F s := hZ.const_smul ((Z x)⁻¹)
  have hD (j : ℕ) (hj₁ : 1 ≤ j) (hj : j ≤ i) :
      ‖iteratedFDerivWithin ℝ j F s x‖≤R^j := by
    have hj₃ := hj.trans hi₃
    have hF' := iteratedFDerivWithin_const_smul_apply (a:=(Z x)⁻¹)
      ((hZ.of_le (by exact_mod_cast hj₃)) x hx) hu hx
    unfold F
    rw [hF',norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hxpos)]
    calc
      _ ≤ (Z x)⁻¹*(R^j*Z x) := mul_le_mul_of_nonneg_left (hrel j hj₁ hj₃ x hx) (by positivity)
      _ = _ := by field_simp
  have hC (j : ℕ) (hj : j ≤ i) : ‖iteratedFDerivWithin ℝ j Real.log (Ioi 0) (F x)‖≤B := by
    rw [hFx]
    have h := single_le_sum (f:=fun j=>‖iteratedFDerivWithin ℝ j Real.log (Ioi 0) 1‖)
      (fun j _=>norm_nonneg _) (mem_range.mpr (by omega : j < n+1))
    unfold B
    linarith
  have hc := norm_iteratedFDerivWithin_comp_le hl hF (by exact_mod_cast hi₃)
    hU hu (fun y hy=>hfpos y hy) hx hC hD
  have he : EqOn (fun y=>Real.log (Z y)) (fun y=>Real.log (F y)+Real.log (Z x)) s := by
    intro y hy
    change Real.log (Z y)=Real.log ((Z x)⁻¹*Z y)+Real.log (Z x)
    rw [Real.log_mul (inv_ne_zero hxpos.ne') (hz y hy).ne',Real.log_inv]
    ring
  rw [iteratedFDerivWithin_congr he hx i,iteratedFDerivWithin_add_const_apply hi₁ hu hx]
  refine hc.trans ?_
  change _ ≤ (n.factorial:ℝ)*B*R^i
  have hfact : (Nat.factorial i:ℝ)≤n.factorial := by exact_mod_cast Nat.factorial_le hi₃
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfact hB.le) (by positivity)

end RieszChaos.ProofsB
