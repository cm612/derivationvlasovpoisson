module
public import CoulombCutoff.Setting.PhaseSpace
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.S7
open Set Metric
open CoulombCutoff (Pos)
open scoped ContDiff RealInnerProductSpace

/-- A bilinear product keeps the product of the two uniform jet
scales, with only the binomial factor four through order two. -/
theorem signed_incr_bilinear_jet_budget
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) (f : Pos → E) (g : Pos → F) (U : Set Pos) (hU : IsOpen U)
    (A D : ℝ) (hA : 0≤A) (hD : 0≤D)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    (hF : ∀ x∈U,∀ j≤(2:ℕ),‖iteratedFDeriv ℝ j f x‖≤A)
    (hG : ∀ x∈U,∀ j≤(2:ℕ),‖iteratedFDeriv ℝ j g x‖≤D) :
    ContDiffOn ℝ 2 (fun x => B (f x) (g x)) U ∧
    ∀ x∈U,∀ j≤(2:ℕ),‖iteratedFDeriv ℝ j (fun y => B (f y) (g y)) x‖≤4*‖B‖*A*D := by
  refine ⟨(B.contDiff.comp_contDiffOn hf).clm_apply hg,?_⟩
  intro x hx j hj
  have hs : UniqueDiffOn ℝ U := hU.uniqueDiffOn
  have hnx := hU.mem_nhds hx
  have hh := B.norm_iteratedFDerivWithin_le_of_bilinear hf hg hs hx
    (by exact_mod_cast hj : (j : ℕ∞ω)≤2)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hx] at hh
  refine hh.trans ?_
  have hsum : (∑ k ∈ Finset.range (j+1), (j.choose k:ℝ) *
    ‖iteratedFDeriv ℝ k f x‖ * ‖iteratedFDeriv ℝ (j-k) g x‖) ≤
    ∑ k ∈ Finset.range (j+1), (j.choose k:ℝ)*(A*D) := by
    apply Finset.sum_le_sum
    intro k hk
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hF x hx k (by have := Finset.mem_range.mp hk; omega))
        (hG x hx (j-k) (by omega)) (norm_nonneg _) hA) (by positivity)
  have h2 : (2:ℝ)^j≤4 := by interval_cases j <;> norm_num
  apply (mul_le_mul_of_nonneg_left hsum (norm_nonneg B)).trans
  rw [←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow]
  norm_num
  calc
    _ ≤ ‖B‖*(4*(A*D)) := by gcongr
    _ = _ := by ring

/-- Scalar multiplication does not change the product constant. -/
theorem signed_incr_smul_jet_budget
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Pos → ℝ) (g : Pos → F) (U : Set Pos) (hU : IsOpen U)
    (A D : ℝ) (hA : 0≤A) (hD : 0≤D)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    (hF : ∀ x∈U,∀ j≤(2:ℕ),‖iteratedFDeriv ℝ j f x‖≤A)
    (hG : ∀ x∈U,∀ j≤(2:ℕ),‖iteratedFDeriv ℝ j g x‖≤D) :
    ContDiffOn ℝ 2 (fun x => f x • g x) U ∧
      ∀ x∈U,∀ j≤(2:ℕ),‖iteratedFDeriv ℝ j (fun y => f y • g y) x‖≤4*A*D := by
  let B : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  have hB : ‖B‖≤1 := ContinuousLinearMap.opNorm_lsmul_le
  obtain ⟨hreg,hjet⟩ := signed_incr_bilinear_jet_budget B f g U hU A D hA hD hf hg hF hG
  refine ⟨hreg,fun x hx j hj => (hjet x hx j hj).trans ?_⟩
  calc
    _ ≤ 4*1*A*D := by gcongr
    _ = _ := by ring

/-- The fixed score is never differentiated. Three scalar factors
and the shift supply precisely the scales in the transported rank-one
amplitude. -/
theorem signed_incr_rank_amplitude_budget
    (u v w : Pos → ℝ) (Q : Pos → Pos) (V : Pos) (U : Set Pos) (hU : IsOpen U)
    (A B C D : ℝ) (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) (hD : 0≤D)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U)
    (hQ : ContDiffOn ℝ 2 Q U)
    (huJ : ∀ x∈U,∀ j≤(2:ℕ),‖iteratedFDeriv ℝ j u x‖≤A)
    (hvJ : ∀ x∈U,∀ j≤(2:ℕ),‖iteratedFDeriv ℝ j v x‖≤B)
    (hwJ : ∀ x∈U,∀ j≤(2:ℕ),‖iteratedFDeriv ℝ j w x‖≤C)
    (hQJ : ∀ x∈U,∀ j≤(2:ℕ),‖iteratedFDeriv ℝ j Q x‖≤D) :
    let a := fun x => (u x*v x*w x) • ((innerSL ℝ (Q x)).smulRight V)
    ContDiffOn ℝ 2 a U ∧ ∀ x∈U,∀ j≤(2:ℕ),
      ‖iteratedFDeriv ℝ j a x‖≤64*A*B*C*D*‖V‖ := by
  let R : Pos →L[ℝ] Pos →L[ℝ] Pos :=
    (ContinuousLinearMap.apply ℝ (Pos →L[ℝ] Pos) V).comp
      ((StrongDual.smulRightL ℝ Pos Pos).comp (innerSL ℝ))
  have hR (x : Pos) : R x=(innerSL ℝ x).smulRight V := rfl
  have hRn : ‖R‖≤‖V‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg V)
    intro x
    rw [hR,←InnerProductSpace.rankOne_def,InnerProductSpace.norm_rankOne,mul_comm]
  let P := fun x => R (Q x)
  have hP : ContDiffOn ℝ 2 P U := R.contDiff.comp_contDiffOn hQ
  have hp (x : Pos) (hx : x∈U) (j : ℕ) (hj : j≤2) : ‖iteratedFDeriv ℝ j P x‖≤D*‖V‖ := by
    have hx' := hU.mem_nhds hx
    have hj' : (j : ℕ∞ω) ≤ 2 := by exact_mod_cast hj
    have hd : ContDiffAt ℝ j Q x := (hQ.of_le hj').contDiffAt hx'
    exact (R.norm_iteratedFDeriv_comp_left hd (n:=j) le_rfl).trans
      ((mul_le_mul hRn (hQJ x hx j hj) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hLn : ‖L‖≤1 := ContinuousLinearMap.opNorm_lsmul_le
  obtain ⟨hab,habJ⟩ := signed_incr_bilinear_jet_budget L u v U hU A B hA hB hu hv huJ hvJ
  have huv (x : Pos) (hx : x∈U) (j : ℕ) (hj : j≤2) :
      ‖iteratedFDeriv ℝ j (fun y => u y*v y) x‖≤4*A*B :=
    (habJ x hx j hj).trans (by nlinarith [mul_nonneg hA hB,mul_nonneg (sub_nonneg.mpr hLn) (mul_nonneg hA hB)])
  obtain ⟨habc,habcJ⟩ := signed_incr_bilinear_jet_budget L (fun y => u y*v y) w U hU
    (4*A*B) C (by positivity) hC hab hw huv hwJ
  have habc' (x : Pos) (hx : x∈U) (j : ℕ) (hj : j≤2) :
      ‖iteratedFDeriv ℝ j (fun y => u y*v y*w y) x‖≤16*A*B*C := by
    refine (habcJ x hx j hj).trans ?_
    calc
      _ ≤ 4*1*(4*A*B)*C := by gcongr
      _ = _ := by ring
  obtain ⟨ha,haJ⟩ := signed_incr_smul_jet_budget (fun y => u y*v y*w y) P U hU
    (16*A*B*C) (D*‖V‖) (by positivity) (mul_nonneg hD (norm_nonneg V)) habc hP habc' hp
  exact ⟨ha,fun x hx j hj => (haJ x hx j hj).trans_eq (by ring)⟩

end ChaosF.S7
