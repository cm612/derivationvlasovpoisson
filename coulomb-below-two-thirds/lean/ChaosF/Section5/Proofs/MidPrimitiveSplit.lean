module
public import ChaosF.Section5.Proofs.MidTinyTail
public import RepulsiveChaos.Likelihood.ProductTestProof
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelPiece

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos

/-- Exact primitive decomposition into dyadic shells and the final ball. -/
theorem mid_primitive_kernel_split {E : Env} {pad C c t τ : ℝ}
    (hE : E.Good pad C c) (ht : t∈paddedWindow E.T pad)
    (hτ : 0<τ) (hwin : Icc t (t+τ) ⊆ paddedWindow E.T pad)
    (χ : ℝ → ℝ) (K : Pos → Pos) (J N : ℕ) (z z' : Phase)
    (hKc : Continuous K) (hKodd : ∀ x,K (-x)= -K x)
    (hχ : RadialCutoff χ)
    (hB : ∃ B : ℝ, ∀ x,‖K x‖≤B) :
    let Q := fun j x=>(χ (‖x‖/(τ/(2:ℝ)^j))-χ (2*‖x‖/(τ/(2:ℝ)^j))) • K x
    primitivePS E.s E.f E.φ (radialForce χ K τ) N τ t z z' =
      (∑ j ∈ Finset.range J,primitivePS E.s E.f E.φ (Q j) N τ t z z') +
        primitivePS E.s E.f E.φ (radialForce χ K (τ/(2:ℝ)^J)) N τ t z z' := by
  let Q := fun j x=>(χ (‖x‖/(τ/(2:ℝ)^j))-χ (2*‖x‖/(τ/(2:ℝ)^j))) • K x
  let P : ℕ → Pos → Pos
    | 0=>radialForce χ K (τ/(2:ℝ)^J)
    | j+1=>Q j
  have hsum (x : Pos) : radialForce χ K τ x = ∑ j ∈ Finset.range (J+1),P j x := by
    rw [Finset.sum_range_succ']
    exact (mid_shell_telescoping χ K τ hτ J x).symm
  have hPc (j : ℕ) (_ : j∈Finset.range (J+1)) : Continuous (P j) := by
    cases j with
    | zero => exact mid_radialForce_cont χ hχ K hKc _
    | succ j =>
      change Continuous (Q j)
      unfold Q
      exact ((hχ.smooth.continuous.comp (continuous_norm.div_const _)).sub
        (hχ.smooth.continuous.comp ((continuous_const.mul continuous_norm).div_const _))).smul hKc
  have hPo (j : ℕ) (_ : j∈Finset.range (J+1)) (x : Pos) : P j (-x)= -P j x := by
    cases j with
    | zero => exact mid_radialForce_odd χ K hKodd _ x
    | succ j => change Q j (-x)= -Q j x; unfold Q; rw [norm_neg,hKodd,smul_neg]
  obtain ⟨B,hB⟩ := hB
  have hB0 : 0≤B := (norm_nonneg _).trans (hB 0)
  have hPb (j : ℕ) (_ : j∈Finset.range (J+1)) : ∃ M : ℝ,∀ x,‖P j x‖≤M := by
    refine ⟨2*B,fun x=>?_⟩
    cases j with
    | zero =>
      change ‖radialForce χ K (τ/(2:ℝ)^J) x‖≤_
      unfold radialForce
      rw [norm_smul,Real.norm_of_nonneg (hχ.range _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.range _).2).trans ((hB x).trans (by linarith))
    | succ j =>
      change ‖Q j x‖≤_
      unfold Q
      rw [norm_smul]
      have h1 : ‖χ (‖x‖/(τ/(2:ℝ)^j))-χ (2*‖x‖/(τ/(2:ℝ)^j))‖≤2 := by
        rw [Real.norm_eq_abs,abs_le]
        constructor <;> linarith [(hχ.range (‖x‖/(τ/(2:ℝ)^j))).1,(hχ.range (‖x‖/(τ/(2:ℝ)^j))).2,
          (hχ.range (2*‖x‖/(τ/(2:ℝ)^j))).1,(hχ.range (2*‖x‖/(τ/(2:ℝ)^j))).2]
      exact mul_le_mul h1 (hB x) (norm_nonneg _) (by norm_num)
  have he := gen_pc_time_integral_sum hE.data.toDensData hE.vel hE.flow ht hwin hsum hPc hPo hPb
      (w:=fun u=>1-u/τ) (by fun_prop) z z'
  unfold primitivePS
  rw [he,Finset.sum_range_succ',mul_add,Finset.mul_sum]

/-- The primitive over a single shell is exactly a sum over the dyadic
lag intervals, including the distinct initial interval [0,h]. -/
theorem mid_primitive_lag_split {E : Env} {pad C c t τ h : ℝ}
    (hE : E.Good pad C c) (ht : t∈paddedWindow E.T pad) (hh : 0<h) (hhτ : h≤τ)
    (hwin : ∀ u∈Icc 0 τ,t+u∈paddedWindow E.T pad)
    (K : Pos → Pos) (hKc : Continuous K) (hKodd : ∀ x,K (-x)= -K x)
    (M : ℝ) (hM : 0≤M) (hKb : ∀ x,‖K x‖≤M)
    (K₀ N : ℕ) (hend : τ≤h*(2:ℝ)^K₀) (z z' : Phase) :
    primitivePS E.s E.f E.φ K N τ t z z' =
      ∑ i ∈ Finset.range (K₀+1),charge N*∫ u in midLagEnd h τ i..midLagEnd h τ (i+1),
        (1-u/τ)*centredS E.s E.f K (t+u) (E.φ (t+u) t z) (E.φ (t+u) t z') := by
  have hτ : 0<τ := hh.trans_le hhτ
  let F := fun u=> (1-u/τ)*centredS E.s E.f K (t+u) (E.φ (t+u) t z) (E.φ (t+u) t z')
  have hFc : ContinuousOn F (Icc 0 τ) := by
    have hc := piece_lag_integrand_cont hE.data.toDensData hE.vel hE.flow hτ.le ht hwin K hKc hKodd M hM hKb
        (fun u=>1-u/τ) (by fun_prop)
    have hpair : Continuous (fun u : ℝ=>((z,z'),u)) := continuous_const.prodMk continuous_id
    refine (hc.comp hpair).continuousOn.congr ?_
    intro u hu
    simp [F,tpClamp_of_mem hu]
  have h := midLag_integral_sum h τ hh hhτ K₀ hend F hFc
  unfold primitivePS
  rw [← Finset.mul_sum]
  congr 1
  rw [h,intervalIntegral.integral_of_le hτ.le,← integral_Icc_eq_integral_Ioc]

end ChaosF.Proofs
