module
public import ChaosF.Section5.Proofs.MidPrimitiveSplit
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelPiece

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos

/-- Complete frozen-scale decomposition, in the shell/lag variables.
The last step into the Piece record is only a finite reindexing. -/
theorem mid_split_parameters (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad C c : ℝ) :
    ∃ (Bs' : ℕ → ℝ) (N₀ : ℕ), ∀ E : Env,E.Good pad C c → E.T=T →
      ∀ N : ℕ,N₀≤N → 2≤N → ∀ K : Pos → Pos,ContDiff ℝ (⊤:ℕ∞) K →
      (∃ g : ℝ → ℝ,∀ x,K x=g ‖x‖ • x) →
      (∀ j : ℕ,∀ x,‖iteratedFDeriv ℝ j K x‖≤Bs j*(scRho N+‖x‖)^(-(2+(j:ℝ)))) →
      ∃ J L : ℕ, (J:ℝ)*(L+1)≤78*logScale N^2 ∧
        (∀ j<J,
          let r := scTau N/(2:ℝ)^j
          let Q := fun x=>(χ (‖x‖/r)-χ (2*‖x‖/r)) • K x
          (N:ℝ)^(-5:ℝ)≤r ∧ r≤2*scTau N ∧
          ContDiff ℝ (⊤:ℕ∞) Q ∧ (∃ g : ℝ → ℝ,∀ x,Q x=g ‖x‖ • x) ∧
          (∀ x,2*r<‖x‖ → Q x=0) ∧
          (∀ k : ℕ,∀ x,‖iteratedFDeriv ℝ k Q x‖≤Bs' k*(r^k*max r (scRho N)^2)⁻¹)) ∧
        (∀ i<L+1,
          let a := midLagEnd (scH N) (scTau N) i
          let b := midLagEnd (scH N) (scTau N) (i+1)
          (a=0 ∧ b=scH N) ∨ (scH N≤a ∧ a<b ∧ b≤2*a ∧ b≤scTau N)) ∧
        ∀ t∈Icc 0 T,∀ z z' : Phase,
        let Q := fun j x=>(χ (‖x‖/(scTau N/(2:ℝ)^j))-χ (2*‖x‖/(scTau N/(2:ℝ)^j))) • K x
        |primitivePS E.s E.f E.φ (radialForce χ K (scTau N)) N (scTau N) t z z' -
          ∑ j ∈ Finset.range J,∑ i ∈ Finset.range (L+1),charge N*
            ∫ u in midLagEnd (scH N) (scTau N) i..midLagEnd (scH N) (scTau N) (i+1),
              (1-u/scTau N)*centredS E.s E.f (Q j) (t+u) (E.φ (t+u) t z) (E.φ (t+u) t z')|≤(N:ℝ)^(-3:ℝ) := by
  obtain ⟨Bs',hBs'⟩ := mid_shell_bounds χ hχ Bs
  obtain ⟨N₁,htail⟩ := mid_tiny_primitive χ hχ (Bs 1) T pad C c
  by_cases hp : 0<pad
  · obtain ⟨N₂,hN₂⟩ := visit_tau_small (pad/2) (by positivity)
    refine ⟨Bs',max N₁ N₂,?_⟩
    intro E hE hT N hN h2 K hK hKr hKb
    let τ := scTau N
    let h := scH N
    let ρ := scRho N
    have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hτ : 0<τ := Real.rpow_pos_of_pos hn _
    have hρ : 0<ρ := Real.rpow_pos_of_pos hn _
    have hh : 0<h := Real.rpow_pos_of_pos hn _
    have hhτ : h≤τ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [h,τ,scH,scTau,powScale,eta])
    have hτpad : τ≤pad/2 := hN₂ N (by omega)
    obtain ⟨J,L,hJ,hL,hLast,hPrev,hEnd,hBefore⟩ := mid_dyadic_scales N h2
    have hlog := mid_logScale_one_le N h2
    have hcount : (J:ℝ)*(L+1)≤78*logScale N^2 := by
      have h := mul_le_mul hJ (show (L:ℝ)+1≤6*logScale N by linarith) (by positivity) (by positivity)
      nlinarith
    let Q := fun (j : ℕ) x=>(χ (‖x‖/(τ/(2:ℝ)^j))-χ (2*‖x‖/(τ/(2:ℝ)^j))) • K x
    have hQ (j : ℕ) := hBs' ρ (τ/(2:ℝ)^j) hρ (by positivity) K hK hKr hKb
    refine ⟨J,L,hcount,?_,?_,?_⟩
    · intro j hj
      obtain ⟨ha,hb⟩ := hPrev j hj
      refine ⟨ha,hb.trans (by linarith),hQ j⟩
    · intro i hi
      exact midLagEnd_admissible h τ hh hhτ L hBefore i hi
    intro t ht z z'
    have htW : t∈paddedWindow E.T pad := by rw [hT]; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hwin (u : ℝ) (hu : u∈Icc 0 τ) : t+u∈paddedWindow E.T pad := by
      rw [hT]
      exact ⟨by linarith [ht.1,hu.1],by linarith [ht.2,hu.2]⟩
    have hcov : Icc t (t+τ) ⊆ paddedWindow E.T pad := by
      intro u hu
      have h := hwin (u-t) ⟨by linarith [hu.1],by linarith [hu.2]⟩
      convert h using 1 <;> ring
    have hKodd (x : Pos) : K (-x)= -K x := by
      obtain ⟨g,hg⟩ := hKr
      rw [hg (-x),hg x,norm_neg,smul_neg]
    have hB : ∃ B : ℝ,∀ x,‖K x‖≤B := by
      refine ⟨max 0 (Bs 0)*(ρ^2)⁻¹,fun x=>?_⟩
      have hx : 0<ρ+‖x‖ := by positivity
      have h' := hKb 0 x
      simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero] at h'
      rw [Real.rpow_neg hx.le,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h'
      exact h'.trans (mul_le_mul (le_max_right _ _)
        (inv_anti₀ (pow_pos hρ 2) (pow_le_pow_left₀ hρ.le (by linarith [norm_nonneg x]) 2)) (by positivity) (le_max_left _ _))
    have hS := mid_primitive_kernel_split hE htW hτ hcov χ K J N z z' hK.continuous hKodd hχ hB
    have htail' := htail E hE hT N (by omega) h2 K (hK.of_le (by simp)) hKodd
      (fun x=>by simpa only [norm_iteratedFDeriv_one,Nat.cast_one,show (2:ℝ)+1=3 by norm_num] using hKb 1 x)
      (τ/(2:ℝ)^J) (by positivity) hLast.le t ht z z'
    have hLag (j : ℕ) :
        primitivePS E.s E.f E.φ (Q j) N τ t z z' =
          ∑ i ∈ Finset.range (L+1),charge N*∫ u in midLagEnd h τ i..midLagEnd h τ (i+1),
            (1-u/τ)*centredS E.s E.f (Q j) (t+u) (E.φ (t+u) t z) (E.φ (t+u) t z') := by
      obtain ⟨hc,hrad,hsupp,hb⟩ := hQ j
      have hodd (x : Pos) : Q j (-x)= -Q j x := by
        unfold Q
        rw [norm_neg,hKodd,smul_neg]
      let M := max 0 (Bs' 0)*(max (τ/(2:ℝ)^j) ρ^2)⁻¹
      have hMb (x : Pos) : ‖Q j x‖≤M := by
        have hh := hb 0 x
        simp only [norm_iteratedFDeriv_zero,pow_zero,one_mul] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      exact mid_primitive_lag_split hE htW hh hhτ hwin (Q j) hc.continuous hodd M (by positivity) hMb L N hEnd z z'
    change |primitivePS E.s E.f E.φ (radialForce χ K τ) N τ t z z' -
      ∑ j ∈ Finset.range J,∑ i ∈ Finset.range (L+1),charge N*∫ u in midLagEnd h τ i..midLagEnd h τ (i+1),
        (1-u/τ)*centredS E.s E.f (Q j) (t+u) (E.φ (t+u) t z) (E.φ (t+u) t z')|≤_
    simp_rw [← hLag]
    rw [hS,add_sub_cancel_left]
    exact htail'
  · exact ⟨Bs',0,fun E hE=>False.elim (hp hE.data.pad_pos)⟩

end ChaosF.Proofs
