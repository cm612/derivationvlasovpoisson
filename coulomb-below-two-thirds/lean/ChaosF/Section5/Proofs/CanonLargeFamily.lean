module
public import ChaosF.Section5.Proofs.AvgShellFamily
public import ChaosF.Section5.Proofs.CanonRowScales

@[expose] public section
namespace ChaosF.Proofs
open Set CoulombCutoff RepulsiveChaos

/-- The inner split is exactly the cutoff at R when the transition is
contained in the inner plateau of the top cutoff. -/
lemma canon_nested_radial (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (K : Pos → Pos)
    (R τ : ℝ) (hR : 0<R) (hτ : 0<τ) (hRτ : 2*R≤τ) :
    radialForce χ (radialForce χ K τ) R=radialForce χ K R := by
  funext x
  unfold radialForce
  by_cases hx : ‖x‖≤2*R
  · have h : ‖x‖/τ≤1 := (div_le_one hτ).mpr (hx.trans hRτ)
    rw [hχ.inner _ h,one_smul]
  · have h : 2≤‖x‖/R := (le_div_iff₀ hR).mpr (by linarith [lt_of_not_ge hx])
    rw [hχ.outer _ h,zero_smul,zero_smul]

/-- Multiplication by the complementary inner cutoff preserves the
moment-friendly shell bounds with effective radius max(r,R/8). Shells
entirely in |x|≤R vanish identically; no small-scale cap is paid. -/
theorem canon_large_family (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) :
    ∃ B : ℝ,0<B ∧ ∀ N : ℕ,2≤N → ∀ K : Pos → Pos,ContDiff ℝ (⊤:ℕ∞) K →
      (∃ g : ℝ → ℝ,∀ x,K x=g ‖x‖ • x) →
      (∀ j : ℕ,∀ x,‖iteratedFDeriv ℝ j K x‖≤Bs j*(scRho N+‖x‖)^(-(2+(j:ℝ)))) →
      ∀ R : ℝ,0<R → R≤scTau N →
      ∃ J : ℕ, (J:ℝ)+1≤14*logScale N ∧ ∃ (P : ℕ → Pos → Pos) (r : ℕ → ℝ),
      (∀ x,radialForce χ K (scTau N) x-radialForce χ (radialForce χ K (scTau N)) R x=
        ∑ j ∈ Finset.range (J+1),P j x) ∧
      ∀ j<J+1,scRho N≤r j ∧ R/8≤r j ∧ r j≤scTau N ∧ Continuous (P j) ∧
        (∀ x,P j (-x)= -P j x) ∧ (∀ x,‖P j x‖≤B/(r j)^2) ∧ (∀ x,8*(r j)<‖x‖ → P j x=0) := by
  obtain ⟨B,hB,hfam⟩ := avg_shell_family χ hχ Bs
  refine ⟨B,hB,?_⟩
  intro N h2 K hK hKr hKb R hR hRτ
  obtain ⟨J,hJ,P,r,hEq,hProps⟩ := hfam N h2 K hK hKr hKb
  let W := fun (x : Pos)=>1-χ (‖x‖/R)
  let Q := fun j x=>W x • P j x
  let a := fun j=>max (r j) (R/8)
  have hW (x : Pos) : 0≤W x ∧ W x≤1 := ⟨sub_nonneg.mpr (hχ.range _).2,by unfold W; linarith [(hχ.range (‖x‖/R)).1]⟩
  have hWc : Continuous W := continuous_const.sub (hχ.smooth.continuous.comp (continuous_norm.div_const R))
  refine ⟨J,hJ,Q,a,?_,?_⟩
  · intro x
    change _ = ∑ j ∈ Finset.range (J+1),W x • P j x
    rw [← Finset.smul_sum,← hEq]
    unfold radialForce W
    rw [sub_smul,one_smul]
  intro j hj
  obtain ⟨hρr,hrτ,hPc,hPo,hPb,hPs⟩ := hProps j hj
  refine ⟨hρr.trans (le_max_left _ _),le_max_right _ _,max_le hrτ (by linarith),hWc.smul hPc,?_,?_,?_⟩
  · intro x
    unfold Q W
    rw [norm_neg,hPo,smul_neg]
  · intro x
    by_cases hr : r j≤R/8
    · have hzero : Q j x=0 := by
        by_cases hx : 8*r j<‖x‖
        · unfold Q; rw [hPs x hx,smul_zero]
        · have h : ‖x‖/R≤1 := (div_le_one hR).mpr (by linarith [le_of_not_gt hx])
          unfold Q W
          rw [hχ.inner _ h,sub_self,zero_smul]
      rw [hzero,norm_zero]
      positivity
    · have ha : a j=r j := max_eq_left (lt_of_not_ge hr).le
      rw [ha]
      unfold Q
      rw [norm_smul,Real.norm_of_nonneg (hW x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hW x).2).trans (hPb x)
  · intro x hx
    unfold Q
    rw [hPs x (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left (r j) (R/8)) (by norm_num)) hx),smul_zero]

end ChaosF.Proofs
