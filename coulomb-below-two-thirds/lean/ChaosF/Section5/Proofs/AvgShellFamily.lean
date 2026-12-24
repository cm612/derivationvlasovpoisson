module
public import ChaosF.Section5.Proofs.MidPrimitiveSplit

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos

/-- A bounded number of continuous odd kernels whose effective scale is
at least ρ, including the final ball. The effective scale is only used
for moment estimates, never for the piece derivative theorem. -/
theorem avg_shell_family (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) :
    ∃ B : ℝ,0<B ∧ ∀ N : ℕ,2≤N → ∀ K : Pos → Pos,ContDiff ℝ (⊤:ℕ∞) K →
      (∃ g : ℝ → ℝ,∀ x,K x=g ‖x‖ • x) →
      (∀ j : ℕ,∀ x,‖iteratedFDeriv ℝ j K x‖≤Bs j*(scRho N+‖x‖)^(-(2+(j:ℝ)))) →
      ∃ J : ℕ, (J:ℝ)+1≤14*logScale N ∧ ∃ (P : ℕ → Pos → Pos) (R : ℕ → ℝ),
      (∀ x,radialForce χ K (scTau N) x=∑ j ∈ Finset.range (J+1),P j x) ∧
      ∀ j<J+1,scRho N≤R j ∧ R j≤scTau N ∧ Continuous (P j) ∧
        (∀ x,P j (-x)= -P j x) ∧ (∀ x,‖P j x‖≤B/(R j)^2) ∧ (∀ x,8*(R j)<‖x‖ → P j x=0) := by
  obtain ⟨Bs',hBs'⟩ := mid_shell_bounds χ hχ Bs
  let B := max 1 (max (Bs' 0) (Bs 0))
  have hB : 0<B := one_pos.trans_le (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro N h2 K hK hKr hKb
  obtain ⟨J,L,hJ,_,hLast,hPrev,_,_⟩ := mid_dyadic_scales N h2
  have hlog := mid_logScale_one_le N h2
  let τ := scTau N
  let ρ := scRho N
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hτ : 0<τ := Real.rpow_pos_of_pos hn _
  have hρ : 0<ρ := Real.rpow_pos_of_pos hn _
  have hρτ : ρ≤τ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [ρ,τ,scRho,scTau,powScale,eta])
  have hρtiny : (N:ℝ)^(-5:ℝ)≤ρ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [ρ,scRho,powScale,eta])
  let Q := fun j x=>(χ (‖x‖/(τ/(2:ℝ)^j))-χ (2*‖x‖/(τ/(2:ℝ)^j))) • K x
  let P : ℕ → Pos → Pos
    | 0=>radialForce χ K (τ/(2:ℝ)^J)
    | j+1=>Q j
  let R : ℕ → ℝ
    | 0=>ρ
    | j+1=>max (τ/(2:ℝ)^j) ρ
  have hKodd (x : Pos) : K (-x)= -K x := by
    obtain ⟨g,hg⟩ := hKr
    rw [hg (-x),hg x,norm_neg,smul_neg]
  refine ⟨J,by linarith,P,R,?_,?_⟩
  · intro x
    rw [Finset.sum_range_succ']
    exact (mid_shell_telescoping χ K τ hτ J x).symm
  intro j hj
  cases j with
  | zero =>
    have hTail : τ/(2:ℝ)^J≤ρ := hLast.le.trans hρtiny
    refine ⟨le_rfl,hρτ,mid_radialForce_cont χ hχ K hK.continuous _,mid_radialForce_odd χ K hKodd _,?_,?_⟩
    · intro x
      change ‖radialForce χ K (τ/(2:ℝ)^J) x‖≤B/ρ^2
      unfold radialForce
      rw [norm_smul,Real.norm_of_nonneg (hχ.range _).1]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hχ.range _).2).trans
      have hb := hKb 0 x
      simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero] at hb
      have hp : 0<ρ+‖x‖ := by positivity
      rw [Real.rpow_neg hp.le,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hb
      exact hb.trans ((mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
        (inv_anti₀ (pow_pos hρ 2) (pow_le_pow_left₀ hρ.le (by linarith [norm_nonneg x]) 2))
        (by positivity) hB.le).trans_eq (by rw [div_eq_mul_inv]))
    · intro x hx
      change radialForce χ K (τ/(2:ℝ)^J) x=0
      unfold radialForce
      have hh : 2≤‖x‖/(τ/(2:ℝ)^J) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      rw [hχ.outer _ hh,zero_smul]
  | succ j =>
    have hj' : j<J := by omega
    let r := τ/(2:ℝ)^j
    have hr : 0<r := by positivity
    have hrτ := (hPrev j hj').2
    obtain ⟨hQc,hQr,hQs,hQb⟩ := hBs' ρ r hρ hr K hK hKr hKb
    refine ⟨le_max_right _ _,max_le hrτ hρτ,hQc.continuous,?_,?_,?_⟩
    · intro x
      change Q j (-x)= -Q j x
      unfold Q
      rw [norm_neg,hKodd,smul_neg]
    · intro x
      have hb := hQb 0 x
      simp only [norm_iteratedFDeriv_zero,pow_zero,one_mul] at hb
      exact hb.trans ((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)).trans_eq (by rw [div_eq_mul_inv]))
    · intro x hx
      change Q j x=0
      exact hQs x (by linarith [le_max_left r ρ])

end ChaosF.Proofs
