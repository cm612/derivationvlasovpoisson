module
public import ChaosF.Section5.Proofs.AvgShellFamily

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos

/-- Dyadic decomposition stopping at ρ, with geometric sums of both
effective radii and their reciprocals. In particular the sup cap of
the entire small-distance primitive has no logarithmic loss. -/
theorem canon_small_family (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) :
    ∃ B : ℝ,0<B ∧ ∀ (ρ R : ℝ),0<ρ → ρ≤R → ∀ K : Pos → Pos,ContDiff ℝ (⊤:ℕ∞) K →
      (∃ g : ℝ → ℝ,∀ x,K x=g ‖x‖ • x) →
      (∀ j : ℕ,∀ x,‖iteratedFDeriv ℝ j K x‖≤Bs j*(ρ+‖x‖)^(-(2+(j:ℝ)))) →
      ∃ J : ℕ,∃ (P : ℕ → Pos → Pos) (r : ℕ → ℝ),
        (∀ x,radialForce χ K R x=∑ j ∈ Finset.range (J+1),P j x) ∧
        (∑ j ∈ Finset.range (J+1),(r j)⁻¹)≤3/ρ ∧
        (∑ j ∈ Finset.range (J+1),r j)≤3*R ∧
        ∀ j<J+1,ρ≤r j ∧ r j≤R ∧ Continuous (P j) ∧
          (∀ x,P j (-x)= -P j x) ∧ (∀ x,‖P j x‖≤B/(r j)^2) ∧ (∀ x,8*(r j)<‖x‖ → P j x=0) := by
  obtain ⟨Bs',hBs'⟩ := mid_shell_bounds χ hχ Bs
  let B := max 1 (max (Bs' 0) (Bs 0))
  have hB : 0<B := one_pos.trans_le (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro ρ R hρ hρR K hK hKr hKb
  have hR : 0<R := hρ.trans_le hρR
  obtain ⟨J₀,hJ₀⟩ := pow_unbounded_of_one_lt (R/ρ) (by norm_num : (1:ℝ)<2)
  have hcover : R/(2:ℝ)^J₀<ρ := (div_lt_iff₀ (by positivity)).mpr
    ((div_lt_iff₀ hρ).mp hJ₀ |>.trans_eq (mul_comm _ _))
  obtain ⟨J,hJ,hLast,hPrev⟩ := mid_dyadic_down R ρ hR hρ J₀ hcover
  let Q := fun j x=>(χ (‖x‖/(R/(2:ℝ)^j))-χ (2*‖x‖/(R/(2:ℝ)^j))) • K x
  let P : ℕ → Pos → Pos
    | 0=>radialForce χ K (R/(2:ℝ)^J)
    | j+1=>Q j
  let r : ℕ → ℝ
    | 0=>ρ
    | j+1=>R/(2:ℝ)^j
  have hKodd (x : Pos) : K (-x)= -K x := by
    obtain ⟨g,hg⟩ := hKr
    rw [hg (-x),hg x,norm_neg,smul_neg]
  refine ⟨J,P,r,?_,?_,?_,?_⟩
  · intro x
    rw [Finset.sum_range_succ']
    exact (mid_shell_telescoping χ K R hR J x).symm
  · rw [Finset.sum_range_succ']
    change (∑ j ∈ Finset.range J,(R/(2:ℝ)^j)⁻¹)+ρ⁻¹≤3/ρ
    have hsum : (∑ j ∈ Finset.range J,(R/(2:ℝ)^j)⁻¹) = ((2:ℝ)^J-1)/R := by
      simp_rw [inv_div]
      rw [← Finset.sum_div,geom_sum_eq (by norm_num : (2:ℝ)≠1)]
      norm_num
    rw [hsum]
    have hJp : 0<J := by
      by_contra hh
      have he : J=0 := by omega
      rw [he,pow_zero,div_one] at hLast
      linarith
    have hPrev' := hPrev (J-1) (by omega)
    have hJpow : (2:ℝ)^J≤2*(R/ρ) := by
      have hh : ρ*(2:ℝ)^(J-1)≤R := (le_div_iff₀ (by positivity)).mp hPrev'
      have he : (2:ℝ)^J=2*(2:ℝ)^(J-1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1≤J by omega)]
        rw [pow_succ,mul_comm]
      rw [he,← mul_div_assoc]
      exact (le_div_iff₀ hρ).mpr (by nlinarith)
    have h : ((2:ℝ)^J-1)/R≤2/ρ := (div_le_div_iff₀ hR hρ).mpr (by
      have hh := (le_div_iff₀ hρ).mp (show (2:ℝ)^J≤2*R/ρ by rwa [mul_div_assoc])
      nlinarith)
    linarith [show 3/ρ=2/ρ+ρ⁻¹ by ring]
  · rw [Finset.sum_range_succ']
    change (∑ j ∈ Finset.range J,R/(2:ℝ)^j)+ρ≤3*R
    have hsum : (∑ j ∈ Finset.range J,R/(2:ℝ)^j)≤2*R := by
      have he (n : ℕ) : (∑ j ∈ Finset.range n,R/(2:ℝ)^j)=2*R*(1-(1/2:ℝ)^n) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ,ih,pow_succ]
          rw [show R/(2:ℝ)^n=R*(1/2:ℝ)^n by rw [one_div,inv_pow,div_eq_mul_inv]]
          ring
      rw [he]
      nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤1/2) J,mul_nonneg hR.le (pow_nonneg (by norm_num : (0:ℝ)≤1/2) J)]
    linarith
  intro j hj
  cases j with
  | zero =>
    have hTail : R/(2:ℝ)^J≤ρ := hLast.le
    refine ⟨le_rfl,hρR,mid_radialForce_cont χ hχ K hK.continuous _,mid_radialForce_odd χ K hKodd _,?_,?_⟩
    · intro x
      change ‖radialForce χ K (R/(2:ℝ)^J) x‖≤B/ρ^2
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
      change radialForce χ K (R/(2:ℝ)^J) x=0
      unfold radialForce
      have hh : 2≤‖x‖/(R/(2:ℝ)^J) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      rw [hχ.outer _ hh,zero_smul]
  | succ j =>
    have hj' : j<J := by omega
    let a := R/(2:ℝ)^j
    have ha : 0<a := by positivity
    have hρa := hPrev j hj'
    have haR : a≤R := div_le_self hR.le (one_le_pow₀ (by norm_num))
    obtain ⟨hQc,hQr,hQs,hQb⟩ := hBs' ρ a hρ ha K hK hKr hKb
    refine ⟨hρa,haR,hQc.continuous,?_,?_,?_⟩
    · intro x
      change Q j (-x)= -Q j x
      unfold Q
      rw [norm_neg,hKodd,smul_neg]
    · intro x
      have hb := hQb 0 x
      have hρa' : ρ≤a := hρa
      simp only [norm_iteratedFDeriv_zero,pow_zero,one_mul,max_eq_left hρa'] at hb
      change ‖Q j x‖≤B/a^2
      have hB' : Bs' 0≤B := (le_max_left _ _).trans (le_max_right _ _)
      exact hb.trans ((mul_le_mul_of_nonneg_right hB' (by positivity)).trans_eq (by rw [div_eq_mul_inv]))
    · intro x hx
      change Q j x=0
      exact hQs x (by change 8*a<‖x‖ at hx; linarith)

end ChaosF.Proofs
