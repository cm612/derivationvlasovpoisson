module

public import ChaosF.Section6.Proofs.RestoreLrow

@[expose] public section
namespace ChaosF.S6

open Set MeasureTheory ChaosF.Proofs
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

private theorem restore_Lrow_eq {F : Pred} {N : ℕ} (s : ℝ) (Z Z' : Config N) (i k : Fin N)
    (hi : Z i = Z' i) (hk : Z k = Z' k) : F.Lrow s Z i k = F.Lrow s Z' i k := by
  simp only [Pred.Lrow,Pred.rel,Pred.path,hi,hk]

theorem restore_mult_price {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ ξ' : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) {Lφ Lχ : ℝ≥0} (hφ : LipschitzWith Lφ F.P.φ) (hχ : LipschitzWith Lχ F.P.χ)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hξ : ∀ l, ‖ξ l‖ ≤ 1) (hξ' : ∀ l, ‖ξ' l‖ ≤ 1) (i j : Fin N)
    (U : Finset (Fin N)) (hi : ξ i = ξ' i) (hj : ξ j = ξ' j)
    (hU : ∀ k ∉ U, ξ k = ξ' k)
    (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (hRf : scRf N ≤ scYf N) (hRv : scRf N ≤ scYv N) (hVU : scYv N ≤ scUv N) :
    |F.mult s (shift Zh ξ) i j-F.mult s (shift Zh ξ') i j| ≤
      ((Lχ:ℝ)*(162000+8400*(Lφ:ℝ))*gz 2 N) *
        ∑ k ∈ U, (F.Bw s Zh (Icc F.α F.θ) i k + F.Bw s Zh (Icc F.α F.θ) j k) := by
  classical
  let Z := shift Zh ξ
  let Z' := shift Zh ξ'
  let C := 162000+8400*(Lφ:ℝ)
  let K := (Lχ:ℝ)*C*gz 2 N
  let I := (Finset.univ.erase i).erase j
  let f (Z₀ : Config N) (l k : Fin N) := F.P.χ (gz 2 N * F.Lrow s Z₀ l k)
  let w (l k : Fin N) := F.Bw s Zh (Icc F.α F.θ) l k
  have hgz : 0 ≤ gz 2 N := by unfold gz; positivity
  have hK : 0 ≤ K := by unfold K C; positivity
  have hw (l k : Fin N) : 0 ≤ w l k := by unfold w Pred.Bw charge; positivity
  have hunit (Z₀ : Config N) (l k : Fin N) : f Z₀ l k ∈ Icc (0:ℝ) 1 := hP.χ.range _
  have hdiff (l k : Fin N) : |f Z l k-f Z' l k| ≤ K*w l k := by
    have hh := hχ.dist_le_mul (gz 2 N * F.Lrow s Z l k) (gz 2 N * F.Lrow s Z' l k)
    rw [Real.dist_eq,Real.dist_eq,←mul_sub,abs_mul,abs_of_nonneg hgz] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (restore_Lrow_price s Zh ξ ξ' P Bs T pad Cf cf h hP hφ hexp hξ hξ' l k hR hτ hRf hRv hVU)
      hgz) (NNReal.coe_nonneg _)).trans_eq (by unfold K C w; ring))
  let a (k : Fin N) := f Z i k*f Z j k
  let b (k : Fin N) := f Z' i k*f Z' j k
  have ha (k : Fin N) : a k ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hunit Z i k).1 (hunit Z j k).1,
      (mul_le_of_le_one_right (hunit Z i k).1 (hunit Z j k).2).trans (hunit Z i k).2⟩
  have hb (k : Fin N) : b k ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hunit Z' i k).1 (hunit Z' j k).1,
      (mul_le_of_le_one_right (hunit Z' i k).1 (hunit Z' j k).2).trans (hunit Z' i k).2⟩
  have he (k : Fin N) (hk : k ∉ U) : a k = b k := by
    have hi' : Z i = Z' i := by simp [Z,Z',shift,hi]
    have hj' : Z j = Z' j := by simp [Z,Z',shift,hj]
    have hk' : Z k = Z' k := by simp [Z,Z',shift,hU k hk]
    simp only [a,b,f,restore_Lrow_eq s Z Z' i k hi' hk',restore_Lrow_eq s Z Z' j k hj' hk']
  have hp (k : Fin N) : |a k-b k| ≤ K*(w i k+w j k) := by
    change |f Z i k*f Z j k-f Z' i k*f Z' j k| ≤ _
    rw [show f Z i k*f Z j k-f Z' i k*f Z' j k =
      (f Z i k-f Z' i k)*f Z j k + f Z' i k*(f Z j k-f Z' j k) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (hunit Z j k).1,abs_of_nonneg (hunit Z' i k).1]
    calc
      _ ≤ (K*w i k)+(K*w j k) := add_le_add
        ((mul_le_of_le_one_right (abs_nonneg _) (hunit Z j k).2).trans (hdiff i k))
        ((mul_le_of_le_one_left (abs_nonneg _) (hunit Z' i k).2).trans (hdiff j k))
      _ = _ := by ring
  change |(∏ k ∈ I,a k)-(∏ k ∈ I,b k)| ≤ K*∑ k ∈ U,(w i k+w j k)
  refine (restore_prod_diff I a b (fun k _ => ha k) (fun k _ => hb k)).trans ?_
  have hs : ∑ k ∈ I, |a k-b k| = ∑ k ∈ I.filter (· ∈ U), |a k-b k| := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k ∈ U
    · simp [hk]
    · simp [hk,he k hk]
  rw [hs,Finset.mul_sum]
  exact (Finset.sum_le_sum (fun k _ => hp k)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (Finset.mem_filter.mp hk).2)
      (fun k _ _ => mul_nonneg hK (add_nonneg (hw i k) (hw j k))))

end ChaosF.S6
