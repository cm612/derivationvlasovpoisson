module
public import ChaosF.Section4.Proofs.FrameNearPartition

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped Interval

/-- Deterministic sum of the three work comparisons. The fine term is
grouped by averaging intervals, whereas the middle term telescopes
over the inner partition. -/
theorem frame_near_sum {l te : ℝ} (hl : 0<l) (ht : 0≤te)
    (k g : ℕ) (hmap : ∀ j<nSteps l te,j/k<g)
    (W Mid Fine : ℕ→ℝ) (P : ℝ→ℝ) (Q eo es em ef : ℝ)
    (hO : |Q-∑ j∈Finset.range (nSteps l te), W j|≤eo)
    (hS : ∀ j<nSteps l te,|W j-(Mid j+Fine j)|≤es)
    (hM : ∀ j<nSteps l te,|Mid j-(P (startOf l j)-P (endOf l te j))|≤em)
    (hF : ∀ i,|∑ j∈(Finset.range (nSteps l te)).filter (fun j=>j/k=i),Fine j|≤ef) :
    |Q|≤eo+(nSteps l te:ℝ)*(es+em)+|P 0|+|P te|+(g:ℝ)*ef := by
  let m := nSteps l te
  let J := Finset.range m
  let p := fun j=>P (startOf l j)-P (endOf l te j)
  let E₁ := ∑ j∈J,(W j-(Mid j+Fine j))
  let E₂ := ∑ j∈J,(Mid j-p j)
  have hE₁ : |E₁|≤(m:ℝ)*es := by
    calc
      |E₁|≤∑ j∈J,|W j-(Mid j+Fine j)| := by
        simpa only [E₁,←Real.norm_eq_abs] using norm_sum_le J (fun j=>W j-(Mid j+Fine j))
      _ ≤ ∑ _j∈J,es := Finset.sum_le_sum fun j hj=>hS j (Finset.mem_range.mp hj)
      _ = _ := by simp [J,nsmul_eq_mul]
  have hE₂ : |E₂|≤(m:ℝ)*em := by
    calc
      |E₂|≤∑ j∈J,|Mid j-p j| := by
        simpa only [E₂,←Real.norm_eq_abs] using norm_sum_le J (fun j=>Mid j-p j)
      _ ≤ ∑ _j∈J,em := Finset.sum_le_sum fun j hj=>hM j (Finset.mem_range.mp hj)
      _ = _ := by simp [J,nsmul_eq_mul]
  have htel : ∑ j∈J,p j=P 0-P te := frame_near_telescope hl ht P
  have hf := frame_near_group_sum hmap Fine hF
  have he : Q=(Q-∑ j∈J,W j)+E₁+E₂+P 0-P te+∑ j∈J,Fine j := by
    dsimp only [E₁,E₂]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,htel]
    ring
  calc
    _ = |(Q-∑ j∈J,W j)+E₁+E₂+P 0-P te+∑ j∈J,Fine j| := congrArg abs he
    _ ≤ |Q-∑ j∈J,W j|+|E₁|+|E₂|+|P 0|+|P te|+|∑ j∈J,Fine j| :=
      (abs_add_le _ _).trans (add_le_add
        ((by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le ((Q-∑ j∈J,W j)+E₁+E₂+P 0) (-P te) : |(Q-∑ j∈J,W j)+E₁+E₂+P 0-P te|≤|(Q-∑ j∈J,W j)+E₁+E₂+P 0|+|P te|).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
    _ ≤ _ := by
      change |Q-∑ j∈J,W j|≤eo at hO
      change |∑ j∈J,Fine j|≤(g:ℝ)*ef at hf
      nlinarith only [hO,hE₁,hE₂,hf]

/-- The nominal scales are paid by the partition count; only a fixed
factor in T remains in front of the common small power. -/
theorem frame_near_sum_rates {T m g p δ h τ : ℝ} (hT : 0≤T)
    (hp : 0≤p) (hδ : 0≤δ) (hm : m*h≤2*(T+1)) (hg : g*τ≤2*T+3) :
    δ*p+m*(δ*(p*h)+δ*(p*h))+δ*p+δ*p+g*(δ*(p*τ))≤(6*T+10)*δ*p := by
  nlinarith only [mul_le_mul_of_nonneg_left hm (show 0≤2*δ*p by positivity),
    mul_le_mul_of_nonneg_left hg (show 0≤δ*p by positivity)]

end ChaosF.Proofs
