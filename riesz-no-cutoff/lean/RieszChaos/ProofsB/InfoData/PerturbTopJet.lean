module
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset
open scoped ContDiff

/-- No block of a partition with at least two nonempty blocks can
have the full size. -/
theorem w1_partition_partSize_lt {n : ℕ} (p : OrderedFinpartition n)
    (h : 2≤p.length) (i : Fin p.length) : p.partSize i<n := by
  classical
  have hsum : ∑ a : Fin p.length,p.partSize a=n := by
    simpa using p.sum_sigma_eq_sum (fun _ : Fin n=>(1:ℕ))
  have hex : ∃ j : Fin p.length,j≠i := by
    let a : Fin p.length := ⟨0,by omega⟩
    let b : Fin p.length := ⟨1,by omega⟩
    by_cases ha : a=i
    · exact ⟨b,fun hb=>by have hg := congrArg Fin.val (ha.trans hb.symm); simp [a,b] at hg⟩
    · exact ⟨a,ha⟩
  obtain ⟨j,hj⟩ := hex
  have hle : p.partSize j≤∑ k ∈ (Finset.univ.erase i),p.partSize k :=
    single_le_sum (fun k _=>Nat.zero_le _) (mem_erase.mpr ⟨hj,mem_univ _⟩)
  have he := sum_erase_add (s:=Finset.univ) (f:=p.partSize) (mem_univ i)
  rw [hsum] at he
  have hp := p.partSize_pos j
  omega

/-- Faà di Bruno is linear in the highest-order derivatives. This is
the exact derivative-estimate ingredient required in the manuscript's
uniform Picard iteration, rather than a bound polynomial in the top
derivative of the previous iterate. -/
theorem w1_comp_linear_top {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} (hn : 2≤n) {f : E→F} {g : F→G} (x : E)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x)) {D : ℝ} (hD : 1≤D)
    (hfb : ∀ j : ℕ,1≤j→j<n→‖iteratedFDeriv ℝ j f x‖≤D)
    (hgb : ∀ j : ℕ,1≤j→j<n→‖iteratedFDeriv ℝ j g (f x)‖≤D) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖≤
      (Fintype.card (OrderedFinpartition n):ℝ)*D^(n+1)*
        (1+‖iteratedFDeriv ℝ n f x‖+‖iteratedFDeriv ℝ n g (f x)‖) := by
  classical
  let X := ‖iteratedFDeriv ℝ n f x‖
  let Y := ‖iteratedFDeriv ℝ n g (f x)‖
  have hX : 0≤X := norm_nonneg _
  have hY : 0≤Y := norm_nonneg _
  rw [iteratedFDeriv_comp hg hf le_rfl]
  unfold FormalMultilinearSeries.taylorComp
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p : OrderedFinpartition n,D^(n+1)*(1+X+Y) := by
      apply sum_le_sum
      intro p _
      have hp1 := p.length_pos (by omega : 0<n)
      have hp2 := p.length_le
      have hnorm := p.norm_compAlongOrderedFinpartition_le ((ftaylorSeries ℝ g (f x)) p.length)
        (fun i=>(ftaylorSeries ℝ f x) (p.partSize i))
      refine hnorm.trans ?_
      simp only [ftaylorSeries]
      by_cases h : p.length=1
      · have hprod : (∏ i : Fin p.length,‖iteratedFDeriv ℝ (p.partSize i) f x‖)≤D+X := by
          calc
            _ ≤ ∏ _i : Fin p.length,(D+X) := prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>by
              rcases lt_or_eq_of_le (p.partSize_le i) with hlt|he
              · exact (hfb _ (p.partSize_pos i) hlt).trans (le_add_of_nonneg_right hX)
              · rw [he]; exact le_add_of_nonneg_left (by linarith))
            _ = _ := by simp [h]
        have ho := hgb p.length (by omega) (by omega)
        calc
          _ ≤ D*(D+X) := mul_le_mul ho hprod (prod_nonneg fun _ _=>norm_nonneg _) (by linarith)
          _ ≤ D^(n+1)*(1+X+Y) := by
            have hd2 : D^2≤D^(n+1) := pow_le_pow_right₀ hD (by omega)
            have hd1 : D≤D^(n+1) := by simpa using pow_le_pow_right₀ hD (show 1≤n+1 by omega)
            nlinarith [mul_le_mul_of_nonneg_right hd1 hX,mul_nonneg (pow_nonneg (by linarith : 0≤D) (n+1)) hY]
      · have hp : 2≤p.length := by omega
        have hprod : (∏ i : Fin p.length,‖iteratedFDeriv ℝ (p.partSize i) f x‖)≤D^n := by
          calc
            _ ≤ ∏ _i : Fin p.length,D := prod_le_prod₀ (fun _ _=>norm_nonneg _)
              (fun i _=>hfb _ (p.partSize_pos i) (w1_partition_partSize_lt p hp i))
            _ = D^p.length := by simp
            _ ≤ _ := pow_le_pow_right₀ hD hp2
        have ho : ‖iteratedFDeriv ℝ p.length g (f x)‖≤D+Y := by
          rcases lt_or_eq_of_le hp2 with hlt|he
          · exact (hgb _ hp1 hlt).trans (le_add_of_nonneg_right hY)
          · rw [he]; exact le_add_of_nonneg_left (by linarith)
        calc
          _ ≤ (D+Y)*D^n := mul_le_mul ho hprod (prod_nonneg fun _ _=>norm_nonneg _) (by linarith)
          _ ≤ D^(n+1)*(1+X+Y) := by
            rw [pow_succ D n]
            have hd := mul_le_mul_of_nonneg_left hD (pow_nonneg (by linarith : 0≤D) n)
            nlinarith [mul_le_mul_of_nonneg_right hd hY,mul_nonneg (mul_nonneg (pow_nonneg (by linarith : 0≤D) n) (by linarith : 0≤D)) hX]
    _ = _ := by simp [X,Y]; ring

end RieszChaos.ProofsB
