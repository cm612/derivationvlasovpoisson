module
public import ChaosF.Section5.Proofs.MidColourVector

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

noncomputable def midColourSum {N : ℕ} (A : Fin N→Fin N→Phase×ℝ) (c : Fin N→Bool) (i : Fin N) :=
  ∑ k,if c k then A i k else 0

theorem mid_colour_row_identity {N : ℕ} (A : Fin N→Fin N→Phase×ℝ) (c : Fin N→Bool) (i : Fin N) :
    midColourSum A c i+midColourSum A c i=(∑ k,A i k)+(∑ k,if c k then A i k else -A i k) := by
  unfold midColourSum
  rw [←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl fun k _=>by by_cases hk : c k <;> simp [hk]

theorem mid_colour_partial_norm {N : ℕ} (A : Fin N→Fin N→Phase×ℝ) (c : Fin N→Bool) (i : Fin N) (σ L : ℝ)
    (h : ‖∑ k,if c k then A i k else -A i k‖≤2*L*σ) :
    ‖midColourSum A c i‖≤‖∑ k,A i k‖/2+L*σ := by
  have ht := norm_add_le (∑ k,A i k) (∑ k,if c k then A i k else -A i k)
  rw [←mid_colour_row_identity] at ht
  have he : ‖midColourSum A c i+midColourSum A c i‖=2*‖midColourSum A c i‖ := by
    rw [←two_smul ℝ,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
  rw [he] at ht
  linarith only [ht,h]

/-- For a fixed realised coefficient array, remove a small fraction
of colours rather than a different list of receiving labels for every
partial-row test. This leaves one common receiver list for the
colour average. -/
theorem mid_colour_good {N : ℕ} (A : Fin N→Fin N→Phase×ℝ) (S : Finset (Fin N))
    (σ : Fin N→ℝ) (L : ℝ) (hL : 0≤L) (hσ : ∀ i∈S,0≤σ i)
    (hs : ∀ i∈S,∑ k,‖A i k‖^2≤(σ i)^2) :
    ∃ B : Finset (Fin N→Bool),
      (B.card:ℝ)≤7*(S.card:ℝ)*((2:ℝ)^N*(2*Real.exp (2-L))) ∧
      ∀ c∉B,∀ i∈S,‖midColourSum A c i‖≤‖∑ k,A i k‖/2+L*σ i := by
  let bad := fun i : Fin N=>univ.filter (fun c : Fin N→Bool=>2*L*σ i<‖∑ k,if c k then A i k else -A i k‖)
  let B := S.biUnion bad
  have hbad (i : Fin N) (hi : i∈S) : ((bad i).card:ℝ)≤7*((2:ℝ)^N*(2*Real.exp (2-L))) := by
    by_cases hpos : 0<σ i
    · exact mid_colour_vector_tail (A i) (σ i) L hpos hL (hs i hi)
    have hzero : σ i=0 := le_antisymm (le_of_not_gt hpos) (hσ i hi)
    have hAZ (k : Fin N) : A i k=0 := by
      have h := (single_le_sum (f:=fun j=>‖A i j‖^2) (fun j _=>sq_nonneg _) (mem_univ k)).trans (hs i hi)
      rw [hzero,zero_pow (by norm_num : (2:ℕ)≠0)] at h
      exact norm_eq_zero.mp (by nlinarith only [h,norm_nonneg (A i k)])
    simp [bad,hzero,hAZ]
    positivity
  refine ⟨B,?_,?_⟩
  · calc
      _ ≤ ∑ i∈S,((bad i).card:ℝ) := by exact_mod_cast card_biUnion_le (s:=S) (t:=bad)
      _ ≤ ∑ _i∈S,7*((2:ℝ)^N*(2*Real.exp (2-L))) := sum_le_sum hbad
      _ = _ := by simp; ring
  · intro c hc i hi
    apply mid_colour_partial_norm
    by_contra! h
    exact hc (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

end ChaosF.Proofs
